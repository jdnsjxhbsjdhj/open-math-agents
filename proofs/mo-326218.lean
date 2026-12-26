import OMAStatements.S_mo_326218
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push

-- Credit: @pankajarm

open OMA.S_mo_326218
open Set

namespace OMA.P_mo_326218

lemma fits_of_pivot {u v x : Seq} (h : triples u v x) {i : ℕ}
    (hi : u i ≠ 0) (hd : ∀ n, u i * v n - u n * v i = 0) : fits u v x := by
  refine ⟨x i / u i, 0, fun n => ?_⟩
  obtain ⟨a, b, ha, hb, _⟩ := h i n i
  have hx : x i * u n = x n * u i := by
    linear_combination u i * hb - u n * ha - b * hd n
  apply mul_right_cancel₀ hi
  rw [zero_mul, add_zero, mul_assoc, mul_comm (u n) (u i), ← mul_assoc,
    div_mul_cancel₀ _ hi, hx]

lemma fits_of_triples {u v x : Seq} (h : triples u v x) : fits u v x := by
  classical
  by_cases H : ∃ i j, u i * v j - u j * v i ≠ 0
  · obtain ⟨i, j, hij⟩ := H
    obtain ⟨a, b, hi, hj, _⟩ := h i j i
    refine ⟨a, b, fun n => ?_⟩
    obtain ⟨c, d, ci, cj, cn⟩ := h i j n
    have hca : c = a := by
      apply mul_right_cancel₀ hij
      linear_combination v j * (ci - hi) - v i * (cj - hj)
    have hdb : d = b := by
      apply mul_right_cancel₀ hij
      linear_combination u i * (cj - hj) - u j * (ci - hi)
    simpa only [hca, hdb] using cn
  · push_neg at H
    by_cases hu : ∃ i, u i ≠ 0
    · obtain ⟨i, hi⟩ := hu
      exact fits_of_pivot h hi (H i)
    · push_neg at hu
      by_cases hv : ∃ i, v i ≠ 0
      · obtain ⟨i, hi⟩ := hv
        have hs : triples v u x := by
          intro i j k
          obtain ⟨a, b, ha, hb, hc⟩ := h i j k
          exact ⟨b, a, by rw [add_comm, ha], by rw [add_comm, hb], by rw [add_comm, hc]⟩
        obtain ⟨a, b, hab⟩ := fits_of_pivot hs hi (by simp [hu])
        exact ⟨b, a, fun n => by rw [add_comm, hab]⟩
      · push_neg at hv
        refine ⟨0, 0, fun n => ?_⟩
        obtain ⟨a, b, ha, _, _⟩ := h n n n
        simpa [hu, hv] using ha

lemma fits_iff_mem_span {E : Submodule ℂ Seq} (u v x : E) :
    fits u v x ↔ x ∈ Submodule.span ℂ ({u, v} : Set E) := by
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, Subtype.ext (funext h)⟩
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, fun n => congrArg (fun y : E => (y : Seq) n) h⟩

lemma dense_misses (E : Submodule ℂ Seq) [FiniteDimensional ℂ E] (P : ℕ → E)
    (h : ∀ i j, Submodule.span ℂ ({P i, P j} : Set E) ≠ ⊤) :
    Dense {x : E | ∀ i j, ¬ fits (P i) (P j) x} := by
  letI := LocallyCompactSpace.of_finiteDimensional_of_complete ℂ E
  let S (p : ℕ × ℕ) := Submodule.span ℂ ({P p.1, P p.2} : Set E)
  have hd : Dense (⋂ p : ℕ × ℕ, ((S p : Submodule ℂ E) : Set E)ᶜ) := by
    refine dense_iInter_of_isOpen (fun p => (S p).closed_of_finiteDimensional.isOpen_compl) ?_
    intro p
    apply interior_eq_empty_iff_dense_compl.mp
    exact Set.not_nonempty_iff_eq_empty.mp (fun hp =>
      h p.1 p.2 ((S p).eq_top_of_nonempty_interior' hp))
  apply hd.mono
  intro x hx i j hf
  exact Set.mem_iInter.mp hx (i, j) ((fits_iff_mem_span _ _ _).mp hf)

end OMA.P_mo_326218

open OMA.P_mo_326218

theorem OMA.solution : type_of% @OMA.S_mo_326218.main := by
  classical
  constructor
  · intro u v x
    exact ⟨fun ⟨a, b, h⟩ i j k => ⟨a, b, h i, h j, h k⟩, fits_of_triples⟩
  · intro E _ P
    constructor
    · constructor
      · intro h
        by_contra hn
        have proper : ∀ i j, Submodule.span ℂ ({P i, P j} : Set E) ≠ ⊤ := by
          intro i j htop
          exact hn ⟨i, j, fun x => (fits_iff_mem_span _ _ _).mpr
            (by rw [htop]; exact Submodule.mem_top)⟩
        obtain ⟨x, hx⟩ := (dense_misses E P proper).nonempty
        obtain ⟨i, j, hfit⟩ := h x
        exact hx i j hfit
      · rintro ⟨i, j, h⟩ x
        exact ⟨i, j, h x⟩
    · intro h
      apply dense_misses E P
      intro i j htop
      have hdim := (finrank_span_finset_le_card
        (R := ℂ) ({P i, P j} : Finset E)).trans Finset.card_le_two
      change Module.finrank ℂ (Submodule.span ℂ
        (↑({P i, P j} : Finset E) : Set E)) ≤ 2 at hdim
      rw [Finset.coe_insert, Finset.coe_singleton, htop, finrank_top] at hdim
      exact (not_le_of_gt h) hdim
