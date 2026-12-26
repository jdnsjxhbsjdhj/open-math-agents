import OMAReductions.R_Erdos1029_erdos_1029_R3_H1_R1

/-!
Split the growth problem along the diagonal and transverse to it.
The transverse estimate compares the two successive multiplicative increments
around a unit square of Ramsey numbers. The diagonal estimate controls their
product. The finite witness conversion is proved below.
-/

namespace OMA.R_Erdos1029_erdos_1029_R3_H1_R1_H2_R1

open Filter Finset SimpleGraph
open scoped Classical

/-- Below the Ramsey threshold both forbidden clique counts can vanish at once. -/
def H1 : Prop :=
  ∀ (a b n : ℕ), n < classicalRamsey a b →
    ∃ G : SimpleGraph (Fin n),
      ((univ.powersetCard a).filter
        (fun S : Finset (Fin n) => G.IsClique (S : Set (Fin n)))).card +
      ((univ.powersetCard b).filter
        (fun S : Finset (Fin n) => Gᶜ.IsClique (S : Set (Fin n)))).card = 0

/-- Uniform diagonal growth above the square-root-of-two threshold. -/
def H2 : Prop :=
  ∃ c : ℝ, Real.sqrt 2 < c ∧ ∀ᶠ k : ℕ in atTop,
    c * (classicalRamsey k k : ℝ) ≤ (classicalRamsey (k+1) (k+1) : ℝ)

/-- Eventual log-submodularity on diagonal unit squares, using Ramsey symmetry. -/
def H3 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    (classicalRamsey k k : ℝ) * (classicalRamsey (k+1) (k+1) : ℝ) ≤
      (classicalRamsey (k+1) k : ℝ) ^ 2

lemma zero_count (n a : ℕ) (G : SimpleGraph (Fin n)) (h : G.CliqueFree a) :
    ((univ.powersetCard a).filter
      (fun S : Finset (Fin n) => G.IsClique (S : Set (Fin n)))).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro S hS
  obtain ⟨hs, hc⟩ := mem_filter.mp hS
  exact h S ⟨hc, (mem_powersetCard.mp hs).2⟩

theorem witness : H1 := by
  intro a b n hn
  have heq : classicalRamsey a b = sInf {m | ∀ G : SimpleGraph (Fin m),
      ¬ (G.CliqueFree a ∧ Gᶜ.CliqueFree b)} := by
    simp only [SimpleGraph.classicalRamsey, SimpleGraph.graphRamsey,
      not_and_or, SimpleGraph.not_cliqueFree_iff_top_isContained]
  rw [heq] at hn
  have hex : ∃ G : SimpleGraph (Fin n), G.CliqueFree a ∧ Gᶜ.CliqueFree b := by
    by_contra h
    exact (not_le_of_gt hn) (Nat.sInf_le (show ∀ G : SimpleGraph (Fin n),
      ¬ (G.CliqueFree a ∧ Gᶜ.CliqueFree b) from fun G hg => h ⟨G, hg⟩))
  obtain ⟨G, hr, hb⟩ := hex
  refine ⟨G, ?_⟩
  rw [zero_count n a G hr, zero_add]
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro S hS
  obtain ⟨hs, hc⟩ := mem_filter.mp hS
  exact hb S ⟨hc, (mem_powersetCard.mp hs).2⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1029_erdos_1029_R3_H1_R1.H2 := by
  rintro hw ⟨c, hc, hd⟩ ht
  have hc0 : 0 < c := lt_of_le_of_lt (Real.sqrt_nonneg _) hc
  refine ⟨Real.sqrt c - Real.sqrt (Real.sqrt 2),
    sub_pos.mpr (Real.sqrt_lt_sqrt (Real.sqrt_nonneg _) hc), ?_⟩
  filter_upwards [hd, ht] with k hk hmid
  intro N H hr hb
  have hn : N < classicalRamsey k k :=
    OMA.R_Erdos1029_erdos_1029_R3.lt_classicalRamsey_diag ⟨H, hr, hb⟩
  have hn' : (N : ℝ) + 1 ≤ (classicalRamsey k k : ℝ) := by exact_mod_cast hn
  have hs : Real.sqrt c * (classicalRamsey k k : ℝ) ≤
      (classicalRamsey (k+1) k : ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hc0.le]
    have hmul := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) (classicalRamsey k k))
    exact le_trans (by nlinarith only [hmul]) hmid
  have hscale := (mul_le_mul_of_nonneg_left hn' (Real.sqrt_nonneg c)).trans hs
  have hp : 0 < (classicalRamsey (k+1) k : ℝ) := lt_of_lt_of_le (by positivity) hscale
  have hp' : 0 < classicalRamsey (k+1) k := by exact_mod_cast hp
  obtain ⟨G, hg⟩ := hw (k+1) k (classicalRamsey (k+1) k - 1) (by omega)
  refine ⟨_, 0, G, hg.le, ?_⟩
  rw [add_sub_cancel, Nat.sub_zero, Nat.cast_sub hp', Nat.cast_one, sub_add_cancel]
  exact hscale

end OMA.R_Erdos1029_erdos_1029_R3_H1_R1_H2_R1
