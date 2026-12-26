import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R2

-- Reduction Green68.green_68.variants.f_four_polynomial.R2.H3.R1 of step Green68.green_68.variants.f_four_polynomial.R2.H3
-- Credit: @eetswa7

namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1

-- Separate the quadric problem from the irreducible cubic problem.
-- The hypotheses concern caps lying entirely on the given hypersurface.
-- Reducible cubics require no new estimate, even with repeated factors.
-- Factor and counting arguments adapted from Green68Field and Green68Select.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0c4ec30732ae3c3da6a5fc9a90396ae43ba71033/proofs/Green68.green_68.variants.f_four_polynomial.R2.H2.lean
-- Credit: @eetswa7

open Finset MvPolynomial

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime],
    ∀ B : Finset (Fin 4 → ZMod p), Green68.MeetsLinesInAtMost 2 B →
    ∀ F : MvPolynomial (Fin 4) (ZMod p), F ≠ 0 → F.totalDegree ≤ 2 →
      (∀ x ∈ B, eval x F = 0) → (B.card : ℝ) ≤ C * (p : ℝ) ^ (2 + ε)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime],
    ∀ B : Finset (Fin 4 → ZMod p), Green68.MeetsLinesInAtMost 2 B →
    ∀ F : MvPolynomial (Fin 4) (ZMod p), Irreducible F → F.totalDegree = 3 →
      (∀ x ∈ B, eval x F = 0) → (B.card : ℝ) ≤ C * (p : ℝ) ^ (2 + ε)

variable {p : ℕ} [Fact p.Prime]

lemma factor_small (F : MvPolynomial (Fin 4) (ZMod p)) (nz : F ≠ 0)
    (h : ¬IsUnit F) : F.totalDegree ≠ 0 := by
  intro hd
  have e := totalDegree_eq_zero_iff_eq_C.mp hd
  have hn : F.coeff 0 ≠ 0 := by
    intro t
    rw [t, map_zero] at e
    exact nz e
  apply h
  exact e.symm ▸ (isUnit_iff_ne_zero.mpr hn).map
    (C : ZMod p →+* MvPolynomial (Fin 4) (ZMod p))

lemma split_cubic (F : MvPolynomial (Fin 4) (ZMod p)) (nz : F ≠ 0)
    (hd : F.totalDegree = 3) (irr : ¬Irreducible F) :
    ∃ a b, F = a * b ∧ a ≠ 0 ∧ b ≠ 0 ∧ a.totalDegree ≤ 2 ∧ b.totalDegree ≤ 2 := by
  have u : ¬IsUnit F := by
    intro hu
    obtain ⟨g,hg⟩ := isUnit_iff_exists_inv.mp hu
    have gn : g ≠ 0 := by intro e; rw [e,mul_zero] at hg; exact zero_ne_one hg
    have t := totalDegree_mul_of_isDomain nz gn
    rw [hg,totalDegree_one] at t
    omega
  have split : ∃ a b, F = a*b ∧ ¬IsUnit a ∧ ¬IsUnit b := by
    by_contra! no
    exact irr ⟨u,fun a b e => or_iff_not_imp_left.mpr (no a b e)⟩
  obtain ⟨a,b,rfl,na,nb⟩ := split
  have an := left_ne_zero_of_mul nz
  have bn := right_ne_zero_of_mul nz
  have ap := factor_small a an na
  have bp := factor_small b bn nb
  rw [totalDegree_mul_of_isDomain an bn] at hd
  exact ⟨a,b,rfl,an,bn,by omega,by omega⟩

lemma count_product (A : Finset (Fin 4 → ZMod p))
    (F G : MvPolynomial (Fin 4) (ZMod p)) :
    (A.filter fun x => eval x (F*G) = 0).card ≤
      (A.filter fun x => eval x F = 0).card + (A.filter fun x => eval x G = 0).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro x hx
  obtain ⟨a,h⟩ := mem_filter.mp hx
  rw [map_mul,mul_eq_zero] at h
  rcases h with h|h
  · exact mem_union_left _ (mem_filter.mpr ⟨a,h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨a,h⟩)

theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_f_four_polynomial_R2.H3 := by
  intro hq hc ε hε
  obtain ⟨U,hu⟩ := hq ε hε
  obtain ⟨V,hv⟩ := hc ε hε
  refine ⟨max U (max V (U+U)), ?_⟩
  intro q hqprime A hA F nz hd
  have cap (G : MvPolynomial (Fin 4) (ZMod q)) :
      Green68.MeetsLinesInAtMost 2 (A.filter fun x => eval x G = 0) := by
    intro s hs hn
    exact hA s (hs.trans (filter_subset _ _)) hn
  have small (G : MvPolynomial (Fin 4) (ZMod q)) (gn : G ≠ 0) (gd : G.totalDegree ≤ 2) :
      ((A.filter fun x => eval x G = 0).card : ℝ) ≤ U * (q : ℝ) ^ (2 + ε) :=
    hu q _ (cap G) G gn gd (fun x hx => (mem_filter.mp hx).2)
  have pos : 0 ≤ (q : ℝ) ^ (2 + ε) := by positivity
  by_cases low : F.totalDegree ≤ 2
  · exact (small F nz low).trans (mul_le_mul_of_nonneg_right (le_max_left ..) pos)
  have deg : F.totalDegree = 3 := by omega
  by_cases irr : Irreducible F
  · have bound := hv q _ (cap F) F irr deg (fun x hx => (mem_filter.mp hx).2)
    exact bound.trans (mul_le_mul_of_nonneg_right
      ((le_max_left V (U+U)).trans (le_max_right U _)) pos)
  obtain ⟨a,b,rfl,an,bn,ad,bd⟩ := split_cubic F nz deg irr
  calc
    _ ≤ ((A.filter fun x => eval x a = 0).card : ℝ) +
        ((A.filter fun x => eval x b = 0).card : ℝ) := by
          exact_mod_cast count_product A a b
    _ ≤ U * (q : ℝ) ^ (2 + ε) + U * (q : ℝ) ^ (2 + ε) :=
      add_le_add (small a an ad) (small b bn bd)
    _ = (U+U) * (q : ℝ) ^ (2 + ε) := (add_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((le_max_right V (U+U)).trans (le_max_right U _)) pos

end OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1
