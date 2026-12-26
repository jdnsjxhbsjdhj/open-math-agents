import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H2_R2_H2_R1
import Mathlib

/-!
# Selecting a common irreducible factor

At each exterior point, group its secants by a factor vanishing at a witness
on the line. Then group the exterior points by the factor selected there.
Both counts start at the same lower bound, so both use the threshold a/(d+1).
-/

-- Credit: @longvvy

open EuclideanGeometry MvPolynomial
open scoped Classical

private abbrev PlanePoly := MvPolynomial (Fin 2) ℝ

/-- Distinct irreducible factors covering the zero set, counted without multiplicity. -/
private lemma factor_cover (F : PlanePoly) (hF : F ≠ 0) :
    ∃ D : Finset PlanePoly, D.card ≤ F.totalDegree ∧
      (∀ P ∈ D, Irreducible P ∧ P ∣ F) ∧
      ∀ x : Fin 2 → ℝ, eval x F = 0 → ∃ P ∈ D, eval x P = 0 := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hF rfl).elim
  | unit u hu =>
    refine ⟨∅, by simp, by simp, fun x hx => ?_⟩
    exact ((hu.map (eval x)).ne_zero hx).elim
  | mul G P hG hP ih =>
    obtain ⟨D, hD, hdiv, hcover⟩ := ih hG
    have hpos : 0 < P.totalDegree := by
      by_contra! h
      have heq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
      have hn : P.coeff 0 ≠ 0 := fun hz => hP.ne_zero (heq.trans (by rw [hz, map_zero]))
      exact hP.not_isUnit (heq.symm ▸ (isUnit_iff_ne_zero.mpr hn).map C)
    refine ⟨insert P D, ?_, ?_, ?_⟩
    · rw [totalDegree_mul_of_isDomain hP.ne_zero hG]
      exact (Finset.card_insert_le ..).trans (by omega)
    · intro Q hQ
      rcases Finset.mem_insert.mp hQ with rfl | hQ
      · exact ⟨hP, dvd_mul_right _ _⟩
      exact ⟨(hdiv Q hQ).1, dvd_mul_of_dvd_right (hdiv Q hQ).2 _⟩
    · intro x hx
      rw [map_mul, mul_eq_zero] at hx
      rcases hx with hp | hg
      · exact ⟨P, Finset.mem_insert_self .., hp⟩
      obtain ⟨Q, hQ, hq⟩ := hcover x hg
      exact ⟨Q, Finset.mem_insert_of_mem hQ, hq⟩

/-- Choose a common witness on a large subset of a finite family. -/
private lemma common_factor {α : Type} (S : Finset α) (D : Finset PlanePoly)
    (R : α → PlanePoly → Prop) (t : ℝ) (ht : D.card * t < S.card)
    (h : ∀ x ∈ S, ∃ P ∈ D, R x P) :
    ∃ P ∈ D, ∃ U ⊆ S, t ≤ U.card ∧ ∀ x ∈ U, R x P := by
  choose! f hf hr using h
  obtain ⟨P, hP, hsize⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to
    (b := t) hf (by rwa [nsmul_eq_mul])
  refine ⟨P, hP, S.filter (fun x => f x = P), Finset.filter_subset .., hsize.le, ?_⟩
  intro x hx
  obtain ⟨hs, rfl⟩ := Finset.mem_filter.mp hx
  exact hr x hs

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H2_R2_H2_R1.H1 := by
  intro d a ha
  let b := a / ((d : ℝ) + 1)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b, hb, ?_⟩
  intro V T v _ _ t F f m _ s
  obtain ⟨D, h, g, r⟩ := factor_cover F f
  have z : (D.card : ℝ) * (b * V.card) < a * V.card := by
    rw [← mul_assoc]
    apply mul_lt_mul_of_pos_right _ (by exact_mod_cast v)
    calc
      _ < ((d : ℝ) + 1) * b :=
        mul_lt_mul_of_pos_right ((Nat.cast_le.mpr (h.trans m)).trans_lt
          (lt_add_one _)) hb
      _ = a := mul_div_cancel₀ _ (by positivity)
  let R := fun (L : AffineSubspace ℝ ℝ²) (P : PlanePoly) =>
    ∃ q ∈ V, q ∈ L ∧ eval (fun i => q i) P = 0
  let S := fun (p : ℝ²) (P : PlanePoly) =>
    ∃ C : Finset (AffineSubspace ℝ ℝ²), b * V.card ≤ C.card ∧
      ∀ L ∈ C, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ R L P
  have w : ∀ p ∈ T, ∃ P ∈ D, S p P := by
    intro p hp
    obtain ⟨C, c, l⟩ := s p hp
    have u : ∀ L ∈ C, ∃ P ∈ D, R L P := by
      intro L e
      obtain ⟨q, i, j, k⟩ := (l L e).2.2
      obtain ⟨P, x, y⟩ := r _ k
      exact ⟨P, x, q, i, j, y⟩
    obtain ⟨P, x, B, i, j, k⟩ := common_factor C D R _ (z.trans_le c) u
    exact ⟨P, x, B, j, fun L e => ⟨(l L (i e)).1, (l L (i e)).2.1, k L e⟩⟩
  obtain ⟨P, x, U, i, j, k⟩ := common_factor T D S _ (z.trans_le t) w
  obtain ⟨y, q⟩ := g P x
  exact ⟨P, y, q, (totalDegree_le_of_dvd_of_isDomain q f).trans m, U, i, j, k⟩
