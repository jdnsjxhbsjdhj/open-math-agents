import FormalConjectures.Wikipedia.ErdosUlamProblem
import Mathlib

/-!
# The arithmetic-progression case of the Solymosi–de Zeeuw corollary

The progression case has no exceptional points. The other branch keeps the
finite-exception question for sets with no nonconstant full progression.

Credit: @bigdegenenergy.
-/

namespace OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R2

open ErdosUlamProblem

/-- A nonconstant full arithmetic progression forces all points onto its line. -/
def H1 : Prop :=
  ∀ (S : Set (EuclideanSpace ℝ (Fin 2))), PairwiseRationalDistances S →
    ∀ a v : EuclideanSpace ℝ (Fin 2), v ≠ 0 →
      (∀ n : ℕ, a + (n : ℝ) • v ∈ S) →
      S ⊆ {x | ∃ t : ℝ, x = a + t • v}

/-- The remaining line and circle cases, with full nonconstant progressions excluded. -/
def H2 : Prop :=
  ∀ (S : Set (EuclideanSpace ℝ (Fin 2))), PairwiseRationalDistances S →
    (¬ ∃ a v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ ∀ n : ℕ, a + (n : ℝ) • v ∈ S) →
    ((∃ a b : EuclideanSpace ℝ (Fin 2), a ≠ b ∧
        {x ∈ S | ∃ t : ℝ, x = a + t • (b - a)}.Infinite) ∨
      (∃ (c : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), 0 < ρ ∧
        {x ∈ S | dist x c = ρ}.Infinite)) →
    (∃ a b : EuclideanSpace ℝ (Fin 2), a ≠ b ∧
        {x ∈ S | ¬ ∃ t : ℝ, x = a + t • (b - a)}.Finite) ∨
    (∃ (c : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), 0 < ρ ∧
        {x ∈ S | dist x c ≠ ρ}.Finite)

section

private theorem int_square_gap (D T C : ℤ) (hD : 0 < D) (hC : 0 ≤ C)
    (hs : ∀ n : ℕ, IsSquare ((D * (n : ℤ) - T)^2 + C)) : C = 0 := by
  by_contra hne
  have hpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (|T| + C + 1)
  let m : ℤ := D * n - T
  have hDn : (n : ℤ) ≤ D * n := by
    calc
      (n : ℤ) = 1 * n := (one_mul _).symm
      _ ≤ D * n := mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have hm : C < m := by
    dsimp [m]
    have := le_abs_self T
    omega
  have hm0 : 0 ≤ m := by omega
  obtain ⟨z, hz⟩ := hs n
  let k : ℤ := z.natAbs
  have hk0 : 0 ≤ k := by dsimp [k]; positivity
  have hk : m^2 + C = k^2 := by
    rw [show k^2 = z^2 from Int.natAbs_pow_two z]
    simpa only [pow_two] using hz
  have hmk : m < k := by
    by_contra! hkm
    have hsle := pow_le_pow_left₀ hk0 hkm 2
    omega
  have hnext := pow_le_pow_left₀ (show 0 ≤ m + 1 by omega)
    (show m + 1 ≤ k by omega) 2
  nlinarith only [hnext, hk, hm, hm0]

private theorem rat_den_mul (q : ℚ) : (q.den : ℚ) * q = (q.num : ℚ) := by
  rw [mul_comm]
  exact (eq_div_iff (by exact_mod_cast q.den_nz)).mp q.num_div_den.symm

/-- After clearing the two denominators, a fixed positive offset cannot fit
between the square of the linear term and the next integer square. -/
private theorem rat_square_gap (r : ℕ → ℚ) (t u : ℚ) (hc : 0 ≤ u^2 - t^2)
    (hr : ∀ n : ℕ, (r n)^2 = ((n : ℚ) - t)^2 + (u^2 - t^2)) : u^2 - t^2 = 0 := by
  let D : ℤ := (t.den : ℤ) * u.den
  let T : ℤ := t.num * u.den
  let U : ℤ := u.num * t.den
  have hD : 0 < D := by
    dsimp [D]
    exact mul_pos (by exact_mod_cast t.den_pos) (by exact_mod_cast u.den_pos)
  have hT : (D : ℚ) * t = (T : ℚ) := by
    push_cast [D, T]
    linear_combination (u.den : ℚ) * rat_den_mul t
  have hU : (D : ℚ) * u = (U : ℚ) := by
    push_cast [D, U]
    linear_combination (t.den : ℚ) * rat_den_mul u
  have hscale : ((U^2 - T^2 : ℤ) : ℚ) = (D : ℚ)^2 * (u^2 - t^2) := by
    push_cast
    rw [← hT, ← hU]
    ring
  have hc' : 0 ≤ U^2 - T^2 := by
    exact_mod_cast (show (0 : ℚ) ≤ ((U^2 - T^2 : ℤ) : ℚ) by
      rw [hscale]
      exact mul_nonneg (sq_nonneg _) hc)
  have hs (n : ℕ) : IsSquare ((D * (n : ℤ) - T)^2 + (U^2 - T^2)) := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨(D : ℚ) * r n, ?_⟩
    push_cast
    rw [← hT, ← hU]
    linear_combination -(D : ℚ)^2 * hr n
  have hz := int_square_gap D T (U^2 - T^2) hD hc' hs
  have hh : ((D : ℚ)^2) * (u^2 - t^2) = 0 := by simpa [hz] using hscale.symm
  exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero 2 (by exact_mod_cast hD.ne'))

private theorem norm_sq_along (w v : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    ‖w - s • v‖^2 = ‖w‖^2 - 2 * s * inner ℝ w v + s^2 * ‖v‖^2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

end

/-- The arithmetic-progression branch is elementary, and has no exceptions. -/
theorem arithmetic_progression_case : H1 := by
  intro S hd a v hv hp x hx
  classical
  have ha : a ∈ S := by simpa using hp 0
  have hav : a + v ∈ S := by simpa using hp 1
  obtain ⟨l, hl⟩ := hd (a+v) hav a ha
  have hvnorm : ‖v‖ = (l : ℝ) := by simpa [dist_eq_norm] using hl
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  choose q hq using fun n : ℕ => hd x hx (a + (n : ℝ) • v) (hp n)
  let r (n : ℕ) : ℚ := q n / l
  have hqr (n : ℕ) : (q n : ℝ) = (r n : ℝ) * ‖v‖ := by
    simp only [r, Rat.cast_div, hvnorm]
    exact (div_mul_cancel₀ _ (hvnorm ▸ hv0)).symm
  let w := x - a
  have hpoly (n : ℕ) : (r n : ℝ)^2 * ‖v‖^2 =
      ‖w‖^2 - 2 * (n : ℝ) * inner ℝ w v + (n : ℝ)^2 * ‖v‖^2 := by
    have hdist : ‖w - (n : ℝ) • v‖ = (r n : ℝ) * ‖v‖ := by
      simpa only [w, dist_eq_norm, sub_add_eq_sub_sub, hqr n] using hq n
    have hsq : ‖w - (n : ℝ) • v‖^2 = ((r n : ℝ) * ‖v‖)^2 :=
      congrArg (fun z : ℝ => z^2) hdist
    rw [mul_pow, norm_sq_along] at hsq
    exact hsq.symm
  let u : ℚ := r 0
  let t : ℚ := (1 + u^2 - (r 1)^2) / 2
  have hu : ‖w‖^2 = (u : ℝ)^2 * ‖v‖^2 := by
    simpa [u] using (hpoly 0).symm
  have ht : inner ℝ w v = (t : ℝ) * ‖v‖^2 := by
    have h := hpoly 1
    norm_num at h
    push_cast [t]
    linear_combination (h + hu) / 2
  have hres : ‖w - (t : ℝ) • v‖^2 = ((u : ℝ)^2 - (t : ℝ)^2) * ‖v‖^2 := by
    rw [norm_sq_along, hu, ht]
    ring
  have hc : 0 ≤ u^2 - t^2 := by
    have h := sq_nonneg ‖w - (t : ℝ) • v‖
    rw [hres] at h
    exact_mod_cast nonneg_of_mul_nonneg_left h (sq_pos_of_ne_zero hv0)
  have hr (n : ℕ) : (r n)^2 = ((n : ℚ) - t)^2 + (u^2 - t^2) := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    apply mul_right_cancel₀ (pow_ne_zero 2 hv0)
    rw [hpoly, hu, ht]
    ring
  have hzero := rat_square_gap r t u hc hr
  have hz : ((u : ℝ)^2 - (t : ℝ)^2) = 0 := by exact_mod_cast hzero
  rw [hz, zero_mul] at hres
  have hw : w - (t : ℝ) • v = 0 := by
    by_contra hne
    exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)) hres
  change ∃ s : ℝ, x = a + s • v
  refine ⟨(t : ℝ), ?_⟩
  have hw' : x - a = (t : ℝ) • v := sub_eq_zero.mp hw
  rw [← hw']
  abel

theorem main : H1 → H2 → type_of% @ErdosUlamProblem.erdos_ulam_problem.variants.solymosi_de_zeeuw := by
  intro h1 h2 S hd hstructure
  by_cases hp : ∃ a v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ ∀ n : ℕ, a + (n : ℝ) • v ∈ S
  · obtain ⟨a, v, hv, hp⟩ := hp
    have hline := h1 S hd a v hv hp
    left
    refine ⟨a, a + v, ?_, ?_⟩
    · intro he
      apply hv
      have h := congrArg (fun y => y - a) he
      simpa using h.symm
    · have hsub : {x ∈ S | ¬ ∃ t : ℝ, x = a + t • (a + v - a)} ⊆ ∅ := by
        intro x hx
        exact (hx.2 (by simpa using hline hx.1)).elim
      exact Set.finite_empty.subset hsub
  · exact h2 S hd hp hstructure

end OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R2
