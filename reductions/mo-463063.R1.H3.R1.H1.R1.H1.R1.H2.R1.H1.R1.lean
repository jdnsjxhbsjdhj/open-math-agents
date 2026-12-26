import OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# The kinetic range of mo-463063: hard disks versus the Boltzmann equation

Credit: @bigdegenenergy

The target asks for the decay of a one-particle mode of the hard-disk gas for times in
`[T₀, log log log (n + 16)]`. We separate the particle system from the partial
differential equation.
- `H1` (kinetic limit). If the Boltzmann equation has a solution with a Gaussian bound that is
  uniform in time, then the hard-disk mode is close to the mode of that solution, up to the
  time `log log log (n + 16)`. This is a statement of the type of Lanford and
  Deng--Hani--Ma, for a rectangle with specular walls and for the microcanonical initial law.
- `H2` (Boltzmann equation only, no particles). Such a solution exists for the half-filled
  rectangle, and its odd modes decay, uniformly for collision rates in a compact interval.

The rectangle `[-1, 1] × [-r, r]` with specular walls is unfolded: a density on the box is
extended to the plane by the reflections in the walls. So the mild equation holds along
straight lines. The particle diameter is `ε`, thus the collision rate is `c = (n + 2) ε`.
`free_isKinetic` checks the conventions: free transport solves the equation for `c = 0`.

Both hypotheses stay open.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

open OMA.S_mo_463063
open Set MeasureTheory
open scoped InnerProductSpace

/-- The plane, for positions and for velocities of one particle. -/
private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The unit vector with angle `θ`. -/
private noncomputable def dir (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]

/-- The hard-disk collision operator at one point of space, for a disk of unit diameter. -/
private noncomputable def collision (f : Plane → ℝ) (v : Plane) : ℝ :=
  ∫ w : Plane, ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
    max ⟪v - w, dir θ⟫_ℝ 0 *
      (f (v - ⟪v - w, dir θ⟫_ℝ • dir θ) * f (w + ⟪v - w, dir θ⟫_ℝ • dir θ) - f v * f w)

/-- The initial density: uniform on the left half of the box, with standard Gaussian
velocities. It is extended to the plane by the reflections in the walls. -/
private noncomputable def initialDensity (r : ℝ) (x v : Plane) : ℝ :=
  (if Real.sin (Real.pi / 2 * x 0) < 0 then (2 * r)⁻¹ else 0) *
    ((2 * Real.pi)⁻¹ * Real.exp (-(1 / 2) * ‖v‖ ^ 2))

/-- Reflection of a position in the line `x d = a`. -/
private noncomputable def reflectPos (d : Fin 2) (a : ℝ) (x : Plane) : Plane :=
  x + (2 * (a - x d)) • EuclideanSpace.single d (1 : ℝ)

/-- Reflection of a velocity in a wall that is orthogonal to the direction `d`. -/
private noncomputable def reflectVel (d : Fin 2) (v : Plane) : Plane :=
  v - (2 * v d) • EuclideanSpace.single d (1 : ℝ)

/-- `F` is a global mild solution of the Boltzmann equation with collision rate `c` in the box
`[-1, 1] × [-r, r]` with specular walls (unfolded to the plane), it starts from the
half-filled box, and it has a Gaussian bound that is uniform in time. -/
private def IsKinetic (r c A β : ℝ) (F : ℝ → Plane → Plane → ℝ) : Prop :=
  (Measurable fun p : ℝ × Plane × Plane => F p.1 p.2.1 p.2.2) ∧
  (∀ t, 0 ≤ t → ∀ x v, 0 ≤ F t x v) ∧
  (∀ t, 0 ≤ t → ∀ x v, F t x v ≤ A * Real.exp (-β * ‖v‖ ^ 2)) ∧
  (∀ t, 0 ≤ t → ∀ x v, ∀ d : Fin 2, ∀ a : ℝ, |a| = (if d = 0 then 1 else r) →
    F t (reflectPos d a x) (reflectVel d v) = F t x v) ∧
  ∀ t, 0 ≤ t → ∀ x v,
    F t (x + t • v) v =
      initialDensity r x v + ∫ s in (0 : ℝ)..t, c * collision (F s (x + s • v)) v

/-- The odd Neumann mode of a one-particle density in the box. -/
private noncomputable def kineticMode (r : ℝ) (k : ℕ) (f : Plane → Plane → ℝ) : ℝ :=
  ∫ x in {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}, ∫ v : Plane,
    Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2 * x 0)) * f x v

/-- Kinetic limit: up to the time `log log log (n + 16)`, the hard-disk flow exists almost
surely, and each odd mode of a tagged disk is close to the mode of the Boltzmann solution. -/
def H1 : Prop :=
  ∀ (r cMin cMax : ℝ), 0 < r → 0 < cMin → cMin ≤ cMax →
    ∀ (k : ℕ) (η A β : ℝ), 0 < η → 0 < β → ∃ N : ℕ,
      ∀ (n : ℕ) (ε T : ℝ) (F : ℝ → Plane → Plane → ℝ), N ≤ n →
        cMin ≤ ((n + 2 : ℕ) : ℝ) * ε → ((n + 2 : ℕ) : ℝ) * ε ≤ cMax →
        1 ≤ T → T ≤ Real.log (Real.log (Real.log ((n : ℝ) + 16))) →
        IsKinetic r (((n + 2 : ℕ) : ℝ) * ε) A β F →
        ∃ Φ : Config (n + 2) × Config (n + 2) → Config (n + 2), Measurable Φ ∧
          (∀ᵐ z ∂(initialLaw (n + 2) (fun d : Fin 2 => if d = 0 then 1 else r) ε 1),
            ∀ y, Reaches (fun d : Fin 2 => if d = 0 then 1 else r) ε T z.1 z.2 y ↔ y = Φ z) ∧
          |∫ z, Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2 * Φ z (0, 0)))
              ∂(initialLaw (n + 2) (fun d : Fin 2 => if d = 0 then 1 else r) ε 1) -
            kineticMode r k (F T)| ≤ η

/-- Boltzmann equation only: a global solution with a Gaussian bound exists, and its odd modes
decay, uniformly for collision rates in a compact interval. -/
def H2 : Prop :=
  ∀ (r cMin cMax : ℝ), 0 < r → 0 < cMin → cMin ≤ cMax →
    ∀ (k : ℕ) (η : ℝ), 0 < η → ∃ A β T₀ : ℝ, 0 < β ∧
      ∀ c ∈ Icc cMin cMax, ∃ F : ℝ → Plane → Plane → ℝ, IsKinetic r c A β F ∧
        ∀ T, T₀ ≤ T → |kineticMode r k (F T)| ≤ η

section Check

private lemma reflectPos_same (d : Fin 2) (a : ℝ) (x : Plane) :
    reflectPos d a x d = 2 * a - x d := by
  simp [reflectPos]; ring

private lemma reflectPos_ne {d e : Fin 2} (h : e ≠ d) (a : ℝ) (x : Plane) :
    reflectPos d a x e = x e := by
  simp [reflectPos, h]

private lemma reflectVel_norm (d : Fin 2) (v : Plane) : ‖reflectVel d v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases d <;> simp [reflectVel] <;> ring

private lemma sin_reflect {a y : ℝ} (ha : |a| = 1) :
    Real.sin (Real.pi / 2 * (2 * a - y)) = Real.sin (Real.pi / 2 * y) := by
  rcases (abs_eq zero_le_one).mp ha with h | h
  · rw [h, show Real.pi / 2 * (2 * 1 - y) = Real.pi - Real.pi / 2 * y by ring, Real.sin_pi_sub]
  · rw [h, show Real.pi / 2 * (2 * -1 - y) = Real.pi - Real.pi / 2 * y - 2 * Real.pi by ring,
      Real.sin_sub_two_pi, Real.sin_pi_sub]

/-- The initial density satisfies the specular condition. -/
private lemma initialDensity_specular {r : ℝ} (x v : Plane) (d : Fin 2) (a : ℝ)
    (ha : |a| = (if d = 0 then 1 else r)) :
    initialDensity r (reflectPos d a x) (reflectVel d v) = initialDensity r x v := by
  have hs : Real.sin (Real.pi / 2 * reflectPos d a x 0) = Real.sin (Real.pi / 2 * x 0) := by
    by_cases hd : d = 0
    · subst hd
      rw [reflectPos_same]
      exact sin_reflect (by simpa using ha)
    · rw [reflectPos_ne (Ne.symm hd)]
  unfold initialDensity
  rw [reflectVel_norm, hs]

private lemma initialDensity_measurable (r : ℝ) :
    Measurable fun p : Plane × Plane => initialDensity r p.1 p.2 := by
  unfold initialDensity
  have h0 : Measurable fun p : Plane × Plane => p.1 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.comp measurable_fst
  refine Measurable.mul (Measurable.ite ?_ measurable_const measurable_const) ?_
  · exact measurableSet_lt (Real.measurable_sin.comp (h0.const_mul _)) measurable_const
  · exact ((Real.measurable_exp.comp
      ((measurable_snd.norm.pow_const 2).const_mul _))).const_mul _

private lemma transport_measurable {g : Plane → Plane → ℝ}
    (hg : Measurable fun p : Plane × Plane => g p.1 p.2) :
    Measurable fun p : ℝ × Plane × Plane => g (p.2.1 - p.1 • p.2.2) p.2.2 := by
  have h : Measurable fun p : ℝ × Plane × Plane => (p.2.1 - p.1 • p.2.2, p.2.2) :=
    (measurable_snd.fst.sub (measurable_fst.smul measurable_snd.snd)).prodMk measurable_snd.snd
  exact hg.comp h

/-- Check of the conventions: free transport solves the equation without collisions. -/
private lemma free_isKinetic {r : ℝ} (hr : 0 < r) :
    IsKinetic r 0 ((2 * r)⁻¹ * (2 * Real.pi)⁻¹) (1 / 2)
      (fun t x v => initialDensity r (x - t • v) v) := by
  refine ⟨?_, fun t _ x v => ?_, fun t _ x v => ?_, fun t _ x v d a ha => ?_, fun t _ x v => ?_⟩
  · -- measurability
    exact transport_measurable (initialDensity_measurable r)
  · -- sign
    beta_reduce
    unfold initialDensity
    split_ifs <;> positivity
  · -- Gaussian bound
    beta_reduce
    unfold initialDensity
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    split_ifs
    · exact le_rfl
    · positivity
  · -- specular walls
    beta_reduce
    have h : reflectPos d a x - t • reflectVel d v = reflectPos d a (x - t • v) := by
      simp only [reflectPos, reflectVel, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      module
    rw [h, initialDensity_specular _ _ _ _ ha]
  · simp

end Check

theorem main : H1 → H2 → OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 r cMin cMax hr hc hcc k η δ hη hδ
  obtain ⟨A, β, T₀, hβ, hF⟩ := h2 r cMin cMax hr hc hcc k (η / 2) (half_pos hη)
  obtain ⟨N, hN⟩ := h1 r cMin cMax hr hc hcc k (η / 2) A β (half_pos hη) hβ
  refine ⟨N, max T₀ 1, lt_max_of_lt_right one_pos, ?_⟩
  intro n ε T hn hlo hhi hT hTh
  obtain ⟨F, hkin, hdecay⟩ := hF _ ⟨hlo, hhi⟩
  obtain ⟨Φ, hΦm, hΦ, hclose⟩ :=
    hN n ε T F hn hlo hhi (le_of_max_le_right hT) hTh hkin
  refine ⟨T, ⟨le_rfl, by linarith⟩, Φ, hΦm, hΦ, ?_⟩
  have h3 := hdecay T (le_of_max_le_left hT)
  rw [abs_le] at hclose h3 ⊢
  constructor <;> linarith [hclose.1, hclose.2, h3.1, h3.2]

end OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
