import OMAReductions.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of mo-375198.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1: triangulation of closed
connected orientable smooth surfaces via smooth reach-bounded embeddings and
restricted Power-Delaunay triangulations.

We split the theorem into three independent geometric hypotheses:
1. H1 (Smooth reach and oriented tangent frame embedding): every closed connected
   orientable smooth surface embeds into a Euclidean space with continuous tangent
   projection P, continuous quarter-turn orientation operator J, quadratic normal
   bound, Lipschitz P and J, and uniform local tangent-plane graph surjectivity.
2. H2 (Generic weighted net): every compact reach-bounded surface admits arbitrarily
   fine separated nets with arbitrarily small weights avoiding 4-way power ties.
3. H3 (Restricted Power-Delaunay triangulation): every compact connected reach-bounded
   oriented surface with arbitrarily fine generic weighted nets admits a finite
   coherently oriented simplicial triangulation Quot (SimplexRel glue).

The main theorem proves:
- An explicit radial homeomorphism stdSimplex R (Fin 3) ≃ₜ closedBall (0 : C) 1
  identifying the three standard edges with the three boundary arcs of fourierChar.
- Quotient transport Quot (SimplexRel glue) ≃ₜ Quot (TriRel glue).
- Automatic dual-graph connectedness from connectedness of S and the 2-manifold
  property (removing finitely many vertices leaves S connected).
-/

namespace OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

open OMA.S_mo_375198 Manifold Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

/-- A reach-bounded oriented surface embedded in Euclidean space:
continuous injective map e, continuous orthogonal tangent projection P and
quarter-turn orientation operator J, quadratic normal bound, Lipschitz P and J,
and uniform local tangent-plane surjectivity. -/
private def IsReachSurface {S : Type} [TopologicalSpace S] {N : ℕ}
    (e : S → EuclideanSpace ℝ (Fin N))
    (P J : S → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)))
    (K r₀ : ℝ) : Prop :=
  0 < K ∧ 0 < r₀ ∧
  Continuous e ∧ Function.Injective e ∧
  Continuous P ∧ Continuous J ∧
  (∀ x : S, ∃ e₁ e₂ : EuclideanSpace ℝ (Fin N),
    ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ @inner ℝ _ _ e₁ e₂ = 0 ∧
    (∀ v, P x v = @inner ℝ _ _ v e₁ • e₁ + @inner ℝ _ _ v e₂ • e₂) ∧
    (∀ v, J x v = @inner ℝ _ _ v e₁ • e₂ - @inner ℝ _ _ v e₂ • e₁)) ∧
  (∀ x y : S, ‖(e y - e x) - P x (e y - e x)‖ ≤ K * ‖e y - e x‖ ^ 2) ∧
  (∀ x y : S, ‖P y - P x‖ ≤ K * ‖e y - e x‖) ∧
  (∀ x y : S, ‖J y - J x‖ ≤ K * ‖e y - e x‖) ∧
  (∀ x : S, ∀ w : EuclideanSpace ℝ (Fin N), P x w = w → ‖w‖ < r₀ →
    ∃ y : S, ‖e y - e x‖ < 2 * r₀ ∧ P x (e y - e x) = w)

/-- A generic weighted epsilon-net on S: nonempty finite sample V with weights
bounded by delta, epsilon-covering, (epsilon/2)-separated, and with no 4-way
power-distance tie on S. -/
private def IsGenericPowerNet {S : Type} {N : ℕ}
    (e : S → EuclideanSpace ℝ (Fin N)) (ε δ : ℝ)
    {k : ℕ} (V : Fin k → S) (w : Fin k → ℝ) : Prop :=
  0 < k ∧
  (∀ i : Fin k, |w i| < δ) ∧
  (∀ x : S, ∃ i : Fin k, ‖e x - e (V i)‖ < ε) ∧
  (∀ i j : Fin k, i ≠ j → ε / 2 ≤ ‖e (V i) - e (V j)‖) ∧
  (∀ x : S, ∀ i₀ i₁ i₂ i₃ : Fin k,
    i₀ ≠ i₁ → i₀ ≠ i₂ → i₀ ≠ i₃ → i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
    ¬ (‖e x - e (V i₀)‖ ^ 2 + w i₀ = ‖e x - e (V i₁)‖ ^ 2 + w i₁ ∧
       ‖e x - e (V i₀)‖ ^ 2 + w i₀ = ‖e x - e (V i₂)‖ ^ 2 + w i₂ ∧
       ‖e x - e (V i₀)‖ ^ 2 + w i₀ = ‖e x - e (V i₃)‖ ^ 2 + w i₃))

/-- Point along edge i of the standard 2-simplex at parameter t in [0, 1],
interpolating from vertex i to vertex i + 1 (modulo 3). -/
private def edgePoint (i : Fin 3) (t : Icc (0 : ℝ) 1) : stdSimplex ℝ (Fin 3) :=
  ⟨fun k => if k = i then 1 - t.val else if k = i + 1 then t.val else 0, by
    refine ⟨?_, ?_⟩
    · intro k
      by_cases h1 : k = i
      · simp [h1]; linarith [t.2.2]
      · by_cases h2 : k = i + 1
        · simp [h1, h2]; exact t.2.1
        · simp [h1, h2]
    · fin_cases i <;> simp [Fin.sum_univ_three]⟩

/-- Orientation-reversing edge-gluing relation on m copies of the standard 2-simplex. -/
private def SimplexRel {m : ℕ} (glue : Fin m × Fin 3 → Fin m × Fin 3)
    (u v : Fin m × stdSimplex ℝ (Fin 3)) : Prop :=
  ∃ (a : Fin m) (i : Fin 3) (t : Icc (0 : ℝ) 1),
    u = (a, edgePoint i t) ∧
    v = ((glue (a, i)).1, edgePoint (glue (a, i)).2 ⟨1 - t.val, by
      exact ⟨by linarith [t.2.2], by linarith [t.2.1]⟩⟩)

/-- Every closed connected orientable smooth surface embeds into some Euclidean space
as a reach-bounded oriented surface. -/
def H1 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S],
    IsOrientableSurface (S := S) →
    ∃ (N : ℕ) (e : S → EuclideanSpace ℝ (Fin N))
      (P J : S → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)))
      (K r₀ : ℝ),
      0 < K ∧ 0 < r₀ ∧ Continuous e ∧ Function.Injective e ∧ Continuous P ∧ Continuous J ∧
      (∀ x : S, ∃ e₁ e₂ : EuclideanSpace ℝ (Fin N),
        ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ @inner ℝ _ _ e₁ e₂ = 0 ∧
        (∀ v, P x v = @inner ℝ _ _ v e₁ • e₁ + @inner ℝ _ _ v e₂ • e₂) ∧
        (∀ v, J x v = @inner ℝ _ _ v e₁ • e₂ - @inner ℝ _ _ v e₂ • e₁)) ∧
      (∀ x y : S, ‖(e y - e x) - P x (e y - e x)‖ ≤ K * ‖e y - e x‖ ^ 2) ∧
      (∀ x y : S, ‖P y - P x‖ ≤ K * ‖e y - e x‖) ∧
      (∀ x y : S, ‖J y - J x‖ ≤ K * ‖e y - e x‖) ∧
      (∀ x : S, ∀ w : EuclideanSpace ℝ (Fin N), P x w = w → ‖w‖ < r₀ →
        ∃ y : S, ‖e y - e x‖ < 2 * r₀ ∧ P x (e y - e x) = w)

/-- Every compact connected reach-bounded oriented surface admits arbitrarily fine
generic weighted nets. -/
def H2 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    (N : ℕ) (e : S → EuclideanSpace ℝ (Fin N))
    (P J : S → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))) (K r₀ : ℝ),
    (0 < K ∧ 0 < r₀ ∧ Continuous e ∧ Function.Injective e ∧ Continuous P ∧ Continuous J ∧
      (∀ x : S, ∃ e₁ e₂, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ @inner ℝ _ _ e₁ e₂ = 0 ∧
        (∀ v, P x v = @inner ℝ _ _ v e₁ • e₁ + @inner ℝ _ _ v e₂ • e₂) ∧
        (∀ v, J x v = @inner ℝ _ _ v e₁ • e₂ - @inner ℝ _ _ v e₂ • e₁)) ∧
      (∀ x y, ‖(e y - e x) - P x (e y - e x)‖ ≤ K * ‖e y - e x‖ ^ 2) ∧
      (∀ x y, ‖P y - P x‖ ≤ K * ‖e y - e x‖) ∧
      (∀ x y, ‖J y - J x‖ ≤ K * ‖e y - e x‖) ∧
      (∀ x w, P x w = w → ‖w‖ < r₀ → ∃ y, ‖e y - e x‖ < 2 * r₀ ∧ P x (e y - e x) = w)) →
    ∀ ε δ : ℝ, 0 < ε → 0 < δ →
      ∃ (k : ℕ) (V : Fin k → S) (w : Fin k → ℝ),
        let d (i : Fin k) (x : S) := ‖e x - e (V i)‖ ^ 2 + w i
        0 < k ∧ (∀ i, |w i| < δ) ∧ (∀ x, ∃ i, ‖e x - e (V i)‖ < ε) ∧
        (∀ i j, i ≠ j → ε / 2 ≤ ‖e (V i) - e (V j)‖) ∧
        (∀ x i₀ i₁ i₂ i₃, i₀ ≠ i₁ → i₀ ≠ i₂ → i₀ ≠ i₃ → i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
          ¬ (d i₀ x = d i₁ x ∧ d i₀ x = d i₂ x ∧ d i₀ x = d i₃ x))

/-- Every compact connected reach-bounded oriented surface equipped with arbitrarily
fine generic weighted nets admits a finite coherently oriented simplicial triangulation. -/
def H3 : Prop :=
  let ep (i : Fin 3) (t : Icc (0 : ℝ) 1) : stdSimplex ℝ (Fin 3) :=
    ⟨fun k => if k = i then 1 - t.1 else if k = i + 1 then t.1 else 0,
      ⟨fun k => by dsimp; split_ifs <;> linarith [t.2.1, t.2.2], by fin_cases i <;> simp [Fin.sum_univ_three]⟩⟩
  let SRel {m : ℕ} (g : Fin m × Fin 3 → Fin m × Fin 3) (u v : Fin m × stdSimplex ℝ (Fin 3)) :=
    ∃ (a : Fin m) (i : Fin 3) (t : Icc (0 : ℝ) 1),
      u = (a, ep i t) ∧ v = ((g (a, i)).1, ep (g (a, i)).2 ⟨1 - t.1, by linarith [t.2.2], by linarith [t.2.1]⟩)
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S] (N : ℕ),
    let E := EuclideanSpace ℝ (Fin N)
    ∀ (e : S → E) (P J : S → (E →L[ℝ] E)) (K r₀ : ℝ),
      (0 < K ∧ 0 < r₀ ∧ Continuous e ∧ Function.Injective e ∧ Continuous P ∧ Continuous J ∧
        (∀ x, ∃ e₁ e₂, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ @inner ℝ _ _ e₁ e₂ = 0 ∧
          (∀ v, P x v = @inner ℝ _ _ v e₁ • e₁ + @inner ℝ _ _ v e₂ • e₂) ∧
          (∀ v, J x v = @inner ℝ _ _ v e₁ • e₂ - @inner ℝ _ _ v e₂ • e₁)) ∧
        (∀ x y, ‖(e y - e x) - P x (e y - e x)‖ ≤ K * ‖e y - e x‖ ^ 2) ∧
        (∀ x y, ‖P y - P x‖ ≤ K * ‖e y - e x‖) ∧ (∀ x y, ‖J y - J x‖ ≤ K * ‖e y - e x‖) ∧
        (∀ x w, P x w = w → ‖w‖ < r₀ → ∃ y, ‖e y - e x‖ < 2 * r₀ ∧ P x (e y - e x) = w)) →
      (∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ (k : ℕ) (V : Fin k → S) (w : Fin k → ℝ),
        let d i x := ‖e x - e (V i)‖ ^ 2 + w i
        0 < k ∧ (∀ i, |w i| < δ) ∧ (∀ x, ∃ i, ‖e x - e (V i)‖ < ε) ∧
        (∀ i j, i ≠ j → ε / 2 ≤ ‖e (V i) - e (V j)‖) ∧
        (∀ x i₀ i₁ i₂ i₃, i₀ ≠ i₁ → i₀ ≠ i₂ → i₀ ≠ i₃ → i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
          ¬ (d i₀ x = d i₁ x ∧ d i₀ x = d i₂ x ∧ d i₀ x = d i₃ x))) →
      ∃ (m : ℕ) (_ : 0 < m) (glue : Fin m × Fin 3 → Fin m × Fin 3),
        Function.Involutive glue ∧ (∀ x, glue x ≠ x) ∧ Nonempty (S ≃ₜ Quot (SRel glue))

/-! ### Helper lemmas: radial simplex-to-disk homeomorphism and dual connectedness -/

section Helpers

private abbrev D := Metric.closedBall (0 : ℂ) 1

private def zArc (t : ℝ) : D := ⟨t.fourierChar, by
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (mem_sphere_zero_iff_norm.mp t.fourierChar.2).le⟩

private lemma fourierChar_eq_iff {a b : ℝ} :
    a.fourierChar = b.fourierChar ↔ ∃ k : ℤ, a - b = k := by
  have hcoe : a.fourierChar = b.fourierChar ↔ (a.fourierChar : ℂ) = (b.fourierChar : ℂ) :=
    Subtype.ext_iff
  rw [hcoe, Real.fourierChar_apply, Real.fourierChar_apply, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := by
      have h1 : (2 * Real.pi : ℂ) ≠ 0 := by
        exact_mod_cast (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).ne'
      exact mul_ne_zero h1 Complex.I_ne_zero
    have hdiff : ((a - b : ℝ) : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) =
        ((k : ℝ) : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) := by
      push_cast at hk ⊢
      linear_combination hk
    have hceq : ((a - b : ℝ) : ℂ) = ((k : ℝ) : ℂ) := mul_right_cancel₀ hpi hdiff
    exact_mod_cast hceq
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hceq : ((a - b : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by exact_mod_cast hk
    have hmul := congrArg (fun z : ℂ => z * ((2 * Real.pi : ℂ) * Complex.I)) hceq
    push_cast at hmul ⊢
    linear_combination hmul

private lemma fourierChar_injOn_Ico : Set.InjOn Real.fourierChar (Ico (0 : ℝ) 1) := by
  intro a ha b hb hab
  obtain ⟨k, hk⟩ := fourierChar_eq_iff.mp hab
  have hlt1 : (k : ℝ) < 1 := by linarith [ha.2, hb.1]
  have hgt1 : (-1 : ℝ) < (k : ℝ) := by linarith [ha.1, hb.2]
  have hk0 : k = 0 := by
    have h1 : k < 1 := by exact_mod_cast hlt1
    have h2 : (-1 : ℤ) < k := by exact_mod_cast hgt1
    omega
  rw [hk0, Int.cast_zero] at hk
  linarith

private lemma fourierChar_surj_Ico (u : Circle) : ∃ s ∈ Ico (0 : ℝ) 1, s.fourierChar = u := by
  let t : ℝ := Complex.arg (u : ℂ) / (2 * Real.pi)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have ht_gt : -(1 / 2 : ℝ) < t := by
    have := Complex.neg_pi_lt_arg (u : ℂ)
    rw [lt_div_iff₀ h2pi]
    linarith
  have ht_le : t ≤ 1 / 2 := by
    have := Complex.arg_le_pi (u : ℂ)
    rw [div_le_iff₀ h2pi]
    linarith
  have hu_ne : (u : ℂ) ≠ 0 := by
    intro h
    have := mem_sphere_zero_iff_norm.mp u.2
    rw [h, norm_zero] at this
    norm_num at this
  have hexp_t : t.fourierChar = u := by
    apply Subtype.ext
    rw [Real.fourierChar_apply]
    have harg : 2 * Real.pi * t = Complex.arg (u : ℂ) := mul_div_cancel₀ _ h2pi.ne'
    rw [harg]
    have hnorm := mem_sphere_zero_iff_norm.mp u.2
    have hmul := Complex.norm_mul_exp_arg_mul_I (u : ℂ)
    rw [hnorm, Complex.ofReal_one, one_mul] at hmul
    exact hmul
  by_cases hneg : t < 0
  · refine ⟨t + 1, ⟨by linarith, by linarith⟩, ?_⟩
    rw [← hexp_t, fourierChar_eq_iff]
    exact ⟨1, by ring⟩
  · push_neg at hneg
    exact ⟨t, ⟨hneg, by linarith⟩, hexp_t⟩

private def simpMin (x : stdSimplex ℝ (Fin 3)) : ℝ :=
  min (x.1 0) (min (x.1 1) (x.1 2))

private def simpRad (x : stdSimplex ℝ (Fin 3)) : ℝ :=
  1 - 3 * simpMin x

private lemma simpSum (x : stdSimplex ℝ (Fin 3)) :
    x.1 0 + x.1 1 + x.1 2 = 1 := by
  simpa [Fin.sum_univ_three] using x.2.2

private lemma simpMin_nonneg (x : stdSimplex ℝ (Fin 3)) : 0 ≤ simpMin x := by
  simp only [simpMin, le_min_iff]
  exact ⟨x.2.1 0, x.2.1 1, x.2.1 2⟩

private lemma simpRad_nonneg (x : stdSimplex ℝ (Fin 3)) : 0 ≤ simpRad x := by
  have h0 : simpMin x ≤ x.1 0 := min_le_left _ _
  have h1 : simpMin x ≤ x.1 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h2 : simpMin x ≤ x.1 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hs := simpSum x
  dsimp [simpRad]
  linarith

private lemma simpRad_le_one (x : stdSimplex ℝ (Fin 3)) : simpRad x ≤ 1 := by
  have := simpMin_nonneg x
  dsimp [simpRad]
  linarith

private lemma simpRad_eq_zero_iff (x : stdSimplex ℝ (Fin 3)) :
    simpRad x = 0 ↔ x.1 0 = 1 / 3 ∧ x.1 1 = 1 / 3 ∧ x.1 2 = 1 / 3 := by
  have h0 : simpMin x ≤ x.1 0 := min_le_left _ _
  have h1 : simpMin x ≤ x.1 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h2 : simpMin x ≤ x.1 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hs := simpSum x
  constructor
  · intro hr
    dsimp [simpRad] at hr
    have hm : simpMin x = 1 / 3 := by linarith
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hx0, hx1, hx2⟩
    dsimp [simpRad, simpMin]
    rw [hx0, hx1, hx2]
    norm_num

private def simpAngle (x : stdSimplex ℝ (Fin 3)) : ℝ :=
  let m := simpMin x
  let r := simpRad x
  if x.1 2 = m then ((x.1 1 - m) / r) / 3
  else if x.1 0 = m then (1 + (x.1 2 - m) / r) / 3
  else (2 + (x.1 0 - m) / r) / 3

private def simplexToDiskVal (x : stdSimplex ℝ (Fin 3)) : ℂ :=
  if simpRad x = 0 then 0 else (simpRad x : ℂ) * ((simpAngle x).fourierChar : ℂ)

private lemma norm_simplexToDiskVal (x : stdSimplex ℝ (Fin 3)) :
    ‖simplexToDiskVal x‖ = simpRad x := by
  dsimp [simplexToDiskVal]
  split_ifs with hr
  · rw [norm_zero, hr]
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (simpRad_nonneg x),
      mem_sphere_zero_iff_norm.mp (simpAngle x).fourierChar.2, mul_one]

private def simplexToDiskFun (x : stdSimplex ℝ (Fin 3)) : D :=
  ⟨simplexToDiskVal x, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_simplexToDiskVal]
    exact simpRad_le_one x⟩

private lemma continuous_simpMin : Continuous simpMin := by
  unfold simpMin
  refine Continuous.min ((continuous_apply 0).comp continuous_subtype_val) ?_
  exact Continuous.min ((continuous_apply 1).comp continuous_subtype_val)
    ((continuous_apply 2).comp continuous_subtype_val)

private lemma continuous_simpRad : Continuous simpRad :=
  continuous_const.sub (continuous_const.mul continuous_simpMin)

private lemma simplexToDiskVal_eq_sec0 {x : stdSimplex ℝ (Fin 3)}
    (h20 : x.1 2 ≤ x.1 0) (h21 : x.1 2 ≤ x.1 1) :
    simplexToDiskVal x =
      if simpRad x = 0 then 0
      else (simpRad x : ℂ) * ((((x.1 1 - x.1 2) / simpRad x) / 3).fourierChar : ℂ) := by
  have hm : simpMin x = x.1 2 := by
    dsimp [simpMin]
    rw [min_eq_right h21, min_eq_right h20]
  dsimp [simplexToDiskVal, simpAngle]
  rw [hm, if_pos rfl]

private lemma simplexToDiskVal_eq_sec1 {x : stdSimplex ℝ (Fin 3)}
    (h01 : x.1 0 ≤ x.1 1) (h02 : x.1 0 ≤ x.1 2) :
    simplexToDiskVal x =
      if simpRad x = 0 then 0
      else (simpRad x : ℂ) * (((1 + (x.1 2 - x.1 0) / simpRad x) / 3).fourierChar : ℂ) := by
  have hm : simpMin x = x.1 0 := by
    dsimp [simpMin]
    rw [min_eq_left (le_min h01 h02)]
  dsimp [simplexToDiskVal, simpAngle]
  split_ifs with hr h2 h0
  · rfl
  · have h2eq : x.1 2 = x.1 0 := h2.trans hm
    have hs := simpSum x
    have hr_val : simpRad x = x.1 1 - x.1 0 := by dsimp [simpRad]; rw [hm]; linarith
    have h1 : (x.1 1 - simpMin x) / simpRad x = 1 := by
      rw [hm, hr_val]; exact div_self (by rwa [← hr_val])
    have h2' : (x.1 2 - x.1 0) / simpRad x = 0 := by rw [h2eq, sub_self, zero_div]
    rw [h1, h2', add_zero]
  · rw [hm]
  · exact (h0 hm.symm).elim

private lemma simplexToDiskVal_eq_sec2 {x : stdSimplex ℝ (Fin 3)}
    (h10 : x.1 1 ≤ x.1 0) (h12 : x.1 1 ≤ x.1 2) :
    simplexToDiskVal x =
      if simpRad x = 0 then 0
      else (simpRad x : ℂ) * (((2 + (x.1 0 - x.1 1) / simpRad x) / 3).fourierChar : ℂ) := by
  have hm : simpMin x = x.1 1 := by
    dsimp [simpMin]
    rw [min_eq_left h12, min_eq_right h10]
  dsimp [simplexToDiskVal, simpAngle]
  split_ifs with hr h2 h0
  · rfl
  · have h2eq : x.1 2 = x.1 1 := h2.trans hm
    have hs := simpSum x
    have hr_val : simpRad x = x.1 0 - x.1 1 := by dsimp [simpRad]; rw [hm]; linarith
    have h1 : (x.1 1 - simpMin x) / simpRad x = 0 := by rw [hm, sub_self, zero_div]
    have h0' : (x.1 0 - x.1 1) / simpRad x = 1 := by
      rw [hr_val]; exact div_self (by rwa [← hr_val])
    rw [h1, h0']
    congr 1
    apply congrArg (fun u : Circle => (u : ℂ))
    rw [fourierChar_eq_iff]
    exact ⟨-1, by norm_num⟩
  · have h0eq : x.1 0 = x.1 1 := h0.trans hm
    have hs := simpSum x
    have hr_val : simpRad x = x.1 2 - x.1 1 := by dsimp [simpRad]; rw [hm]; linarith
    have h2' : (x.1 2 - simpMin x) / simpRad x = 1 := by
      rw [hm, hr_val]; exact div_self (by rwa [← hr_val])
    have h0' : (x.1 0 - x.1 1) / simpRad x = 0 := by rw [h0eq, sub_self, zero_div]
    rw [h2', h0']
    norm_num
  · rw [hm]

private lemma continuousAt_radial {g : stdSimplex ℝ (Fin 3) → ℝ}
    (hg : ∀ x, simpRad x ≠ 0 → ContinuousAt g x) :
    Continuous (fun x : stdSimplex ℝ (Fin 3) =>
      if simpRad x = 0 then (0 : ℂ) else (simpRad x : ℂ) * ((g x).fourierChar : ℂ)) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hr : simpRad x = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hcont := (Metric.continuousAt_iff.mp (continuous_simpRad.continuousAt (x := x))) ε hε
    obtain ⟨δ, hδ, hball⟩ := hcont
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have hry : |simpRad y - simpRad x| < ε := hball hy
    rw [hr, sub_zero, abs_of_nonneg (simpRad_nonneg y)] at hry
    simp only [hr, ite_true, dist_zero_right]
    split_ifs with hry0
    · simpa using hε
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (simpRad_nonneg y),
        mem_sphere_zero_iff_norm.mp (g y).fourierChar.2, mul_one]
      exact hry
  · have h1 : ContinuousAt (fun y : stdSimplex ℝ (Fin 3) =>
        (simpRad y : ℂ) * ((g y).fourierChar : ℂ)) x := by
      refine (Complex.continuous_ofReal.continuousAt.comp continuous_simpRad.continuousAt).mul ?_
      exact continuous_subtype_val.continuousAt.comp
        (Real.continuous_fourierChar.continuousAt.comp (hg x hr))
    refine h1.congr ?_
    filter_upwards [(isOpen_ne.preimage continuous_simpRad).mem_nhds hr] with y hy
    simp [hy]

private lemma continuous_simplexToDiskVal : Continuous simplexToDiskVal := by
  let F0 : Set (stdSimplex ℝ (Fin 3)) := {x | x.1 2 ≤ x.1 0 ∧ x.1 2 ≤ x.1 1}
  let F1 : Set (stdSimplex ℝ (Fin 3)) := {x | x.1 0 ≤ x.1 1 ∧ x.1 0 ≤ x.1 2}
  let F2 : Set (stdSimplex ℝ (Fin 3)) := {x | x.1 1 ≤ x.1 0 ∧ x.1 1 ≤ x.1 2}
  have hF0_cl : IsClosed F0 :=
    (isClosed_le ((continuous_apply 2).comp continuous_subtype_val)
      ((continuous_apply 0).comp continuous_subtype_val)).inter
    (isClosed_le ((continuous_apply 2).comp continuous_subtype_val)
      ((continuous_apply 1).comp continuous_subtype_val))
  have hF1_cl : IsClosed F1 :=
    (isClosed_le ((continuous_apply 0).comp continuous_subtype_val)
      ((continuous_apply 1).comp continuous_subtype_val)).inter
    (isClosed_le ((continuous_apply 0).comp continuous_subtype_val)
      ((continuous_apply 2).comp continuous_subtype_val))
  have hF2_cl : IsClosed F2 :=
    (isClosed_le ((continuous_apply 1).comp continuous_subtype_val)
      ((continuous_apply 0).comp continuous_subtype_val)).inter
    (isClosed_le ((continuous_apply 1).comp continuous_subtype_val)
      ((continuous_apply 2).comp continuous_subtype_val))
  have hcov : (univ : Set (stdSimplex ℝ (Fin 3))) = F0 ∪ (F1 ∪ F2) := by
    ext x
    simp only [mem_univ, mem_union, mem_setOf_eq, F0, F1, F2, true_iff]
    rcases le_total (x.1 0) (x.1 1) with h01 | h10
    · rcases le_total (x.1 0) (x.1 2) with h02 | h20
      · exact Or.inr (Or.inl ⟨h01, h02⟩)
      · exact Or.inl ⟨h20, le_trans h20 h01⟩
    · rcases le_total (x.1 1) (x.1 2) with h12 | h21
      · exact Or.inr (Or.inr ⟨h10, h12⟩)
      · exact Or.inl ⟨le_trans h21 h10, h21⟩
  have hc0 : ContinuousOn simplexToDiskVal F0 := by
    have hcont := continuousAt_radial (g := fun x => ((x.1 1 - x.1 2) / simpRad x) / 3) (fun x hr => by
      refine ContinuousAt.div_const ?_ 3
      exact ((((continuous_apply 1).comp continuous_subtype_val).sub
        ((continuous_apply 2).comp continuous_subtype_val)).continuousAt).div
        continuous_simpRad.continuousAt hr)
    exact hcont.continuousOn.congr (fun x hx => simplexToDiskVal_eq_sec0 hx.1 hx.2)
  have hc1 : ContinuousOn simplexToDiskVal F1 := by
    have hcont := continuousAt_radial (g := fun x => (1 + (x.1 2 - x.1 0) / simpRad x) / 3) (fun x hr => by
      refine ContinuousAt.div_const (continuousAt_const.add ?_) 3
      exact ((((continuous_apply 2).comp continuous_subtype_val).sub
        ((continuous_apply 0).comp continuous_subtype_val)).continuousAt).div
        continuous_simpRad.continuousAt hr)
    exact hcont.continuousOn.congr (fun x hx => simplexToDiskVal_eq_sec1 hx.1 hx.2)
  have hc2 : ContinuousOn simplexToDiskVal F2 := by
    have hcont := continuousAt_radial (g := fun x => (2 + (x.1 0 - x.1 1) / simpRad x) / 3) (fun x hr => by
      refine ContinuousAt.div_const (continuousAt_const.add ?_) 3
      exact ((((continuous_apply 0).comp continuous_subtype_val).sub
        ((continuous_apply 1).comp continuous_subtype_val)).continuousAt).div
        continuous_simpRad.continuousAt hr)
    exact hcont.continuousOn.congr (fun x hx => simplexToDiskVal_eq_sec2 hx.1 hx.2)
  rw [← continuousOn_univ, hcov]
  exact hc0.union_of_isClosed (hc1.union_of_isClosed hc2 hF1_cl hF2_cl) hF0_cl (hF1_cl.union hF2_cl)

private lemma simpAngle_mem_Ico {x : stdSimplex ℝ (Fin 3)} (hr : 0 < simpRad x) :
    simpAngle x ∈ Ico (0 : ℝ) 1 := by
  have h0 : simpMin x ≤ x.1 0 := min_le_left _ _
  have h1 : simpMin x ≤ x.1 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h2 : simpMin x ≤ x.1 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hs := simpSum x
  have hsum_sub : (x.1 0 - simpMin x) + (x.1 1 - simpMin x) + (x.1 2 - simpMin x) = simpRad x := by
    dsimp [simpRad]; linarith
  dsimp [simpAngle]
  split_ifs with hx2 hx0
  · have hle : x.1 1 - simpMin x ≤ simpRad x := by linarith
    have hq0 : 0 ≤ (x.1 1 - simpMin x) / simpRad x := div_nonneg (by linarith) hr.le
    have hq1 : (x.1 1 - simpMin x) / simpRad x ≤ 1 := (div_le_one hr).mpr hle
    exact ⟨by linarith, by linarith⟩
  · have hle : x.1 2 - simpMin x ≤ simpRad x := by linarith
    have hq0 : 0 ≤ (x.1 2 - simpMin x) / simpRad x := div_nonneg (by linarith) hr.le
    have hq1 : (x.1 2 - simpMin x) / simpRad x ≤ 1 := (div_le_one hr).mpr hle
    exact ⟨by linarith, by linarith⟩
  · have hx1 : x.1 1 = simpMin x := by
      have : simpMin x = x.1 0 ∨ simpMin x = x.1 1 ∨ simpMin x = x.1 2 := by
        dsimp [simpMin]
        rcases min_choice (x.1 0) (min (x.1 1) (x.1 2)) with h | h
        · exact Or.inl h
        · rw [h]
          rcases min_choice (x.1 1) (x.1 2) with h' | h'
          · exact Or.inr (Or.inl h')
          · exact Or.inr (Or.inr h')
      rcases this with h | h | h
      · exact (hx0 h.symm).elim
      · exact h.symm
      · exact (hx2 h.symm).elim
    have hlt2 : simpMin x < x.1 2 := lt_of_le_of_ne h2 (Ne.symm hx2)
    have hlt : x.1 0 - simpMin x < simpRad x := by linarith
    have hq0 : 0 ≤ (x.1 0 - simpMin x) / simpRad x := div_nonneg (by linarith) hr.le
    have hq1 : (x.1 0 - simpMin x) / simpRad x < 1 := (div_lt_one hr).mpr hlt
    exact ⟨by linarith, by linarith⟩

private lemma simplex_eq_of_rad_angle {x y : stdSimplex ℝ (Fin 3)}
    (hrx : 0 < simpRad x) (hry : 0 < simpRad y)
    (hr : simpRad x = simpRad y) (ha : simpAngle x = simpAngle y) : x = y := by
  have hm : simpMin x = simpMin y := by dsimp [simpRad] at hr; linarith
  have recover : ∀ z : stdSimplex ℝ (Fin 3), 0 < simpRad z →
      (simpAngle z ≤ 1 / 3 → z.1 2 = simpMin z ∧ z.1 1 = simpMin z + 3 * simpAngle z * simpRad z ∧
        z.1 0 = 1 - z.1 1 - z.1 2) ∧
      (1 / 3 < simpAngle z → simpAngle z ≤ 2 / 3 →
        z.1 0 = simpMin z ∧ z.1 2 = simpMin z + (3 * simpAngle z - 1) * simpRad z ∧
        z.1 1 = 1 - z.1 0 - z.1 2) ∧
      (2 / 3 < simpAngle z →
        z.1 1 = simpMin z ∧ z.1 0 = simpMin z + (3 * simpAngle z - 2) * simpRad z ∧
        z.1 2 = 1 - z.1 0 - z.1 1) := by
    intro z hrz
    have hz0 : simpMin z ≤ z.1 0 := min_le_left _ _
    have hz1 : simpMin z ≤ z.1 1 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hz2 : simpMin z ≤ z.1 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hzs := simpSum z
    have hsum_sub : (z.1 0 - simpMin z) + (z.1 1 - simpMin z) + (z.1 2 - simpMin z) = simpRad z := by
      dsimp [simpRad]; linarith
    refine ⟨?_, ?_, ?_⟩
    · intro hle
      dsimp [simpAngle] at hle ⊢
      split_ifs at hle ⊢ with h2 h0
      · have hq : 3 * (((z.1 1 - simpMin z) / simpRad z) / 3) * simpRad z = z.1 1 - simpMin z := by
          field_simp [hrz.ne']
        exact ⟨h2, by linarith, by linarith⟩
      · have h2gt : simpMin z < z.1 2 := lt_of_le_of_ne hz2 (Ne.symm h2)
        have hq : 0 < (z.1 2 - simpMin z) / simpRad z := div_pos (by linarith) hrz
        linarith
      · have h0gt : simpMin z < z.1 0 := lt_of_le_of_ne hz0 (Ne.symm h0)
        have hq : 0 < (z.1 0 - simpMin z) / simpRad z := div_pos (by linarith) hrz
        linarith
    · intro hgt hle
      dsimp [simpAngle] at hgt hle ⊢
      split_ifs at hgt hle ⊢ with h2 h0
      · have hq : (z.1 1 - simpMin z) / simpRad z ≤ 1 := (div_le_one hrz).mpr (by linarith)
        linarith
      · have hq : (3 * ((1 + (z.1 2 - simpMin z) / simpRad z) / 3) - 1) * simpRad z =
            z.1 2 - simpMin z := by field_simp [hrz.ne']; ring
        exact ⟨h0, by linarith, by linarith⟩
      · have h0gt : simpMin z < z.1 0 := lt_of_le_of_ne hz0 (Ne.symm h0)
        have hq : 0 < (z.1 0 - simpMin z) / simpRad z := div_pos (by linarith) hrz
        linarith
    · intro hgt
      dsimp [simpAngle] at hgt ⊢
      split_ifs at hgt ⊢ with h2 h0
      · have hq : (z.1 1 - simpMin z) / simpRad z ≤ 1 := (div_le_one hrz).mpr (by linarith)
        linarith
      · have hq : (z.1 2 - simpMin z) / simpRad z ≤ 1 := (div_le_one hrz).mpr (by linarith)
        linarith
      · have h1eq : z.1 1 = simpMin z := by
          have : simpMin z = z.1 0 ∨ simpMin z = z.1 1 ∨ simpMin z = z.1 2 := by
            dsimp [simpMin]
            rcases min_choice (z.1 0) (min (z.1 1) (z.1 2)) with h | h
            · exact Or.inl h
            · rw [h]
              rcases min_choice (z.1 1) (z.1 2) with h' | h'
              · exact Or.inr (Or.inl h')
              · exact Or.inr (Or.inr h')
          rcases this with h | h | h
          · exact (h0 h.symm).elim
          · exact h.symm
          · exact (h2 h.symm).elim
        have hq : (3 * ((2 + (z.1 0 - simpMin z) / simpRad z) / 3) - 2) * simpRad z =
            z.1 0 - simpMin z := by field_simp [hrz.ne']; ring
        exact ⟨h1eq, by linarith, by linarith⟩
  obtain ⟨rx1, rx2, rx3⟩ := recover x hrx
  obtain ⟨ry1, ry2, ry3⟩ := recover y hry
  apply Subtype.ext
  funext k
  by_cases h1 : simpAngle x ≤ 1 / 3
  · obtain ⟨hx2, hx1, hx0⟩ := rx1 h1
    obtain ⟨hy2, hy1, hy0⟩ := ry1 (ha ▸ h1)
    rw [← hm] at hy2
    rw [← hm, ← hr, ← ha] at hy1
    fin_cases k
    · change x.1 0 = y.1 0; linarith
    · change x.1 1 = y.1 1; linarith
    · change x.1 2 = y.1 2; linarith
  · push_neg at h1
    by_cases h2 : simpAngle x ≤ 2 / 3
    · obtain ⟨hx0, hx2, hx1⟩ := rx2 h1 h2
      obtain ⟨hy0, hy2, hy1⟩ := ry2 (ha ▸ h1) (ha ▸ h2)
      rw [← hm] at hy0
      rw [← hm, ← hr, ← ha] at hy2
      fin_cases k
      · change x.1 0 = y.1 0; linarith
      · change x.1 1 = y.1 1; linarith
      · change x.1 2 = y.1 2; linarith
    · push_neg at h2
      obtain ⟨hx1, hx0, hx2⟩ := rx3 h2
      obtain ⟨hy1, hy0, hy2⟩ := ry3 (ha ▸ h2)
      rw [← hm] at hy1
      rw [← hm, ← hr, ← ha] at hy0
      fin_cases k
      · change x.1 0 = y.1 0; linarith
      · change x.1 1 = y.1 1; linarith
      · change x.1 2 = y.1 2; linarith

private lemma injective_simplexToDiskFun : Function.Injective simplexToDiskFun := by
  intro x y hxy
  have hval : simplexToDiskVal x = simplexToDiskVal y := congrArg Subtype.val hxy
  have hrad : simpRad x = simpRad y := by
    rw [← norm_simplexToDiskVal x, ← norm_simplexToDiskVal y, hval]
  by_cases hr : simpRad x = 0
  · have hrx := (simpRad_eq_zero_iff x).mp hr
    have hry := (simpRad_eq_zero_iff y).mp (hrad ▸ hr)
    apply Subtype.ext
    funext k
    fin_cases k
    · exact hrx.1.trans hry.1.symm
    · exact hrx.2.1.trans hry.2.1.symm
    · exact hrx.2.2.trans hry.2.2.symm
  · have hrx_pos : 0 < simpRad x := lt_of_le_of_ne (simpRad_nonneg x) (Ne.symm hr)
    have hry_pos : 0 < simpRad y := hrad ▸ hrx_pos
    have hfc : (simpAngle x).fourierChar = (simpAngle y).fourierChar := by
      apply Subtype.ext
      dsimp [simplexToDiskVal] at hval
      rw [if_neg hr, if_neg (hrad ▸ hr), hrad] at hval
      have hne : (simpRad y : ℂ) ≠ 0 := by exact_mod_cast hry_pos.ne'
      exact mul_left_cancel₀ hne hval
    have ha : simpAngle x = simpAngle y :=
      fourierChar_injOn_Ico (simpAngle_mem_Ico hrx_pos) (simpAngle_mem_Ico hry_pos) hfc
    exact simplex_eq_of_rad_angle hrx_pos hry_pos hrad ha

private lemma surjective_simplexToDiskFun : Function.Surjective simplexToDiskFun := by
  intro w
  by_cases hw0 : w.1 = 0
  · refine ⟨⟨fun _ => (1 / 3 : ℝ), ⟨fun _ => by norm_num, by simp [Fin.sum_univ_three]⟩⟩, ?_⟩
    apply Subtype.ext
    rw [hw0]
    have hr0 : simpRad ⟨fun _ => (1 / 3 : ℝ), ⟨fun _ => by norm_num, by simp [Fin.sum_univ_three]⟩⟩ = 0 := by
      rw [simpRad_eq_zero_iff]; exact ⟨rfl, rfl, rfl⟩
    change simplexToDiskVal _ = 0
    dsimp [simplexToDiskVal]
    rw [if_pos hr0]
  · let r : ℝ := ‖w.1‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hw0
    have hr_le : r ≤ 1 := by
      have hw2 : w.1 ∈ Metric.closedBall (0 : ℂ) 1 := w.2
      rwa [Metric.mem_closedBall, dist_zero_right] at hw2
    let u : Circle := ⟨w.1 / (r : ℂ), by
      change w.1 / (r : ℂ) ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr_pos, div_self hr_pos.ne']⟩
    obtain ⟨s, hs, hsu⟩ := fourierChar_surj_Ico u
    let m : ℝ := (1 - r) / 3
    have hm_nonneg : 0 ≤ m := by dsimp [m]; linarith
    have hw_eq : (r : ℂ) * (s.fourierChar : ℂ) = w.1 := by
      rw [hsu]
      change (r : ℂ) * (w.1 / (r : ℂ)) = w.1
      have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
      exact mul_div_cancel₀ _ hrC
    by_cases hs1 : s ≤ 1 / 3
    · let x : stdSimplex ℝ (Fin 3) :=
        ⟨![m + (1 - 3 * s) * r, m + 3 * s * r, m], by
          refine ⟨?_, ?_⟩
          · intro k; fin_cases k
            · change 0 ≤ m + (1 - 3 * s) * r; nlinarith [hs.1, hs1]
            · change 0 ≤ m + 3 * s * r; nlinarith [hs.1]
            · change 0 ≤ m; exact hm_nonneg
          · simp [Fin.sum_univ_three, m]; ring⟩
      refine ⟨x, Subtype.ext ?_⟩
      have h20 : x.1 2 ≤ x.1 0 := by change m ≤ m + (1 - 3 * s) * r; nlinarith [hs1]
      have h21 : x.1 2 ≤ x.1 1 := by change m ≤ m + 3 * s * r; nlinarith [hs.1]
      have hmin : simpMin x = m := by dsimp [simpMin]; rw [min_eq_right h21, min_eq_right h20]; rfl
      have hrad : simpRad x = r := by dsimp [simpRad]; rw [hmin]; dsimp [m]; ring
      change simplexToDiskVal x = w.1
      rw [simplexToDiskVal_eq_sec0 h20 h21, if_neg (hrad ▸ hr_pos.ne'), hrad]
      have hang : ((x.1 1 - x.1 2) / r) / 3 = s := by
        change (((m + 3 * s * r) - m) / r) / 3 = s
        field_simp [hr_pos.ne']; ring
      rw [hang, hw_eq]
    · push_neg at hs1
      by_cases hs2 : s ≤ 2 / 3
      · let x : stdSimplex ℝ (Fin 3) :=
          ⟨![m, m + (2 - 3 * s) * r, m + (3 * s - 1) * r], by
            refine ⟨?_, ?_⟩
            · intro k; fin_cases k
              · change 0 ≤ m; exact hm_nonneg
              · change 0 ≤ m + (2 - 3 * s) * r; nlinarith [hs2]
              · change 0 ≤ m + (3 * s - 1) * r; nlinarith [hs1]
            · simp [Fin.sum_univ_three, m]; ring⟩
        refine ⟨x, Subtype.ext ?_⟩
        have h01 : x.1 0 ≤ x.1 1 := by change m ≤ m + (2 - 3 * s) * r; nlinarith [hs2]
        have h02 : x.1 0 ≤ x.1 2 := by change m ≤ m + (3 * s - 1) * r; nlinarith [hs1]
        have hmin : simpMin x = m := by dsimp [simpMin]; rw [min_eq_left (le_min h01 h02)]; rfl
        have hrad : simpRad x = r := by dsimp [simpRad]; rw [hmin]; dsimp [m]; ring
        change simplexToDiskVal x = w.1
        rw [simplexToDiskVal_eq_sec1 h01 h02, if_neg (hrad ▸ hr_pos.ne'), hrad]
        have hang : (1 + (x.1 2 - x.1 0) / r) / 3 = s := by
          change (1 + ((m + (3 * s - 1) * r) - m) / r) / 3 = s
          field_simp [hr_pos.ne']; ring
        rw [hang, hw_eq]
      · push_neg at hs2
        let x : stdSimplex ℝ (Fin 3) :=
          ⟨![m + (3 * s - 2) * r, m, m + (3 - 3 * s) * r], by
            refine ⟨?_, ?_⟩
            · intro k; fin_cases k
              · change 0 ≤ m + (3 * s - 2) * r; nlinarith [hs2]
              · change 0 ≤ m; exact hm_nonneg
              · change 0 ≤ m + (3 - 3 * s) * r; nlinarith [hs.2]
            · simp [Fin.sum_univ_three, m]; ring⟩
        refine ⟨x, Subtype.ext ?_⟩
        have h10 : x.1 1 ≤ x.1 0 := by change m ≤ m + (3 * s - 2) * r; nlinarith [hs2]
        have h12 : x.1 1 ≤ x.1 2 := by change m ≤ m + (3 - 3 * s) * r; nlinarith [hs.2]
        have hmin : simpMin x = m := by dsimp [simpMin]; rw [min_eq_left h12, min_eq_right h10]; rfl
        have hrad : simpRad x = r := by dsimp [simpRad]; rw [hmin]; dsimp [m]; ring
        change simplexToDiskVal x = w.1
        rw [simplexToDiskVal_eq_sec2 h10 h12, if_neg (hrad ▸ hr_pos.ne'), hrad]
        have hang : (2 + (x.1 0 - x.1 1) / r) / 3 = s := by
          change (2 + ((m + (3 * s - 2) * r) - m) / r) / 3 = s
          field_simp [hr_pos.ne']; ring
        rw [hang, hw_eq]

private def simplexToDisk : stdSimplex ℝ (Fin 3) ≃ₜ D :=
  (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective simplexToDiskFun ⟨injective_simplexToDiskFun, surjective_simplexToDiskFun⟩)
    (continuous_simplexToDiskVal.subtype_mk _))

private lemma simplexToDisk_edgePoint (i : Fin 3) (t : Icc (0 : ℝ) 1) :
    simplexToDisk (edgePoint i t) = zArc ((i.val + t.val) / 3) := by
  apply Subtype.ext
  fin_cases i
  · change simplexToDiskVal (edgePoint 0 t) = (((0 : ℕ) + t.val) / 3 : ℝ).fourierChar
    have h20 : (edgePoint 0 t).1 2 ≤ (edgePoint 0 t).1 0 := by
      simp [edgePoint]; linarith [t.2.2]
    have h21 : (edgePoint 0 t).1 2 ≤ (edgePoint 0 t).1 1 := by
      simp [edgePoint]; exact t.2.1
    have hmin : simpMin (edgePoint 0 t) = 0 := by
      dsimp [simpMin]; rw [min_eq_right h21, min_eq_right h20]; simp [edgePoint]
    have hrad : simpRad (edgePoint 0 t) = 1 := by
      dsimp [simpRad]; rw [hmin]; norm_num
    rw [simplexToDiskVal_eq_sec0 h20 h21, if_neg (by rw [hrad]; norm_num), hrad]
    simp [edgePoint]
  · change simplexToDiskVal (edgePoint 1 t) = (((1 : ℕ) + t.val) / 3 : ℝ).fourierChar
    have h01 : (edgePoint 1 t).1 0 ≤ (edgePoint 1 t).1 1 := by
      simp [edgePoint]; linarith [t.2.2]
    have h02 : (edgePoint 1 t).1 0 ≤ (edgePoint 1 t).1 2 := by
      simp [edgePoint]; exact t.2.1
    have hmin : simpMin (edgePoint 1 t) = 0 := by
      dsimp [simpMin]; rw [min_eq_left (le_min h01 h02)]; simp [edgePoint]
    have hrad : simpRad (edgePoint 1 t) = 1 := by
      dsimp [simpRad]; rw [hmin]; norm_num
    rw [simplexToDiskVal_eq_sec1 h01 h02, if_neg (by rw [hrad]; norm_num), hrad]
    simp [edgePoint]
  · change simplexToDiskVal (edgePoint 2 t) = (((2 : ℕ) + t.val) / 3 : ℝ).fourierChar
    have h10 : (edgePoint 2 t).1 1 ≤ (edgePoint 2 t).1 0 := by
      simp [edgePoint]; exact t.2.1
    have h12 : (edgePoint 2 t).1 1 ≤ (edgePoint 2 t).1 2 := by
      simp [edgePoint]; linarith [t.2.2]
    have hmin : simpMin (edgePoint 2 t) = 0 := by
      dsimp [simpMin]; rw [min_eq_left h12, min_eq_right h10]; simp [edgePoint]
    have hrad : simpRad (edgePoint 2 t) = 1 := by
      dsimp [simpRad]; rw [hmin]; norm_num
    rw [simplexToDiskVal_eq_sec2 h10 h12, if_neg (by rw [hrad]; norm_num), hrad]
    simp [edgePoint]

private def quotSimplexToTri {m : ℕ} (glue : Fin m × Fin 3 → Fin m × Fin 3) :
    Quot (SimplexRel glue) ≃ₜ
      Quot (fun (u v : Fin m × D) =>
        ∃ (a : Fin m) (i : Fin 3) (t : Icc (0 : ℝ) 1),
          u = (a, zArc ((i.val + t.val) / 3)) ∧
          v = ((glue (a, i)).1, zArc (((glue (a, i)).2.val + 1 - t.val) / 3))) := by
  let TriR (u v : Fin m × D) : Prop :=
    ∃ (a : Fin m) (i : Fin 3) (t : Icc (0 : ℝ) 1),
      u = (a, zArc ((i.val + t.val) / 3)) ∧
      v = ((glue (a, i)).1, zArc (((glue (a, i)).2.val + 1 - t.val) / 3))
  let Φ : Fin m × stdSimplex ℝ (Fin 3) ≃ₜ Fin m × D := Homeomorph.prodCongr (Homeomorph.refl _) simplexToDisk
  let fwd : Quot (SimplexRel glue) → Quot TriR :=
    Quot.lift (fun p => Quot.mk TriR (Φ p)) (by
      rintro u v ⟨a, i, t, rfl, rfl⟩
      apply Quot.sound
      refine ⟨a, i, t, ?_, ?_⟩
      · exact Prod.ext rfl (simplexToDisk_edgePoint i t)
      · refine Prod.ext rfl ?_
        have h := simplexToDisk_edgePoint (glue (a, i)).2
          ⟨1 - t.val, ⟨by linarith [t.2.2], by linarith [t.2.1]⟩⟩
        have hring : (((glue (a, i)).2.val : ℝ) + (1 - t.val)) / 3 =
            (((glue (a, i)).2.val : ℝ) + 1 - t.val) / 3 := by ring
        change simplexToDisk (edgePoint (glue (a, i)).2 ⟨1 - t.val, _⟩) = _
        rw [h, hring])
  let bwd : Quot TriR → Quot (SimplexRel glue) :=
    Quot.lift (fun p => Quot.mk (SimplexRel glue) (Φ.symm p)) (by
      rintro u v ⟨a, i, t, rfl, rfl⟩
      apply Quot.sound
      refine ⟨a, i, t, ?_, ?_⟩
      · exact Φ.symm_apply_eq.mpr (Prod.ext rfl (simplexToDisk_edgePoint i t).symm)
      · have h := simplexToDisk_edgePoint (glue (a, i)).2
          ⟨1 - t.val, ⟨by linarith [t.2.2], by linarith [t.2.1]⟩⟩
        have hring : (((glue (a, i)).2.val : ℝ) + (1 - t.val)) / 3 =
            (((glue (a, i)).2.val : ℝ) + 1 - t.val) / 3 := by ring
        have h' : zArc (((glue (a, i)).2.val + 1 - t.val) / 3) =
            simplexToDisk (edgePoint (glue (a, i)).2 ⟨1 - t.val, ⟨by linarith [t.2.2], by linarith [t.2.1]⟩⟩) := by
          rw [h, hring]
        exact Φ.symm_apply_eq.mpr (Prod.ext rfl h'))
  refine
    { toFun := fwd
      invFun := bwd
      left_inv := by
        intro q
        refine Quot.inductionOn q (fun p => ?_)
        change Quot.mk _ (Φ.symm (Φ p)) = Quot.mk _ p
        rw [Φ.symm_apply_apply]
      right_inv := by
        intro q
        refine Quot.inductionOn q (fun p => ?_)
        change Quot.mk _ (Φ (Φ.symm p)) = Quot.mk _ p
        rw [Φ.apply_symm_apply]
      continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp Φ.continuous)
      continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp Φ.symm.continuous) }

/-- Removing a finite set of points from a connected smooth 2-manifold leaves a
preconnected space. -/
private lemma isPreconnected_compl_finite_of_manifold
    {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
    [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    {P : Set S} (hP : P.Finite) : IsPreconnected Pᶜ := by
  intro U V hU hV hcov hneU hneV
  by_contra hdisj
  have hUV : Pᶜ ∩ (U ∩ V) = ∅ := Set.not_nonempty_iff_eq_empty.mp hdisj
  let U' : Set S := U ∪ {p ∈ P | ∃ W : Set S, IsOpen W ∧ p ∈ W ∧ W \ {p} ⊆ U}
  let V' : Set S := V ∪ {p ∈ P | ∃ W : Set S, IsOpen W ∧ p ∈ W ∧ W \ {p} ⊆ V}
  have hU'_open : IsOpen U' := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    rcases hx with hxU | ⟨_, W, hW, hxW, hWU⟩
    · exact ⟨U, subset_union_left, hU, hxU⟩
    · refine ⟨W, ?_, hW, hxW⟩
      intro y hy
      by_cases hyx : y = x
      · exact hyx ▸ Or.inr ⟨‹x ∈ P›, W, hW, hxW, hWU⟩
      · exact Or.inl (hWU ⟨hy, hyx⟩)
  have hV'_open : IsOpen V' := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    rcases hx with hxV | ⟨_, W, hW, hxW, hWV⟩
    · exact ⟨V, subset_union_left, hV, hxV⟩
    · refine ⟨W, ?_, hW, hxW⟩
      intro y hy
      by_cases hyx : y = x
      · exact hyx ▸ Or.inr ⟨‹x ∈ P›, W, hW, hxW, hWV⟩
      · exact Or.inl (hWV ⟨hy, hyx⟩)
  have hno_iso : ∀ x : S, ¬ IsOpen ({x} : Set S) := by
    intro x hopen
    let c := chartAt Coordinates x
    have hxsrc : x ∈ c.source := mem_chart_source Coordinates x
    have himg_open : IsOpen (c '' ({x} : Set S)) :=
      c.isOpen_image_of_subset_source hopen (singleton_subset_iff.mpr hxsrc)
    rw [image_singleton] at himg_open
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp himg_open (c x) rfl
    let v : Coordinates := WithLp.toLp 2 ![ε / 2, 0]
    have hv_norm : ‖v‖ = ε / 2 := by
      rw [EuclideanSpace.norm_eq]
      simp [v, Fin.sum_univ_two, Real.sqrt_sq (by linarith : 0 ≤ ε / 2)]
    have hmem : c x + v ∈ Metric.ball (c x) ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hv_norm]; linarith
    have heq : c x + v = c x := hball hmem
    have hv0 : v = 0 := by simpa using congrArg (fun z => z - c x) heq
    rw [hv0, norm_zero] at hv_norm
    linarith
  have hdisj' : Disjoint U' V' := by
    rw [Set.disjoint_iff]
    intro x ⟨hxU', hxV'⟩
    by_cases hxP : x ∈ P
    · have hW1 : ∃ W1 : Set S, IsOpen W1 ∧ x ∈ W1 ∧ W1 \ {x} ⊆ U := by
        rcases hxU' with hxU | ⟨_, h⟩
        · exact ⟨U, hU, hxU, diff_subset⟩
        · exact h
      have hW2 : ∃ W2 : Set S, IsOpen W2 ∧ x ∈ W2 ∧ W2 \ {x} ⊆ V := by
        rcases hxV' with hxV | ⟨_, h⟩
        · exact ⟨V, hV, hxV, diff_subset⟩
        · exact h
      obtain ⟨W1, hW1o, hxW1, hW1U⟩ := hW1
      obtain ⟨W2, hW2o, hxW2, hW2V⟩ := hW2
      have hPdiff_cl : IsClosed (P \ {x}) := (hP.subset diff_subset).isClosed
      let W := (W1 ∩ W2) \ (P \ {x})
      have hWo : IsOpen W := (hW1o.inter hW2o).sdiff hPdiff_cl
      have hxW : x ∈ W := ⟨⟨hxW1, hxW2⟩, fun h => h.2 rfl⟩
      have hWeq : W = {x} := by
        ext y
        constructor
        · intro hy
          by_contra hyx
          have hyPc : y ∈ Pᶜ := fun hyP => hy.2 ⟨hyP, hyx⟩
          have hyU : y ∈ U := hW1U ⟨hy.1.1, hyx⟩
          have hyV : y ∈ V := hW2V ⟨hy.1.2, hyx⟩
          have : y ∈ Pᶜ ∩ (U ∩ V) := ⟨hyPc, hyU, hyV⟩
          rw [hUV] at this
          exact this
        · intro hy; rw [hy]; exact hxW
      rw [hWeq] at hWo
      exact hno_iso x hWo
    · have hxU : x ∈ U := by
        rcases hxU' with h | ⟨hP', _⟩
        · exact h
        · exact (hxP hP').elim
      have hxV : x ∈ V := by
        rcases hxV' with h | ⟨hP', _⟩
        · exact h
        · exact (hxP hP').elim
      have : x ∈ Pᶜ ∩ (U ∩ V) := ⟨hxP, hxU, hxV⟩
      rw [hUV] at this
      exact this
  have hcov' : U' ∪ V' = univ := by
    ext x
    simp only [mem_univ, iff_true, mem_union]
    by_cases hxP : x ∈ P
    · let c := chartAt Coordinates x
      have hxsrc : x ∈ c.source := mem_chart_source Coordinates x
      have hPdiff_cl : IsClosed (P \ {x}) := (hP.subset diff_subset).isClosed
      let O : Set S := c.source \ (P \ {x})
      have hOo : IsOpen O := c.open_source.sdiff hPdiff_cl
      have hxO : x ∈ O := ⟨hxsrc, fun h => h.2 rfl⟩
      have hO_img_open : IsOpen (c '' O) :=
        c.isOpen_image_of_subset_source hOo diff_subset
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO_img_open (c x) ⟨x, hxO, rfl⟩
      have hball_tgt : Metric.ball (c x) r ⊆ c.target :=
        hball.trans (image_subset_iff.mpr (fun y hy => c.map_source hy.1))
      let W : Set S := c.symm '' Metric.ball (c x) r
      have hWo : IsOpen W := c.symm.isOpen_image_of_subset_source Metric.isOpen_ball hball_tgt
      have hxW : x ∈ W := ⟨c x, Metric.mem_ball_self hr, c.left_inv hxsrc⟩
      have hW_sub_O : W ⊆ O := by
        rintro y ⟨z, hz, rfl⟩
        obtain ⟨y', hy'O, hy'eq⟩ := hball hz
        have : c.symm z = y' := by rw [← hy'eq, c.left_inv hy'O.1]
        rwa [this]
      have hWdiff_sub_Pc : W \ {x} ⊆ Pᶜ := by
        intro y ⟨hyW, hyx⟩ hyP
        exact (hW_sub_O hyW).2 ⟨hyP, hyx⟩
      have hball_conn : IsConnected (Metric.ball (c x) r \ {c x}) := by
        have hrank : 1 < Module.rank ℝ Coordinates := by
          rw [← Module.finrank_eq_rank]
          simp [Coordinates]
        have hcompl : IsConnected ({(0 : Coordinates)}ᶜ : Set Coordinates) :=
          isConnected_compl_singleton_of_one_lt_rank hrank 0
        let φ := OpenPartialHomeomorph.univBall (c x) r
        have hφ_tgt : φ.target = Metric.ball (c x) r := OpenPartialHomeomorph.univBall_target (c x) hr
        have heq : φ '' ({(0 : Coordinates)}ᶜ : Set Coordinates) =
            Metric.ball (c x) r \ {c x} := by
          ext z
          constructor
          · rintro ⟨v, hv, rfl⟩
            refine ⟨?_, ?_⟩
            · have : φ v ∈ φ.target := φ.map_source (by simp [φ])
              rwa [hφ_tgt] at this
            · intro hzx
              apply hv
              have := congrArg φ.symm hzx
              rw [φ.left_inv (by simp [φ]), OpenPartialHomeomorph.univBall_symm_apply_center] at this
              exact this
          · rintro ⟨hzb, hzx⟩
            have hzt : z ∈ φ.target := by rwa [hφ_tgt]
            refine ⟨φ.symm z, ?_, φ.right_inv hzt⟩
            intro h0
            apply hzx
            have := congrArg φ h0
            rw [φ.right_inv hzt] at this
            have h0c : φ 0 = c x := by
              have h1 := OpenPartialHomeomorph.univBall_symm_apply_center (c x) r
              have h2 := congrArg φ h1
              rw [φ.right_inv (by rw [hφ_tgt]; exact Metric.mem_ball_self hr)] at h2
              exact h2.symm
            exact this.trans h0c
        rw [← heq]
        exact hcompl.image φ (φ.continuousOn.mono (by simp [φ]))
      have hWdiff_eq : W \ {x} = c.symm '' (Metric.ball (c x) r \ {c x}) := by
        ext y
        constructor
        · rintro ⟨⟨z, hzb, rfl⟩, hyx⟩
          refine ⟨z, ⟨hzb, ?_⟩, rfl⟩
          intro hzx
          have hzx' : z = c x := hzx
          apply hyx
          change c.symm z = x
          rw [hzx', c.left_inv hxsrc]
        · rintro ⟨z, ⟨hzb, hzx⟩, rfl⟩
          refine ⟨⟨z, hzb, rfl⟩, ?_⟩
          intro hsym
          have hsym' : c.symm z = x := hsym
          apply hzx
          change z = c x
          have h1 : c (c.symm z) = c x := congrArg c hsym'
          rwa [c.right_inv (hball_tgt hzb)] at h1
      have hWdiff_conn : IsConnected (W \ {x}) := by
        rw [hWdiff_eq]
        exact hball_conn.image c.symm (c.symm.continuousOn.mono (diff_subset.trans hball_tgt))
      have hWdiff_sub_UV : W \ {x} ⊆ U ∪ V := hWdiff_sub_Pc.trans hcov
      by_cases hWU : (W \ {x} ∩ U).Nonempty
      · by_cases hWV : (W \ {x} ∩ V).Nonempty
        · obtain ⟨y, hyW, hyU, hyV⟩ := hWdiff_conn.isPreconnected U V hU hV hWdiff_sub_UV hWU hWV
          have : y ∈ Pᶜ ∩ (U ∩ V) := ⟨hWdiff_sub_Pc hyW, hyU, hyV⟩
          rw [hUV] at this
          exact this.elim
        · rw [Set.not_nonempty_iff_eq_empty] at hWV
          left
          refine Or.inr ⟨hxP, W, hWo, hxW, ?_⟩
          intro y hy
          rcases hWdiff_sub_UV hy with hyU | hyV
          · exact hyU
          · exfalso
            have : y ∈ W \ {x} ∩ V := ⟨hy, hyV⟩
            rw [hWV] at this
            exact this
      · rw [Set.not_nonempty_iff_eq_empty] at hWU
        right
        refine Or.inr ⟨hxP, W, hWo, hxW, ?_⟩
        intro y hy
        rcases hWdiff_sub_UV hy with hyU | hyV
        · exfalso
          have : y ∈ W \ {x} ∩ U := ⟨hy, hyU⟩
          rw [hWU] at this
          exact this
        · exact hyV
    · rcases hcov hxP with hxU | hxV
      · exact Or.inl (Or.inl hxU)
      · exact Or.inr (Or.inl hxV)
  have hneU' : U'.Nonempty := by
    obtain ⟨x, _, hxU⟩ := hneU
    exact ⟨x, Or.inl hxU⟩
  have hneV' : V'.Nonempty := by
    obtain ⟨x, _, hxV⟩ := hneV
    exact ⟨x, Or.inl hxV⟩
  have hpre : IsPreconnected (univ : Set S) := isPreconnected_univ
  obtain ⟨x, _, hxU', hxV'⟩ := hpre U' V' hU'_open hV'_open (by rw [hcov'])
    (by simpa using hneU') (by simpa using hneV')
  exact Set.disjoint_left.mp hdisj' hxU' hxV'

private lemma dual_connected_of_manifold_triangulation
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    {m : ℕ} (glue : Fin m × Fin 3 → Fin m × Fin 3)
    (hinv : Function.Involutive glue)
    (e : S ≃ₜ Quot (fun (u v : Fin m × D) =>
      ∃ (a : Fin m) (i : Fin 3) (t : Icc (0 : ℝ) 1),
        u = (a, zArc ((i.val + t.val) / 3)) ∧
        v = ((glue (a, i)).1, zArc (((glue (a, i)).2.val + 1 - t.val) / 3)))) :
    ∀ a b : Fin m, Relation.ReflTransGen
      (fun x y => ∃ i : Fin 3, (glue (x, i)).1 = y) a b := by
  classical
  let TriR (u v : Fin m × D) : Prop :=
    ∃ (a : Fin m) (i : Fin 3) (t : Icc (0 : ℝ) 1),
      u = (a, zArc ((i.val + t.val) / 3)) ∧
      v = ((glue (a, i)).1, zArc (((glue (a, i)).2.val + 1 - t.val) / 3))
  let step (x y : Fin m) : Prop := ∃ i : Fin 3, (glue (x, i)).1 = y
  intro a b
  let A : Set (Fin m) := {c | Relation.ReflTransGen step a c}
  by_contra hnot
  have hA_closed : ∀ c ∈ A, ∀ i : Fin 3, (glue (c, i)).1 ∈ A := by
    intro c hc i
    exact Relation.ReflTransGen.tail hc ⟨i, rfl⟩
  have hA_iff : ∀ c : Fin m, ∀ i : Fin 3, c ∈ A ↔ (glue (c, i)).1 ∈ A := by
    intro c i
    constructor
    · intro hc; exact hA_closed c hc i
    · intro hgi
      have hback := hA_closed (glue (c, i)).1 hgi (glue (c, i)).2
      rwa [Prod.mk.eta, hinv (c, i)] at hback
  let isVert (w : D) : Prop := ∃ i : Fin 3, w = zArc ((i.val : ℝ) / 3)
  have hvert_arc : ∀ (i : Fin 3) (t : Icc (0 : ℝ) 1),
      isVert (zArc ((i.val + t.val) / 3)) ↔ t.val = 0 ∨ t.val = 1 := by
    intro i t
    constructor
    · rintro ⟨j, hj⟩
      have hfc : ((i.val + t.val) / 3 : ℝ).fourierChar = ((j.val : ℝ) / 3).fourierChar := by
        apply Subtype.ext
        exact congrArg (fun d : D => (d : ℂ)) hj
      by_cases ht1 : t.val = 1
      · exact Or.inr ht1
      · left
        have hlt1 : t.val < 1 := lt_of_le_of_ne t.2.2 ht1
        have hmem1 : (i.val + t.val) / 3 ∈ Ico (0 : ℝ) 1 := by
          have hi := i.isLt
          refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) t.2.1) (by norm_num), ?_⟩
          have : (i.val : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hi
          linarith
        have hmem2 : (j.val : ℝ) / 3 ∈ Ico (0 : ℝ) 1 := by
          have hj' := j.isLt
          refine ⟨div_nonneg (Nat.cast_nonneg _) (by norm_num), ?_⟩
          have : (j.val : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hj'
          linarith
        have heq := fourierChar_injOn_Ico hmem1 hmem2 hfc
        have hcast : (i.val : ℝ) + t.val = (j.val : ℝ) := by linarith
        have hge0 : (0 : ℝ) ≤ t.val := t.2.1
        have hij : (i.val : ℤ) ≤ j.val := by
          have : (i.val : ℝ) ≤ j.val := by linarith
          exact_mod_cast this
        have hji : (j.val : ℤ) < (i.val : ℤ) + 1 := by
          have : (j.val : ℝ) < (i.val : ℝ) + 1 := by linarith
          exact_mod_cast this
        have heq_int : (i.val : ℤ) = (j.val : ℤ) := by omega
        have heq_real : (i.val : ℝ) = (j.val : ℝ) := by exact_mod_cast heq_int
        linarith
    · rintro (ht0 | ht1)
      · refine ⟨i, ?_⟩
        rw [ht0, add_zero]
      · fin_cases i
        · refine ⟨1, ?_⟩; rw [ht1]; norm_num
        · refine ⟨2, ?_⟩; rw [ht1]; norm_num
        · refine ⟨0, ?_⟩
          apply Subtype.ext
          change ((((2 : ℕ) + t.val) / 3 : ℝ).fourierChar : ℂ) = (((0 : ℕ) / 3 : ℝ).fourierChar : ℂ)
          rw [ht1]
          apply congrArg (fun u : Circle => (u : ℂ))
          rw [fourierChar_eq_iff]
          exact ⟨1, by norm_num⟩
  let tag : Fin m × D → Fin 3 := fun p =>
    if isVert p.2 then 0 else if p.1 ∈ A then 1 else 2
  have htag_rel : ∀ u v, TriR u v → tag u = tag v := by
    rintro u v ⟨c, i, t, rfl, rfl⟩
    let t' : Icc (0 : ℝ) 1 := ⟨1 - t.val, ⟨by linarith [t.2.2], by linarith [t.2.1]⟩⟩
    have hv_eq : zArc (((glue (c, i)).2.val + 1 - t.val) / 3) =
        zArc (((glue (c, i)).2.val + t'.val) / 3) := by
      congr 1; dsimp [t']; ring
    have hvu : isVert (zArc ((i.val + t.val) / 3)) ↔
        isVert (zArc (((glue (c, i)).2.val + 1 - t.val) / 3)) := by
      rw [hv_eq, hvert_arc i t, hvert_arc (glue (c, i)).2 t']
      dsimp [t']
      constructor <;> rintro (h | h) <;> [exact Or.inr (by linarith); exact Or.inl (by linarith);
        exact Or.inr (by linarith); exact Or.inl (by linarith)]
    dsimp [tag]
    by_cases hv : isVert (zArc ((i.val + t.val) / 3))
    · rw [if_pos hv, if_pos (hvu.mp hv)]
    · rw [if_neg hv, if_neg (mt hvu.mpr hv)]
      by_cases hc : c ∈ A
      · rw [if_pos hc, if_pos ((hA_iff c i).mp hc)]
      · rw [if_neg hc, if_neg (mt (hA_iff c i).mpr hc)]
  let qtag : Quot TriR → Fin 3 := Quot.lift tag htag_rel
  let Vset : Set (Quot TriR) := Quot.mk TriR '' {p : Fin m × D | isVert p.2}
  have hVfin : Vset.Finite := by
    have hsub : {p : Fin m × D | isVert p.2} =
        Set.range (fun q : Fin m × Fin 3 => (q.1, zArc ((q.2.val : ℝ) / 3))) := by
      ext ⟨c, w⟩
      simp only [mem_setOf_eq, mem_range, Prod.exists, isVert]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨c, i, rfl⟩
      · rintro ⟨c', i, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨i, rfl⟩
    dsimp [Vset]
    rw [hsub]
    exact (Set.finite_range _).image _
  let XA : Set (Quot TriR) := Quot.mk TriR '' (A ×ˢ (univ : Set D))
  let XB : Set (Quot TriR) := Quot.mk TriR '' (Aᶜ ×ˢ (univ : Set D))
  have hXA_cl : IsClosed XA := by
    have : T2Space (Quot TriR) := e.t2Space
    have hcomp : IsCompact (A ×ˢ (univ : Set D)) :=
      (Set.toFinite A).isCompact.prod isCompact_univ
    exact (hcomp.image continuous_quot_mk).isClosed
  have hXB_cl : IsClosed XB := by
    have : T2Space (Quot TriR) := e.t2Space
    have hcomp : IsCompact (Aᶜ ×ˢ (univ : Set D)) :=
      (Set.toFinite Aᶜ).isCompact.prod isCompact_univ
    exact (hcomp.image continuous_quot_mk).isClosed
  have hPfin : (e.symm '' Vset).Finite := hVfin.image _
  have hPconn : IsPreconnected (e.symm '' Vset)ᶜ :=
    isPreconnected_compl_finite_of_manifold hPfin
  let U : Set S := (e.symm '' XB)ᶜ
  let V : Set S := (e.symm '' XA)ᶜ
  have hUo : IsOpen U := (e.symm.isClosed_image.mpr hXB_cl).isOpen_compl
  have hVo : IsOpen V := (e.symm.isClosed_image.mpr hXA_cl).isOpen_compl
  have hqtag_not_vert : ∀ q : Quot TriR, q ∉ Vset →
      (q ∈ XA → qtag q = 1) ∧ (q ∈ XB → qtag q = 2) := by
    intro q hqV
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨c, w⟩, ⟨hcA, _⟩, rfl⟩
      have hnv : ¬ isVert w := fun hv => hqV ⟨(c, w), hv, rfl⟩
      change tag (c, w) = 1
      dsimp [tag]
      rw [if_neg hnv, if_pos hcA]
    · rintro ⟨⟨c, w⟩, ⟨hcB, _⟩, rfl⟩
      have hnv : ¬ isVert w := fun hv => hqV ⟨(c, w), hv, rfl⟩
      change tag (c, w) = 2
      dsimp [tag]
      rw [if_neg hnv, if_neg hcB]
  have hcov : (e.symm '' Vset)ᶜ ⊆ U ∪ V := by
    intro s hs
    have heV : e s ∉ Vset := fun h => hs ⟨e s, h, e.symm_apply_apply s⟩
    by_cases hB : e s ∈ XB
    · right
      intro hA
      rcases hA with ⟨q, hqA, hqs⟩
      have hqeq : q = e s := by rw [← hqs, e.apply_symm_apply]
      rw [hqeq] at hqA
      have h1 := (hqtag_not_vert (e s) heV).1 hqA
      have h2 := (hqtag_not_vert (e s) heV).2 hB
      rw [h1] at h2
      exact absurd h2 (by decide)
    · left
      intro hB'
      rcases hB' with ⟨q, hqB, hqs⟩
      have hqeq : q = e s := by rw [← hqs, e.apply_symm_apply]
      exact hB (hqeq ▸ hqB)
  have h0_not_vert : ¬ isVert ⟨0, by simp⟩ := by
    rintro ⟨i, hi⟩
    have h0 : (0 : ℂ) = ((i.val : ℝ) / 3).fourierChar := congrArg Subtype.val hi
    have hnorm := mem_sphere_zero_iff_norm.mp ((i.val : ℝ) / 3).fourierChar.2
    rw [← h0, norm_zero] at hnorm
    norm_num at hnorm
  have haA : a ∈ A := Relation.ReflTransGen.refl
  have hbA : b ∉ A := hnot
  have hneU : ((e.symm '' Vset)ᶜ ∩ U).Nonempty := by
    let q0 : Quot TriR := Quot.mk TriR (a, ⟨0, by simp⟩)
    refine ⟨e.symm q0, ?_, ?_⟩
    · rintro ⟨q, hqV, hqeq⟩
      have hqq : q = q0 := e.symm.injective hqeq
      rw [hqq] at hqV
      rcases hqV with ⟨p, hpv, hpq⟩
      have h1 : qtag q0 = 0 := by
        have hpv' : isVert p.2 := hpv
        rw [← hpq]; change tag p = 0; dsimp [tag]; rw [if_pos hpv']
      have h2 : qtag q0 = 1 := by
        change tag (a, ⟨0, by simp⟩) = 1; dsimp [tag]; rw [if_neg h0_not_vert, if_pos haA]
      rw [h1] at h2; exact absurd h2 (by decide)
    · rintro ⟨q, hqB, hqeq⟩
      have hqq : q = q0 := e.symm.injective hqeq
      rw [hqq] at hqB
      have hq0_notV : q0 ∉ Vset := by
        rintro ⟨p, hpv, hpq⟩
        have hpv' : isVert p.2 := hpv
        have h1 : qtag q0 = 0 := by rw [← hpq]; change tag p = 0; dsimp [tag]; rw [if_pos hpv']
        have h2 : qtag q0 = 1 := by
          change tag (a, ⟨0, by simp⟩) = 1; dsimp [tag]; rw [if_neg h0_not_vert, if_pos haA]
        rw [h1] at h2; exact absurd h2 (by decide)
      have h1 : qtag q0 = 1 := by
        change tag (a, ⟨0, by simp⟩) = 1; dsimp [tag]; rw [if_neg h0_not_vert, if_pos haA]
      have h2 := (hqtag_not_vert q0 hq0_notV).2 hqB
      rw [h1] at h2; exact absurd h2 (by decide)
  have hneV : ((e.symm '' Vset)ᶜ ∩ V).Nonempty := by
    let q1 : Quot TriR := Quot.mk TriR (b, ⟨0, by simp⟩)
    refine ⟨e.symm q1, ?_, ?_⟩
    · rintro ⟨q, hqV, hqeq⟩
      have hqq : q = q1 := e.symm.injective hqeq
      rw [hqq] at hqV
      rcases hqV with ⟨p, hpv, hpq⟩
      have hpv' : isVert p.2 := hpv
      have h1 : qtag q1 = 0 := by rw [← hpq]; change tag p = 0; dsimp [tag]; rw [if_pos hpv']
      have h2 : qtag q1 = 2 := by
        change tag (b, ⟨0, by simp⟩) = 2; dsimp [tag]; rw [if_neg h0_not_vert, if_neg hbA]
      rw [h1] at h2; exact absurd h2 (by decide)
    · rintro ⟨q, hqA, hqeq⟩
      have hqq : q = q1 := e.symm.injective hqeq
      rw [hqq] at hqA
      have hq1_notV : q1 ∉ Vset := by
        rintro ⟨p, hpv, hpq⟩
        have hpv' : isVert p.2 := hpv
        have h1 : qtag q1 = 0 := by rw [← hpq]; change tag p = 0; dsimp [tag]; rw [if_pos hpv']
        have h2 : qtag q1 = 2 := by
          change tag (b, ⟨0, by simp⟩) = 2; dsimp [tag]; rw [if_neg h0_not_vert, if_neg hbA]
        rw [h1] at h2; exact absurd h2 (by decide)
      have h1 : qtag q1 = 2 := by
        change tag (b, ⟨0, by simp⟩) = 2; dsimp [tag]; rw [if_neg h0_not_vert, if_neg hbA]
      have h2 := (hqtag_not_vert q1 hq1_notV).1 hqA
      rw [h1] at h2; exact absurd h2 (by decide)
  obtain ⟨s, _, hsU, hsV⟩ := hPconn U V hUo hVo hcov hneU hneV
  obtain ⟨⟨c, w⟩, hcw⟩ := Quot.exists_rep (e s)
  by_cases hcA : c ∈ A
  · exact hsV ⟨e s, ⟨(c, w), ⟨hcA, trivial⟩, hcw⟩, e.symm_apply_apply s⟩
  · exact hsU ⟨e s, ⟨(c, w), ⟨hcA, trivial⟩, hcw⟩, e.symm_apply_apply s⟩

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 S _ _ _ _ _ _ hOrient
  obtain ⟨N, e, P, J, K, r₀, hReach⟩ := h1 S hOrient
  have hNets := h2 S N e P J K r₀ hReach
  obtain ⟨m, hm, glue, hinv, hfix, ⟨hHomeo⟩⟩ := h3 S N e P J K r₀ hReach hNets
  let eTri := hHomeo.trans (quotSimplexToTri glue)
  refine ⟨m, hm, glue, hinv, hfix, ?_, ⟨eTri⟩⟩
  exact dual_connected_of_manifold_triangulation glue hinv eTri

end

end OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
