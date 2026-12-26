import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib
-- Problem: Erdős Problem 99 (Step R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1)
-- Credit: @Stratkoss
/-!
# The truss bound behind this step, from four planar lemmas

The file carries the common framework (contact map of a 1-separated set, strips, faces, the weight count),
proves inside it the roundness of the rim and the alternative `one large star or only small stars`,
and leaves four hypotheses. In all of them `Sit A V I C` is the stressed configuration, `O` its outer face,
`exc` the face excess and `D` the diameter.
- `H1`: lower bound `|V| + (c - errors) * D ≤ exc` when few sides meet the inner disc, the stars there are small
  and the strips are oriented.
- `H2`: the strips reaching the inner disc are oriented when few sides meet it and the stars there are small.
- `H3`: `|V| - exc ≤ (480 ε + z) * D - sides / 5` at a suitable scale `β`.
- `H4`: `|V| - exc ≤ 4` when one star contains the disc of radius `(1/2 - 1/200) * D`.
-/
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
namespace Prihrada
private def DeepOpen : Prop :=
∀ᶠ n : ℕ in atTop,
let s3 := √3; let D0 := √(2*s3/π*n)
let K := (π/s3*D0+π/3)/(π/18-s3/12)
∀ A : Finset ℝ², A.card=n→let D := diam (A : Set ℝ²)
let V := A.filter (∃ q ∈ A, dist · q=D)
let I := A.filter (fun p => p ∉ V ∧ ∃ q ∈ A, dist p q=1)
(∀ p ∈ A, ∀ q ∈ A, p ≠ q→1 ≤ dist p q)→D0-2/s3 ≤ D→D < D0-43/1250→
(n-K ≤ ((A.filter fun p => 6 ≤ ((A.erase p).filter (dist p · < 2/s3)).card).card : ℝ))→
π*D-1 < V.card→(V.card : ℝ) < π*D→
1/(2*sin (π/(2*V.card))) ≤ D→D ≤ 1/sin (π/V.card)→
(∀ v ∈ V, 2 ≤ (V.filter (dist v ·=1)).card)→
(∀ v ∈ V, ∀ x ∈ V, ∀ y ∈ V, x ≠ y→dist v x=1→dist v y=1→1-⟪v-x, y-v⟫_ℝ ≤ 1/20000)→
(∀ p ∈ I, (V.filter (dist p ·=1)).card ≤ 1)→
(∀ v ∈ V, (I.filter (dist v ·=1)).card ≤ 1)→
(∀ w : ℝ²→ℝ², (∀ p ∈ V, w p=0)→
 (∀ p ∈ A, ∀ q ∈ A, dist p q=1→⟪p-q, w p-w q⟫_ℝ=0)→
 ∀ p ∈ A, ∀ q ∈ A, dist p q=1→w p=w q)→
(∀ v a : ℝ²→ℝ², (∀ p ∈ A, ∀ q ∈ A, dist p q=1→0 < ⟪p-q, v p-v q⟫_ℝ ∨
 (⟪p-q, v p-v q⟫_ℝ=0 ∧ 0 < ‖v p-v q‖^2+⟪p-q, a p-a q⟫_ℝ))→
 ∃ p ∈ A, ∃ q ∈ A, (∃ u ∈ A, dist p u=1) ∧ (∃ u ∈ A, dist q u=1) ∧ dist p q=D ∧
 (0 < ⟪p-q, v p-v q⟫_ℝ ∨ (⟪p-q, v p-v q⟫_ℝ=0 ∧ 0 ≤ ‖v p-v q‖^2+⟪p-q, a p-a q⟫_ℝ)))→
4*I.card+2 ≤ ((A ×ˢ A).filter fun z => dist z.1 z.2=1 ∧ (z.1 ∉ V ∨ z.2 ∉ V)).card→
(∃ s : ℝ²→ℝ²→ℝ, (∀ p q, 0 ≤ s p q ∧ s p q=s q p) ∧
 (∀ p ∈ A, ∀ q ∈ A, s p q ≠ 0→dist p q=1 ∧ (p ∉ V ∨ q ∉ V)) ∧
 (∀ p ∈ A, ∀ q ∈ A, dist p q=1→p ∉ V ∨ q ∉ V→0 < s p q) ∧
 ∀ p ∈ A, p ∉ V→∑ q ∈ A, s p q • (p-q)=0)→
¬(∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q=1 ∧ dist q r=1 ∧ dist p r=1)→
¬(∃ S ⊂ V, ∃ T : Finset ℝ², T.card=(A \ V).card+S.card ∧
 (∀ s ∈ T, ∀ t ∈ T, s ≠ t→1 ≤ dist s t) ∧
 (∀ t ∈ T, ∀ v ∈ V \ S, 1 < dist t v) ∧
 ∀ t ∈ T, ∀ y ∈ (V \ S) ∪ T, dist t y < D)→
(∃ p ∈ I, ∀ v ∈ V, ∀ u ∈ V, dist v u=1→2 < |(u-v) 0*(p-v) 1-(u-v) 1*(p-v) 0|)→
(∃ w : ℝ²→ℝ², (∀ p ∈ V, ∀ q ∈ V, dist p q=1→0 < ⟪p-q, w p-w q⟫_ℝ) ∧
 ∀ p ∈ V, ∀ q ∈ V, dist p q=D→⟪p-q, w p-w q⟫_ℝ < 0)→False
end Prihrada
end
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
namespace Krivost
private theorem bend_core (v a b q : ℝ²) (D : ℝ) (hD : 0 < D) (ha : dist v a = 1) (hb : dist v b = 1)
    (hq : dist v q = D) (haq : dist a q ≤ D) (hbq : dist b q ≤ D) :
    1 / (2 * D ^ 2) ≤ 1 - ⟪v - a, b - v⟫_ℝ := by
  have key : ∀ x : ℝ², dist v x = 1 → dist x q ≤ D → 1 ≤ 2 * ⟪q - v, x - v⟫_ℝ := by
    intro x hx hxq
    have h1 : ‖(q - v) - (x - v)‖ ≤ D := by
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm, dist_comm]; exact hxq
    have h2 := norm_sub_sq_real (q - v) (x - v)
    have h3 : ‖q - v‖ = D := by rw [← dist_eq_norm, dist_comm]; exact hq
    have h4 : ‖x - v‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hx
    rw [h3, h4] at h2
    nlinarith [norm_nonneg ((q - v) - (x - v))]
  have h1 := key a ha haq
  have h2 := key b hb hbq
  have h3 : ‖q - v‖ = D := by rw [← dist_eq_norm, dist_comm]; exact hq
  have ha' : ‖a - v‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact ha
  have hb' : ‖b - v‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hb
  have h4 := real_inner_le_norm (q - v) ((a - v) + (b - v))
  rw [inner_add_right, h3] at h4
  have h5 := norm_add_sq_real (a - v) (b - v)
  rw [ha', hb'] at h5
  have h6 : ⟪v - a, b - v⟫_ℝ = -⟪a - v, b - v⟫_ℝ := by rw [← inner_neg_left, neg_sub]
  have h7 : 1 ≤ D * ‖(a - v) + (b - v)‖ := by linarith
  have h8 : 1 ≤ D ^ 2 * (2 + 2 * ⟪a - v, b - v⟫_ℝ) := by nlinarith
  rw [h6, div_le_iff₀ (by positivity)]
  nlinarith
private theorem bend_leaf (A : Finset ℝ²) :
    let D := diam (A : Set ℝ²)
    let V := A.filter (∃ q ∈ A, dist · q=D)
    ∀ v ∈ V, ∀ a ∈ A, ∀ b ∈ A, dist v a = 1 → dist v b = 1 →
      1 / (2 * D ^ 2) ≤ 1 - ⟪v - a, b - v⟫_ℝ ∧
      2 * arcsin (1 / (2 * D)) ≤ InnerProductGeometry.angle (v - a) (b - v) ∧
      1 / D ≤ InnerProductGeometry.angle (v - a) (b - v) := by
  intro D V v hv a ha b hb hva hvb
  obtain ⟨hvA, q, hqA, hq⟩ := Finset.mem_filter.mp hv
  have hle : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D := fun x hx y hy =>
    dist_le_diam_of_mem A.finite_toSet.isBounded hx hy
  have hD1 : 1 ≤ D := hva ▸ hle v hvA a ha
  have hD : 0 < D := by linarith
  have h := bend_core v a b q D hD hva hvb hq (hle a ha q hqA) (hle b hb q hqA)
  have hx0 : 0 ≤ 1 / (2 * D) := by positivity
  have hx1 : 1 / (2 * D) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hang : 2 * arcsin (1 / (2 * D)) ≤ InnerProductGeometry.angle (v - a) (b - v) := by
    have n1 : ‖v - a‖ = 1 := by rw [← dist_eq_norm]; exact hva
    have n2 : ‖b - v‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hvb
    have hc : cos (2 * arcsin (1 / (2 * D))) = 1 - 1 / (2 * D ^ 2) := by
      rw [cos_two_mul, cos_sq', sin_arcsin (by linarith) hx1]; field_simp; ring
    unfold InnerProductGeometry.angle
    rw [n1, n2, mul_one, div_one, ← arccos_cos (x := 2 * arcsin (1 / (2 * D)))
      (by linarith [arcsin_nonneg.mpr hx0]) (by linarith [arcsin_le_pi_div_two (1 / (2 * D))]), hc]
    exact arccos_le_arccos (by linarith)
  refine ⟨h, hang, le_trans ?_ hang⟩
  have hs : 1 / (2 * D) ≤ arcsin (1 / (2 * D)) := by
    have := sin_le (arcsin_nonneg.mpr hx0)
    rwa [sin_arcsin (by linarith) hx1] at this
  calc 1 / D = 2 * (1 / (2 * D)) := by field_simp
    _ ≤ _ := by linarith
end Krivost
end
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
namespace Prihrada
private def TrussBoundPlus : Prop :=
∀ᶠ n : ℕ in atTop,
∀ A : Finset ℝ², A.card=n→let D := diam (A : Set ℝ²)
let V := A.filter (∃ q ∈ A, dist · q=D)
let I := A.filter (fun p => p ∉ V ∧ ∃ q ∈ A, dist p q=1)
(∀ p∈A, ∀ q∈A, p≠q→1 ≤ dist p q)→√(2*√3/π*n)-2/√3≤D→D < √(2*√3/π*n)-43/1250→
π*D-1 < V.card→
(∀ p∈I, (V.filter (dist p ·=1)).card≤1)→
(∀ v∈V, 2 ≤ (V.filter (dist v ·=1)).card)→
(∀ v∈V, ∀ a∈V, ∀ b∈V, a≠b→dist v a=1→dist v b=1→
 1/(2*D^2) ≤ 1-⟪v-a,b-v⟫_ℝ∧1-⟪v-a,b-v⟫_ℝ≤1/20000)→
(∀ w : ℝ²→ℝ², (∀ p∈V, w p=0)→
 (∀ p∈A, ∀ q∈A, dist p q=1→⟪p-q,w p-w q⟫_ℝ=0)→
 ∀ p∈A, ∀ q∈A, dist p q=1→w p=w q)→
(∃ s : ℝ²→ℝ²→ℝ, (∀ p q, 0 ≤ s p q∧s p q=s q p)∧
 (∀ p∈A, ∀ q∈A, s p q≠0 ↔ dist p q=1∧(p∉V∨q∉V))∧
 ∀ p∈I, ∑ q∈A, s p q • (p-q)=0)→
¬(∃ p∈A, ∃ q∈A, ∃ r∈A, dist p q=1∧dist q r=1∧dist p r=1)→
((A×ˢ A).filter fun z => dist z.1 z.2=1∧(z.1∉V∨z.2∉V)).card ≤ 4*I.card
private theorem deepOpen_of_plus (h : TrussBoundPlus) : DeepOpen := by
  filter_upwards [h] with n hn
  dsimp only at hn ⊢
  intro A hc sep lo hi _ card _ _ _ deg sm spin _ rig _ bars st tri _ _ _
  obtain ⟨s, h1, h2, h3, h4⟩ := st
  have := hn A hc sep lo hi card spin deg
    (fun v hv a ha b hb hab h1 h2 =>
      ⟨(Krivost.bend_leaf A v hv a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 h1 h2).1,
        sm v hv a ha b hb hab h1 h2⟩) rig ⟨s, h1,
    fun p hp q hq => ⟨h2 p hp q hq, fun h => (h3 p hp q hq h.1 h.2).ne'⟩,
    fun p hp => h4 p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2.1⟩ tri
  omega
end Prihrada
end
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
namespace OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
private lemma dist_sq (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
private lemma inner_coord (x y : ℝ²) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]
  ring
private lemma coreE_aux (D P1 P2 Q1 Q2 x y : ℝ) (hD : 2 ≤ D)
    (h1 : P1 ^ 2 + P2 ^ 2 = D ^ 2) (h2 : (Q1 - 1) ^ 2 + Q2 ^ 2 = D ^ 2)
    (hP1 : 1 / 2 ≤ P1) (hP1D : P1 ≤ D) (hQ1 : Q1 ≤ 1 / 2) (hQ1D : 1 - Q1 ≤ D)
    (hprod : D ^ 2 - 1 + 2 * Q1 - 2 * P1 * Q1 ≤ 2 * (P2 * Q2))
    (hP2 : P2 < 0) (hQ2 : Q2 < 0) (hy : 0 ≤ y)
    (r1 : 1 ≤ x ^ 2 + y ^ 2) (r2 : 1 ≤ (x - 1) ^ 2 + y ^ 2)
    (r3 : (x - P1) ^ 2 + (y - P2) ^ 2 ≤ D ^ 2) (r4 : (x - Q1) ^ 2 + (y - Q2) ^ 2 ≤ D ^ 2) :
    False := by
  have e1 : 2 * (y * (-P2)) + 1 ≤ 2 * (x * P1) := by nlinarith
  have e2 : 2 * (y * (-Q2)) + 1 ≤ 2 * ((1 - x) * (1 - Q1)) := by nlinarith
  have a0 : 0 ≤ y * (-P2) := mul_nonneg hy (by linarith)
  have g0 : 0 ≤ y * (-Q2) := mul_nonneg hy (by linarith)
  have hx0 : 0 < x := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (neg_nonneg.mpr h) (by linarith : (0 : ℝ) ≤ P1)]
  have hx1 : x < 1 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x - 1) (by linarith : (0 : ℝ) ≤ 1 - Q1)]
  have hy2 : 3 / 4 ≤ y ^ 2 := by
    rcases le_total x (1 / 2) with h | h
    · nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr h)]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - x) (sub_nonneg.mpr h)]
  have hxx : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have hpq : 0 < P2 * Q2 := mul_pos_of_neg_of_neg hP2 hQ2
  have hprod2 : (y * (-P2)) * (y * (-Q2)) ≤ (x * P1) * ((1 - x) * (1 - Q1)) :=
    mul_le_mul (by linarith) (by linarith) g0 (by linarith)
  have hu : 0 < P1 * (1 - Q1) := mul_pos (by linarith) (by linarith)
  have k1 : 3 / 4 * (P2 * Q2) ≤ y ^ 2 * (P2 * Q2) := mul_le_mul_of_nonneg_right hy2 hpq.le
  have k2 : x * (1 - x) * (P1 * (1 - Q1)) ≤ 1 / 4 * (P1 * (1 - Q1)) :=
    mul_le_mul_of_nonneg_right hxx hu.le
  have k3 : 3 * (P2 * Q2) ≤ P1 * (1 - Q1) := by nlinarith
  have hDD : 0 ≤ (D - 2) * D := mul_nonneg (by linarith) (by linarith)
  rcases le_total 6 (4 * P1) with h | h
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - Q1 - 1 / 2)
      (by linarith : (0 : ℝ) ≤ 4 * P1 - 6)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ D - (1 - Q1))
      (by linarith : (0 : ℝ) ≤ 6 - 4 * P1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ P1 - 1 / 2) (by linarith : (0 : ℝ) ≤ 4 * D - 6)]
private lemma coreE (D P1 P2 Q1 Q2 x y : ℝ) (hD : 2 ≤ D)
    (h1 : P1 ^ 2 + P2 ^ 2 = D ^ 2) (h2 : (Q1 - 1) ^ 2 + Q2 ^ 2 = D ^ 2)
    (h3 : (P1 - 1) ^ 2 + P2 ^ 2 ≤ D ^ 2) (h4 : Q1 ^ 2 + Q2 ^ 2 ≤ D ^ 2)
    (h5 : (P1 - Q1) ^ 2 + (P2 - Q2) ^ 2 ≤ D ^ 2)
    (r1 : 1 ≤ x ^ 2 + y ^ 2) (r2 : 1 ≤ (x - 1) ^ 2 + y ^ 2)
    (r3 : (x - P1) ^ 2 + (y - P2) ^ 2 ≤ D ^ 2) (r4 : (x - Q1) ^ 2 + (y - Q2) ^ 2 ≤ D ^ 2) :
    0 < y * P2 := by
  have hP1 : 1 / 2 ≤ P1 := by nlinarith
  have hQ1 : Q1 ≤ 1 / 2 := by nlinarith
  have hP1D : P1 ≤ D := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg P2, mul_pos (by linarith : (0 : ℝ) < P1 - D)
      (by linarith : (0 : ℝ) < P1 + D)]
  have hQ1D : 1 - Q1 ≤ D := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg Q2, mul_pos (by linarith : (0 : ℝ) < 1 - Q1 - D)
      (by linarith : (0 : ℝ) < 1 - Q1 + D)]
  have hprod : D ^ 2 - 1 + 2 * Q1 - 2 * P1 * Q1 ≤ 2 * (P2 * Q2) := by nlinarith
  have hpq : 0 < P2 * Q2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - Q1) (by linarith : (0 : ℝ) ≤ P1 - 1 / 2),
      mul_nonneg (by linarith : (0 : ℝ) ≤ D - 2) (by linarith : (0 : ℝ) ≤ D)]
  by_contra hn
  push Not at hn
  rcases lt_trichotomy P2 0 with hP2 | hP2 | hP2
  · have hQ2 : Q2 < 0 := by
      by_contra h
      push Not at h
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -P2) h]
    have hy : 0 ≤ y := by
      by_contra h
      push Not at h
      nlinarith [mul_pos_of_neg_of_neg h hP2]
    exact coreE_aux D P1 P2 Q1 Q2 x y hD h1 h2 hP1 hP1D hQ1 hQ1D hprod hP2 hQ2 hy r1 r2 r3 r4
  · rw [hP2] at hpq
    simp at hpq
  · have hQ2 : 0 < Q2 := by
      by_contra h
      push Not at h
      nlinarith [mul_nonneg hP2.le (by linarith : (0 : ℝ) ≤ -Q2)]
    have hy : y ≤ 0 := by
      by_contra h
      push Not at h
      nlinarith [mul_pos h hP2]
    exact coreE_aux D P1 (-P2) Q1 (-Q2) x (-y) hD (by linarith) (by linarith) hP1 hP1D hQ1 hQ1D
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
private lemma side (A : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hD : 2 ≤ diam (A : Set ℝ²))
    (p q : ℝ²) (hp : p ∈ A) (hq : q ∈ A) (hpq : dist p q = 1)
    (hp' : ∃ p' ∈ A, dist p p' = diam (A : Set ℝ²))
    (hq' : ∃ q' ∈ A, dist q q' = diam (A : Set ℝ²))
    (r r' : ℝ²) (hr : r ∈ A) (hr' : r' ∈ A)
    (hrp : r ≠ p) (hrq : r ≠ q) (hr'p : r' ≠ p) (hr'q : r' ≠ q) :
    0 < ((q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)) *
        ((q 0 - p 0) * (r' 1 - p 1) - (q 1 - p 1) * (r' 0 - p 0)) := by
  obtain ⟨p', hp'A, hpp'⟩ := hp'
  obtain ⟨q', hq'A, hqq'⟩ := hq'
  have hle : ∀ x ∈ A, ∀ y ∈ A, dist x y ^ 2 ≤ diam (A : Set ℝ²) ^ 2 := fun x hx y hy =>
    pow_le_pow_left₀ dist_nonneg (dist_le_diam_of_mem A.finite_toSet.isBounded hx hy) 2
  have hge : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y ^ 2 := fun x hx y hy hne =>
    one_le_pow₀ (hsep x hx y hy hne)
  have he : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 = 1 := by
    have h := dist_sq q p
    rw [dist_comm, hpq] at h
    linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ² → ℝ, ∀ z, X z =
      (z 0 - p 0) * (q 0 - p 0) + (z 1 - p 1) * (q 1 - p 1) := ⟨_, fun _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ² → ℝ, ∀ z, Y z =
      (q 0 - p 0) * (z 1 - p 1) - (q 1 - p 1) * (z 0 - p 0) := ⟨_, fun _ => rfl⟩
  have hXY : ∀ z w : ℝ², (X z - X w) ^ 2 + (Y z - Y w) ^ 2 = dist z w ^ 2 := by
    intro z w
    rw [dist_sq, hX, hX, hY, hY]
    linear_combination ((z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2) * he
  have hXp : X p = 0 := by
    rw [hX]
    ring
  have hYp : Y p = 0 := by
    rw [hY]
    ring
  have hXq : X q = 1 := by
    rw [hX]
    linear_combination he
  have hYq : Y q = 0 := by
    rw [hY]
    ring
  have h1 : X p' ^ 2 + Y p' ^ 2 = diam (A : Set ℝ²) ^ 2 := by
    have h := hXY p' p
    rw [hXp, hYp, sub_zero, sub_zero, dist_comm, hpp'] at h
    exact h
  have h2 : (X q' - 1) ^ 2 + Y q' ^ 2 = diam (A : Set ℝ²) ^ 2 := by
    have h := hXY q' q
    rw [hXq, hYq, sub_zero, dist_comm, hqq'] at h
    exact h
  have h3 : (X p' - 1) ^ 2 + Y p' ^ 2 ≤ diam (A : Set ℝ²) ^ 2 := by
    have h := hXY p' q
    rw [hXq, hYq, sub_zero] at h
    rw [h]
    exact hle p' hp'A q hq
  have h4 : X q' ^ 2 + Y q' ^ 2 ≤ diam (A : Set ℝ²) ^ 2 := by
    have h := hXY q' p
    rw [hXp, hYp, sub_zero, sub_zero] at h
    rw [h]
    exact hle q' hq'A p hp
  have h5 : (X p' - X q') ^ 2 + (Y p' - Y q') ^ 2 ≤ diam (A : Set ℝ²) ^ 2 := by
    rw [hXY]
    exact hle p' hp'A q' hq'A
  have key : ∀ z ∈ A, z ≠ p → z ≠ q → 0 < Y z * Y p' := by
    intro z hz hzp hzq
    have r1 : 1 ≤ X z ^ 2 + Y z ^ 2 := by
      have h := hXY z p
      rw [hXp, hYp, sub_zero, sub_zero] at h
      rw [h]
      exact hge z hz p hp hzp
    have r2 : 1 ≤ (X z - 1) ^ 2 + Y z ^ 2 := by
      have h := hXY z q
      rw [hXq, hYq, sub_zero] at h
      rw [h]
      exact hge z hz q hq hzq
    have r3 : (X z - X p') ^ 2 + (Y z - Y p') ^ 2 ≤ diam (A : Set ℝ²) ^ 2 := by
      rw [hXY]
      exact hle z hz p' hp'A
    have r4 : (X z - X q') ^ 2 + (Y z - Y q') ^ 2 ≤ diam (A : Set ℝ²) ^ 2 := by
      rw [hXY]
      exact hle z hz q' hq'A
    exact coreE _ _ _ _ _ _ _ hD h1 h2 h3 h4 h5 r1 r2 r3 r4
  have k1 := key r hr hrp hrq
  have k2 := key r' hr' hr'p hr'q
  rw [← hY r, ← hY r']
  by_contra hn
  push Not at hn
  nlinarith [mul_pos k1 k2, mul_nonneg (neg_nonneg.mpr hn) (sq_nonneg (Y p'))]
private lemma diam_ge_two (A : Finset ℝ²) (hcard : 65 ≤ A.card)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) : 2 ≤ diam (A : Set ℝ²) := by
  classical
  by_contra hlt
  push Not at hlt
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hne
  let g : ℝ² → ℤ × ℤ := fun p => (⌊2 * (p 0 - a 0)⌋, ⌊2 * (p 1 - a 1)⌋)
  have hcoord : ∀ p ∈ A, (p 0 - a 0) ^ 2 < 4 ∧ (p 1 - a 1) ^ 2 < 4 := by
    intro p hp
    have hd : dist p a < 2 :=
      (dist_le_diam_of_mem A.finite_toSet.isBounded hp ha).trans_lt hlt
    have h := dist_sq p a
    have h4 : dist p a ^ 2 < 4 := by nlinarith [dist_nonneg (x := p) (y := a)]
    constructor <;> nlinarith [sq_nonneg (p 0 - a 0), sq_nonneg (p 1 - a 1)]
  have hrange : ∀ x : ℝ, x ^ 2 < 4 → (-4 : ℤ) ≤ ⌊2 * x⌋ ∧ ⌊2 * x⌋ ≤ 3 := by
    intro x hx
    have h1 : -2 < x := by nlinarith
    have h2 : x < 2 := by nlinarith
    constructor
    · exact Int.le_floor.mpr (by push_cast; linarith)
    · exact Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by push_cast; linarith))
  have hmaps : ∀ p ∈ A, g p ∈ Finset.Icc (-4 : ℤ) 3 ×ˢ Finset.Icc (-4 : ℤ) 3 := by
    intro p hp
    obtain ⟨c0, c1⟩ := hcoord p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (hrange _ c0), Finset.mem_Icc.mpr (hrange _ c1)⟩
  have hinj : Set.InjOn g (A : Set ℝ²) := by
    intro p hp q hq hg
    by_contra hpq
    have hd := hsep p hp q hq hpq
    have e0 : ⌊2 * (p 0 - a 0)⌋ = ⌊2 * (q 0 - a 0)⌋ := congrArg Prod.fst hg
    have e1 : ⌊2 * (p 1 - a 1)⌋ = ⌊2 * (q 1 - a 1)⌋ := congrArg Prod.snd hg
    have a0 := abs_lt.mp (Int.abs_sub_lt_one_of_floor_eq_floor e0)
    have a1 := abs_lt.mp (Int.abs_sub_lt_one_of_floor_eq_floor e1)
    have h := dist_sq p q
    have hd2 : 1 ≤ dist p q ^ 2 := one_le_pow₀ hd
    nlinarith [a0.1, a0.2, a1.1, a1.2]
  have hc := Finset.card_le_card_of_injOn g hmaps hinj
  simp at hc
  omega
private lemma expose (s s' x : ℝ²) (D : ℝ) (h1 : dist s s' = D) (h2 : dist x s' ≤ D) (hx : x ≠ s) :
    (s 0 - s' 0) * (x 0 - s 0) + (s 1 - s' 1) * (x 1 - s 1) < 0 := by
  have a := dist_sq s s'
  have b := dist_sq x s'
  have c := dist_sq x s
  have hpos : 0 < dist x s := dist_pos.mpr hx
  have h3 : dist x s' ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ dist_nonneg h2 2
  rw [h1] at a
  nlinarith [mul_pos hpos hpos]
private lemma cone_core (a0 a1 b0 b1 z0 z1 c0 c1 : ℝ)
    (h1 : 0 < (a0 * b1 - a1 * b0) * (a0 * z1 - a1 * z0))
    (h2 : 0 < (b0 * a1 - b1 * a0) * (b0 * z1 - b1 * z0))
    (ha : c0 * a0 + c1 * a1 ≤ 0) (hb : c0 * b0 + c1 * b1 ≤ 0) :
    c0 * z0 + c1 * z1 ≤ 0 := by
  by_contra h
  push Not at h
  have hne : a0 * b1 - a1 * b0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact lt_irrefl _ h1
  have hΔ : 0 < (a0 * b1 - a1 * b0) ^ 2 := by positivity
  have key : (a0 * b1 - a1 * b0) ^ 2 * (c0 * z0 + c1 * z1) =
      ((b0 * a1 - b1 * a0) * (b0 * z1 - b1 * z0)) * (c0 * a0 + c1 * a1) +
      ((a0 * b1 - a1 * b0) * (a0 * z1 - a1 * z0)) * (c0 * b0 + c1 * b1) := by ring
  have hpos := mul_pos hΔ h
  nlinarith [mul_nonneg h2.le (neg_nonneg.mpr ha), mul_nonneg h1.le (neg_nonneg.mpr hb)]
private lemma expose_all (A : Finset ℝ²) (s s' : ℝ²) (hs' : s' ∈ A)
    (h : dist s s' = diam (A : Set ℝ²)) :
    ∀ x ∈ A, x ≠ s → (s 0 - s' 0) * x 0 + (s 1 - s' 1) * x 1 <
      (s 0 - s' 0) * s 0 + (s 1 - s' 1) * s 1 := by
  intro x hx hne
  have h2 := expose s s' x _ h (dist_le_diam_of_mem A.finite_toSet.isBounded hx hs') hne
  linarith
private lemma left_all (A : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hD : 2 ≤ diam (A : Set ℝ²))
    (p q : ℝ²) (hp : p ∈ A) (hq : q ∈ A) (hpq : dist p q = 1)
    (hp' : ∃ p' ∈ A, dist p p' = diam (A : Set ℝ²))
    (hq' : ∃ q' ∈ A, dist q q' = diam (A : Set ℝ²))
    (r0 : ℝ²) (hr0 : r0 ∈ A) (h0p : r0 ≠ p) (h0q : r0 ≠ q)
    (h0 : 0 < (q 0 - p 0) * (r0 1 - p 1) - (q 1 - p 1) * (r0 0 - p 0)) :
    ∀ r ∈ A, r ≠ p → r ≠ q →
      0 < (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) := by
  intro r hr hrp hrq
  have s := side A hsep hD p q hp hq hpq hp' hq' r r0 hr hr0 hrp hrq h0p h0q
  exact (pos_iff_pos_of_mul_pos s).mpr h0
private lemma succ_unique (A : Finset ℝ²) (v a b : ℝ²) (ha : a ∈ A) (hb : b ∈ A)
    (hav : a ≠ v) (hbv : b ≠ v)
    (Pa : ∀ r ∈ A, r ≠ v → r ≠ a →
      0 < (a 0 - v 0) * (r 1 - v 1) - (a 1 - v 1) * (r 0 - v 0))
    (Pb : ∀ r ∈ A, r ≠ v → r ≠ b →
      0 < (b 0 - v 0) * (r 1 - v 1) - (b 1 - v 1) * (r 0 - v 0)) : a = b := by
  by_contra hne
  have h1 := Pa b hb hbv (Ne.symm hne)
  have h2 := Pb a ha hav hne
  linarith
private lemma pred_unique (A : Finset ℝ²) (v a b : ℝ²) (ha : a ∈ A) (hb : b ∈ A)
    (hav : a ≠ v) (hbv : b ≠ v)
    (Pa : ∀ r ∈ A, r ≠ a → r ≠ v →
      0 < (v 0 - a 0) * (r 1 - a 1) - (v 1 - a 1) * (r 0 - a 0))
    (Pb : ∀ r ∈ A, r ≠ b → r ≠ v →
      0 < (v 0 - b 0) * (r 1 - b 1) - (v 1 - b 1) * (r 0 - b 0)) : a = b := by
  by_contra hne
  have h1 := Pa b hb (Ne.symm hne) hbv
  have h2 := Pb a ha hne hav
  linarith
private lemma closed_all (A O : Finset ℝ²) (hOA : O ⊆ A) (hOne : O.Nonempty)
    (hO : ∀ w ∈ O, ∃ a ∈ O, ∃ b ∈ O, a ≠ w ∧ b ≠ w ∧
      (∀ r ∈ A, r ≠ w → r ≠ a →
        0 < (a 0 - w 0) * (r 1 - w 1) - (a 1 - w 1) * (r 0 - w 0)) ∧
      (∀ r ∈ A, r ≠ b → r ≠ w →
        0 < (w 0 - b 0) * (r 1 - b 1) - (w 1 - b 1) * (r 0 - b 0)))
    (x : ℝ²) (hx : x ∈ A) (c0 c1 : ℝ)
    (hexp : ∀ y ∈ A, y ≠ x → c0 * y 0 + c1 * y 1 < c0 * x 0 + c1 * x 1) : x ∈ O := by
  by_contra hxO
  obtain ⟨w, hwO, hmax⟩ :=
    Finset.exists_max_image O (fun y : ℝ² => c0 * y 0 + c1 * y 1) hOne
  obtain ⟨a, haO, b, hbO, haw, hbw, Pa, Pb⟩ := hO w hwO
  have hxw : x ≠ w := fun h => hxO (h ▸ hwO)
  have hxa : x ≠ a := fun h => hxO (h ▸ haO)
  have hxb : x ≠ b := fun h => hxO (h ▸ hbO)
  have h1 := Pa x hx hxw hxa
  have h2 := Pb x hx hxb hxw
  have la : c0 * a 0 + c1 * a 1 ≤ c0 * w 0 + c1 * w 1 := hmax a haO
  have lb : c0 * b 0 + c1 * b 1 ≤ c0 * w 0 + c1 * w 1 := hmax b hbO
  have lw := hexp w (hOA hwO) (Ne.symm hxw)
  by_cases hab : a = b
  · rw [hab] at h1
    linarith
  · have h3 := Pa b (hOA hbO) hbw (Ne.symm hab)
    have hc := cone_core _ _ _ _ _ _ c0 c1 (mul_pos h3 h1)
      (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith) (by linarith)
    linarith
private lemma cycle_enum {α : Type*} (V : Finset α) (f : α → α)
    (hfV : ∀ v ∈ V, f v ∈ V) (hinj : ∀ v ∈ V, ∀ w ∈ V, f v = f w → v = w)
    (v0 : α) (hv0 : v0 ∈ V) :
    ∃ p, 0 < p ∧ (∀ n, f^[n + p] v0 = f^[n] v0) ∧
      ∀ i < p, ∀ j < p, f^[i] v0 = f^[j] v0 → i = j := by
  classical
  have hcV : ∀ n, f^[n] v0 ∈ V := by
    intro n
    induction n with
    | zero => exact hv0
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hfV _ ih
  have hcancel : ∀ i k, f^[i + k] v0 = f^[i] v0 → f^[k] v0 = v0 := by
    intro i
    induction i with
    | zero =>
      intro k h
      simpa using h
    | succ i ih =>
      intro k h
      apply ih
      rw [show i + 1 + k = (i + k) + 1 by omega, Function.iterate_succ_apply',
        Function.iterate_succ_apply'] at h
      exact hinj _ (hcV _) _ (hcV _) h
  have hex : ∃ k, 0 < k ∧ f^[k] v0 = v0 := by
    obtain ⟨i, _, j, _, hne, hij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (V.card + 1)) (t := V) (f := fun n => f^[n] v0) (by simp)
      (fun n _ => hcV n)
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · refine ⟨j - i, by omega, hcancel i (j - i) ?_⟩
      rw [show i + (j - i) = j by omega]
      exact hij.symm
    · refine ⟨i - j, by omega, hcancel j (i - j) ?_⟩
      rw [show j + (i - j) = i by omega]
      exact hij
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_, ?_⟩
  · intro n
    rw [Function.iterate_add_apply, (Nat.find_spec hex).2]
  · intro i hi j hj h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · refine Nat.find_min hex (m := j - i) (by omega) ⟨by omega, hcancel i (j - i) ?_⟩
      rw [show i + (j - i) = j by omega]
      exact h.symm
    · refine Nat.find_min hex (m := i - j) (by omega) ⟨by omega, hcancel j (i - j) ?_⟩
      rw [show j + (i - j) = i by omega]
      exact h
private lemma succ_exists_V (A V : Finset ℝ²)
    (hVA : V ⊆ A)
    (hWV : ∀ v ∈ V, ∃ v' ∈ A, dist v v' = diam (A : Set ℝ²))
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hD : 2 ≤ diam (A : Set ℝ²))
    (v u1 u2 : ℝ²) (hv : v ∈ V) (hu1 : u1 ∈ V) (hu2 : u2 ∈ V)
    (d1 : dist v u1 = 1) (d2 : dist v u2 = 1) (hne : u1 ≠ u2) :
    ∃ a, (a = u1 ∨ a = u2) ∧ ∀ r ∈ A, r ≠ v → r ≠ a →
      0 < (a 0 - v 0) * (r 1 - v 1) - (a 1 - v 1) * (r 0 - v 0) := by
  have hu1v : u1 ≠ v := by intro h; rw [h, dist_self] at d1; norm_num at d1
  have hu2v : u2 ≠ v := by intro h; rw [h, dist_self] at d2; norm_num at d2
  have s := side A hsep hD v u1 (hVA hv) (hVA hu1) d1 (hWV v hv) (hWV u1 hu1) u2 u2
    (hVA hu2) (hVA hu2) hu2v (Ne.symm hne) hu2v (Ne.symm hne)
  rcases lt_trichotomy ((u1 0 - v 0) * (u2 1 - v 1) - (u1 1 - v 1) * (u2 0 - v 0)) 0 with
    h | h | h
  · exact ⟨u2, Or.inr rfl,
      left_all A hsep hD v u2 (hVA hv) (hVA hu2) d2 (hWV v hv) (hWV u2 hu2) u1 (hVA hu1) hu1v hne
        (by linarith)⟩
  · rw [h] at s; simp at s
  · exact ⟨u1, Or.inl rfl,
      left_all A hsep hD v u1 (hVA hv) (hVA hu1) d1 (hWV v hv) (hWV u1 hu1) u2 (hVA hu2) hu2v
        (Ne.symm hne) h⟩
private lemma rim_cycle_V (A V : Finset ℝ²)
    (hV : ∀ x, x ∈ V ↔ x ∈ A ∧ ∃ q ∈ A, dist x q = diam (A : Set ℝ²))
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hD : 2 ≤ diam (A : Set ℝ²))
    (hVne : V.Nonempty)
    (htwo : ∀ v ∈ V, 2 ≤ (V.filter (fun u => dist v u = 1)).card) :
    3 ≤ V.card ∧ ∃ c : ℕ → ℝ², (∀ i, c (i + V.card) = c i) ∧
      (∀ i < V.card, ∀ j < V.card, c i = c j → i = j) ∧
      (Finset.range V.card).image c = V ∧
      ∀ i, dist (c i) (c (i + 1)) = 1 ∧ ∀ r ∈ A, r ≠ c i → r ≠ c (i + 1) →
        0 < (c (i + 1) 0 - c i 0) * (r 1 - c i 1) - (c (i + 1) 1 - c i 1) * (r 0 - c i 0) := by
  classical
  have hVA : V ⊆ A := fun x hx => ((hV x).mp hx).1
  have hWV : ∀ v ∈ V, ∃ v' ∈ A, dist v v' = diam (A : Set ℝ²) := fun v hv => ((hV v).mp hv).2
  have hne1 : ∀ x y : ℝ², dist x y = 1 → x ≠ y := by
    intro x y h e; rw [e, dist_self] at h; norm_num at h
  have hsp : ∀ v ∈ V, ∃ a ∈ V, dist v a = 1 ∧ ∀ r ∈ A, r ≠ v → r ≠ a →
      0 < (a 0 - v 0) * (r 1 - v 1) - (a 1 - v 1) * (r 0 - v 0) := by
    intro v hv
    obtain ⟨u1, hu1, u2, hu2, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by omega) (htwo v hv))
    obtain ⟨hu1V, d1⟩ := Finset.mem_filter.mp hu1
    obtain ⟨hu2V, d2⟩ := Finset.mem_filter.mp hu2
    obtain ⟨a, ha, Pa⟩ := succ_exists_V A V hVA hWV hsep hD v u1 u2 hv hu1V hu2V d1 d2 hne
    rcases ha with rfl | rfl
    · exact ⟨a, hu1V, d1, Pa⟩
    · exact ⟨a, hu2V, d2, Pa⟩
  choose! f hfV hf1 hfP using hsp
  have hfinj : ∀ v ∈ V, ∀ w ∈ V, f v = f w → v = w := by
    intro v hv w hw e
    have Pw := hfP w hw; have dw := hf1 w hw
    rw [← e] at Pw dw
    exact pred_unique A (f v) v w (hVA hv) (hVA hw) (hne1 _ _ (hf1 v hv)) (hne1 _ _ dw)
      (hfP v hv) Pw
  obtain ⟨v0, hv0⟩ := hVne
  have hV3 : 3 ≤ V.card := by
    obtain ⟨u1, hu1, u2, hu2, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by omega) (htwo v0 hv0))
    obtain ⟨hu1V, d1⟩ := Finset.mem_filter.mp hu1
    obtain ⟨hu2V, d2⟩ := Finset.mem_filter.mp hu2
    have hsub : ({v0, u1, u2} : Finset ℝ²) ⊆ V := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc : ({v0, u1, u2} : Finset ℝ²).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne]
      · simp [hne1 _ _ d1, hne1 _ _ d2]
    exact hc ▸ Finset.card_le_card hsub
  obtain ⟨p, hp0, hper, hinj⟩ := cycle_enum V f hfV hfinj v0 hv0
  let c : ℕ → ℝ² := fun n => f^[n] v0
  have hcper : ∀ n, c (n + p) = c n := fun n => hper n
  have hcs : ∀ n, c (n + 1) = f (c n) := fun n => Function.iterate_succ_apply' f n v0
  have hcV : ∀ n, c n ∈ V := by
    intro n; induction n with
    | zero => exact hv0
    | succ n ih => rw [hcs]; exact hfV _ ih
  have hcmod : ∀ n, c n = c (n % p) := by
    have key : ∀ t m, c (m + t * p) = c m := by
      intro t; induction t with
      | zero => intro m; simp
      | succ t ih => intro m; rw [show m + (t + 1) * p = (m + t * p) + p by ring, hcper, ih]
    intro n; have h := key (n / p) (n % p); rw [Nat.mod_add_div'] at h; exact h
  have hcO : ∀ n, c n ∈ (Finset.range p).image c := fun n => by
    rw [hcmod n]; exact Finset.mem_image_of_mem c (Finset.mem_range.mpr (Nat.mod_lt _ hp0))
  have hOV : (Finset.range p).image c ⊆ V := by
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hcV i
  have hprev : ∀ i, f (c (i + (p - 1))) = c i := fun i => by
    rw [← hcs, show i + (p - 1) + 1 = i + p by omega, hcper]
  have hVO : V ⊆ (Finset.range p).image c := by
    intro v hv
    obtain ⟨v', hv'A, hvv'⟩ := hWV v hv
    refine closed_all A _ (hOV.trans hVA) ⟨c 0, hcO 0⟩ ?_ v (hVA hv) _ _
      (expose_all A v v' hv'A hvv')
    intro w hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    refine ⟨c (i + 1), hcO _, c (i + (p - 1)), hcO _, ?_, ?_, ?_, ?_⟩
    · rw [hcs]; exact Ne.symm (hne1 _ _ (hf1 _ (hcV i)))
    · have h := hf1 _ (hcV (i + (p - 1))); rw [hprev] at h; exact hne1 _ _ h
    · rw [hcs]; exact hfP _ (hcV i)
    · have h := hfP _ (hcV (i + (p - 1))); rw [hprev] at h; exact h
  have hOeq : (Finset.range p).image c = V := Finset.Subset.antisymm hOV hVO
  have hcard : V.card = p := by
    rw [← hOeq, Finset.card_image_of_injOn, Finset.card_range]
    exact fun i hi j hj h => hinj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h
  refine ⟨hV3, c, ?_, ?_, ?_, ?_⟩
  · intro i; rw [hcard]; exact hper i
  · intro i hi j hj h; rw [hcard] at hi hj; exact hinj i hi j hj h
  · rw [hcard]; exact hOeq
  · intro i; rw [hcs]; exact ⟨hf1 _ (hcV i), hfP _ (hcV i)⟩
end OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
end
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
open private orbitOf orbitsOf orbitCount CombMap CombMap.phi CombMap.alpha GraphConnected NonCrossing
  NonCrossing.toCombMap contactDarts dartArg dartGap dartGap_bounds rawStar mem_rawStar sigma_val
  rawStar_wrap_iff det2 asComplex asComplex_norm
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (rim_cycle_V succ_exists_V succ_unique diam_ge_two)
namespace Most
private abbrev Sep (C : Finset ℝ²) : Prop := ∀ p ∈ C, ∀ q ∈ C, p ≠ q → 1 ≤ dist p q
private noncomputable abbrev mapa (C : Finset ℝ²) (h : Sep C) : CombMap C (contactDarts C) :=
  NonCrossing.toCombMap (H1Planar.contactDarts_nonCrossing h)
private noncomputable def pocetSten (C : Finset ℝ²) (h : Sep C) : ℕ := orbitCount (CombMap.phi (mapa C h))
private theorem reach_V (A V I : Finset ℝ²)
    (hI : ∀ x, x ∈ I ↔ x ∈ A ∧ x ∉ V ∧ ∃ q ∈ A, dist x q = 1)
    (s : ℝ² → ℝ² → ℝ) (h0 : ∀ p q, 0 ≤ s p q ∧ s p q = s q p)
    (h1 : ∀ p ∈ A, ∀ q ∈ A, s p q ≠ 0 ↔ dist p q = 1 ∧ (p ∉ V ∨ q ∉ V))
    (h2 : ∀ p ∈ I, ∑ q ∈ A, s p q • (p - q) = 0) (p0 : ℝ²) (hp0 : p0 ∈ I) :
    ∃ v ∈ V, Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ dist x y = 1) p0 v := by
  classical
  by_contra hno
  push Not at hno
  let W := A.filter (Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ dist x y = 1) p0)
  have hWI : ∀ p ∈ W, p ∈ I := by
    intro p hp
    obtain ⟨hpA, hr⟩ := Finset.mem_filter.mp hp
    refine (hI p).mpr ⟨hpA, fun h => hno p h hr, ?_⟩
    rcases Relation.ReflTransGen.cases_tail hr with h | ⟨b, _, hb, _, hd⟩
    · rw [h]; exact ((hI p0).mp hp0).2.2
    · exact ⟨b, hb, by rwa [dist_comm]⟩
  have hcl : ∀ p ∈ W, ∀ q ∈ A, s p q ≠ 0 → q ∈ W := by
    intro p hp q hq hs
    obtain ⟨hpA, hr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hq, hr.tail ⟨hpA, hq, ((h1 p hpA q hq).mp hs).1⟩⟩
  have e1 : ∑ p ∈ W, ∑ q ∈ W, s p q * ⟪p, p - q⟫_ℝ = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have h := congrArg (fun x => ⟪p, x⟫_ℝ) (h2 p (hWI p hp))
    simp only [inner_sum, inner_smul_right, inner_zero_right] at h
    rw [← h]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hqW => ?_
    have : s p q = 0 := by by_contra hs; exact hqW (hcl p hp q hq hs)
    rw [this, zero_mul]
  have e2 : ∑ p ∈ W, ∑ q ∈ W, s p q * ⟪q, q - p⟫_ℝ = 0 := by
    rw [Finset.sum_comm, ← e1]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [(h0 q p).2]
  have e3 : ∑ p ∈ W, ∑ q ∈ W, s p q * ‖p - q‖ ^ 2 = 0 := by
    rw [← add_zero (0 : ℝ)]
    nth_rw 1 [← e1]
    rw [← e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← mul_add, ← real_inner_self_eq_norm_sq, inner_sub_left]
    congr 1
    rw [← neg_sub p q, inner_neg_right]
    ring
  obtain ⟨hA, hnV, q, hq, hd⟩ := (hI p0).mp hp0
  have hs : s p0 q ≠ 0 := (h1 p0 hA q hq).mpr ⟨hd, Or.inl hnV⟩
  have hW0 : p0 ∈ W := Finset.mem_filter.mpr ⟨hA, .refl⟩
  have hnn : ∀ p q, 0 ≤ s p q * ‖p - q‖ ^ 2 := fun p q => mul_nonneg (h0 p q).1 (sq_nonneg _)
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => Finset.sum_nonneg fun q _ => hnn p q).mp
    e3 p0 hW0
  have h' := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => hnn p0 q).mp h q (hcl p0 hW0 q hq hs)
  rw [← dist_eq_norm, hd] at h'
  exact hs (by simpa using h')
private theorem rim_deg_le (A V : Finset ℝ²)
    (hV : ∀ x, x ∈ V ↔ x ∈ A ∧ ∃ q ∈ A, dist x q = diam (A : Set ℝ²))
    (hsep : Sep A) (hD : 2 ≤ diam (A : Set ℝ²)) (v : ℝ²) (hv : v ∈ V) :
    (V.filter (fun u => dist v u = 1)).card ≤ 2 := by
  by_contra h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (not_le.mp h)
  simp only [Finset.mem_filter] at ha hb hc
  have hVA : V ⊆ A := fun x hx => ((hV x).mp hx).1
  have key := succ_exists_V A V hVA (fun v hv => ((hV v).mp hv).2) hsep hD v
  obtain ⟨x, hx, Px⟩ := key a b hv ha.1 hb.1 ha.2 hb.2 hab
  obtain ⟨y, hy, Py⟩ := key a c hv ha.1 hc.1 ha.2 hc.2 hac
  obtain ⟨z, hz, Pz⟩ := key b c hv hb.1 hc.1 hb.2 hc.2 hbc
  have nv : ∀ u, dist v u = 1 → u ≠ v := by rintro u h rfl; simp at h
  have u := succ_unique A v
  have hx' : x ∈ A ∧ x ≠ v := by
    rcases hx with rfl | rfl
    exacts [⟨hVA ha.1, nv _ ha.2⟩, ⟨hVA hb.1, nv _ hb.2⟩]
  have hy' : y ∈ A ∧ y ≠ v := by
    rcases hy with rfl | rfl
    exacts [⟨hVA ha.1, nv _ ha.2⟩, ⟨hVA hc.1, nv _ hc.2⟩]
  have hz' : z ∈ A ∧ z ≠ v := by
    rcases hz with rfl | rfl
    exacts [⟨hVA hb.1, nv _ hb.2⟩, ⟨hVA hc.1, nv _ hc.2⟩]
  have hxy := u x y hx'.1 hy'.1 hx'.2 hy'.2 Px Py
  have hxz := u x z hx'.1 hz'.1 hx'.2 hz'.2 Px Pz
  grind
private structure Sit (A V I C : Finset ℝ²) : Prop where
  hV : ∀ x, x ∈ V ↔ x ∈ A ∧ ∃ q ∈ A, dist x q = diam (A : Set ℝ²)
  hI : ∀ x, x ∈ I ↔ x ∈ A ∧ x ∉ V ∧ ∃ q ∈ A, dist x q = 1
  hC : ∀ x, x ∈ C ↔ x ∈ A ∧ ∃ q ∈ A, dist x q = 1
  sep : Sep A
  two_le : 2 ≤ diam (A : Set ℝ²)
  ne : V.Nonempty
  deg : ∀ v ∈ V, 2 ≤ (V.filter (fun u => dist v u = 1)).card
  napeti : ∃ s : ℝ² → ℝ² → ℝ, (∀ p q, 0 ≤ s p q ∧ s p q = s q p) ∧
    (∀ p ∈ A, ∀ q ∈ A, s p q ≠ 0 ↔ dist p q = 1 ∧ (p ∉ V ∨ q ∉ V)) ∧
    ∀ p ∈ I, ∑ q ∈ A, s p q • (p - q) = 0
variable {A V I C : Finset ℝ²}
private theorem Sit.sepC (h : Sit A V I C) : Sep C :=
  fun p hp q hq => h.sep p ((h.hC p).mp hp).1 q ((h.hC q).mp hq).1
private theorem Sit.mem_darts (h : Sit A V I C) (z : ℝ² × ℝ²) :
    z ∈ contactDarts C ↔ z.1 ∈ A ∧ z.2 ∈ A ∧ dist z.1 z.2 = 1 := by
  obtain ⟨p, q⟩ := z
  rw [H1Planar.mem_contactDarts, h.hC, h.hC]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a.1, b.1, c⟩,
    fun ⟨a, b, c⟩ => ⟨⟨a, q, b, c⟩, ⟨b, p, a, by rwa [dist_comm]⟩, c⟩⟩
private theorem Sit.VC (h : Sit A V I C) (v : ℝ²) (hv : v ∈ V) : v ∈ C := by
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (lt_of_lt_of_le two_pos (h.deg v hv))
  obtain ⟨hu, hd⟩ := Finset.mem_filter.mp hu
  exact (h.hC v).mpr ⟨((h.hV v).mp hv).1, u, ((h.hV u).mp hu).1, hd⟩
private theorem Sit.connected (h : Sit A V I C) : GraphConnected C (contactDarts C) := by
  obtain ⟨-, c, -, -, himg, hstep⟩ := rim_cycle_V A V h.hV h.sep h.two_le h.ne h.deg
  have hcV : ∀ n < V.card, c n ∈ V := fun n hn => by
    have := Finset.mem_image_of_mem c (Finset.mem_range.mpr hn)
    rwa [himg] at this
  have sym : ∀ x y, Relation.ReflTransGen (fun x y => (x, y) ∈ contactDarts C) x y →
      Relation.ReflTransGen (fun x y => (x, y) ∈ contactDarts C) y x := by
    intro x y hxy
    induction hxy with
    | refl => exact .refl
    | tail _ hab ih =>
      rw [h.mem_darts] at hab
      exact .head ((h.mem_darts _).mpr ⟨hab.2.1, hab.1, by rw [dist_comm]; exact hab.2.2⟩) ih
  have hcr : ∀ n < V.card, Relation.ReflTransGen (fun x y => (x, y) ∈ contactDarts C) (c 0) (c n) := by
    intro n
    induction n with
    | zero => exact fun _ => .refl
    | succ n ih =>
      intro hn
      refine (ih (by omega)).tail ((h.mem_darts _).mpr ⟨?_, ?_, (hstep n).1⟩)
      · exact ((h.hV _).mp (hcV n (by omega))).1
      · exact ((h.hV _).mp (hcV _ hn)).1
  have hVr : ∀ v ∈ V, Relation.ReflTransGen (fun x y => (x, y) ∈ contactDarts C) (c 0) v := by
    intro v hv
    rw [← himg] at hv
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hv
    exact hcr n (Finset.mem_range.mp hn)
  have hall : ∀ x ∈ C, Relation.ReflTransGen (fun x y => (x, y) ∈ contactDarts C) x (c 0) := by
    intro x hx
    by_cases hxV : x ∈ V
    · exact sym _ _ (hVr x hxV)
    · obtain ⟨s, h0, h1, h2⟩ := h.napeti
      have hx' := (h.hC x).mp hx
      obtain ⟨v, hv, hr⟩ := reach_V A V I h.hI s h0 h1 h2 x ((h.hI x).mpr ⟨hx'.1, hxV, hx'.2⟩)
      exact (Relation.ReflTransGen.mono (fun a b hab => (h.mem_darts (a, b)).mpr hab) _ _ hr).trans (sym _ _ (hVr v hv))
  exact fun u hu v hv => (hall u hu).trans (sym _ _ (hall v hv))
private theorem Sit.card_C (h : Sit A V I C) : C.card = V.card + I.card := by
  classical
  have hd : Disjoint V I := Finset.disjoint_left.mpr fun x hx hi => ((h.hI x).mp hi).2.1 hx
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext x
  rw [Finset.mem_union, h.hI]
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · by_cases hxV : x ∈ V
    · exact .inl hxV
    · have := (h.hC x).mp hx
      exact .inr ⟨this.1, hxV, this.2⟩
  · rcases hx with hx | hx
    · exact h.VC x hx
    · exact (h.hC x).mpr ⟨hx.1, hx.2.2⟩
private theorem Sit.card_darts (h : Sit A V I C) (E : Finset (ℝ² × ℝ²))
    (hE : ∀ z, z ∈ E ↔ (z.1 ∈ A ∧ z.2 ∈ A) ∧ dist z.1 z.2 = 1 ∧ (z.1 ∉ V ∨ z.2 ∉ V)) :
    (contactDarts C).card = 2 * V.card + E.card := by
  classical
  have hVA : ∀ x ∈ V, x ∈ A := fun x hx => ((h.hV x).mp hx).1
  have h1 : (contactDarts C).filter (fun z => z.1 ∈ V ∧ z.2 ∈ V) =
      V.biUnion fun v => (V.filter (fun u => dist v u = 1)).image (Prod.mk v) := by
    ext ⟨p, q⟩
    simp only [Finset.mem_filter, h.mem_darts, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, _, hd⟩, hp, hq⟩
      exact ⟨p, hp, q, ⟨hq, hd⟩, rfl, rfl⟩
    · rintro ⟨_, hp, _, ⟨hq, hd⟩, rfl, rfl⟩
      exact ⟨⟨hVA _ hp, hVA _ hq, hd⟩, hp, hq⟩
  have h2 : (contactDarts C).filter (fun z => ¬(z.1 ∈ V ∧ z.2 ∈ V)) = E := by
    ext z
    rw [Finset.mem_filter, h.mem_darts, hE]
    tauto
  rw [← Finset.card_filter_add_card_filter_not (s := contactDarts C)
    (fun z => z.1 ∈ V ∧ z.2 ∈ V), h1, h2, Finset.card_biUnion]
  · congr 1
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.card_image_of_injective _ (Prod.mk_right_injective v)]
    exact le_antisymm (rim_deg_le A V h.hV h.sep h.two_le v hv) (h.deg v hv)
  · intro v _ w _ hvw
    refine Finset.disjoint_left.mpr fun z hz hz' => hvw ?_
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨_, _, h'⟩ := Finset.mem_image.mp hz'
    exact (congrArg Prod.fst h').symm
private theorem Sit.euler (h : Sit A V I C) (E : Finset (ℝ² × ℝ²))
    (hE : ∀ z, z ∈ E ↔ (z.1 ∈ A ∧ z.2 ∈ A) ∧ dist z.1 z.2 = 1 ∧ (z.1 ∉ V ∨ z.2 ∉ V)) :
    E.card + 4 = 2 * I.card + 2 * pocetSten C h.sepC := by
  have h3 := (rim_cycle_V A V h.hV h.sep h.two_le h.ne h.deg).1
  have hc := h.card_C
  have hd := h.card_darts E hE
  have he := H1Planar.contact_euler_input C h.sepC (by omega) h.connected
  dsimp only at he
  unfold pocetSten mapa
  omega
section Uhly
variable {E : Finset (ℝ² × ℝ²)} (hE : NonCrossing C E)
private noncomputable def uhel (d : {z // z ∈ E}) : ℝ :=
  dartGap d.1 (CombMap.sigma (NonCrossing.toCombMap hE) d).1
private theorem uhel_pos (d : {z // z ∈ E}) : 0 < uhel hE d := (dartGap_bounds _ _).1
end Uhly
private theorem souradnice {p q : ℝ²} (h : dist p q = 1) :
    q 0 - p 0 = cos (dartArg (p, q)) ∧ q 1 - p 1 = sin (dartArg (p, q)) := by
  have hn : ‖asComplex (q - p)‖ = 1 := by rw [asComplex_norm, ← dist_eq_norm, dist_comm, h]
  have hc := Complex.norm_mul_cos_arg (asComplex (q - p))
  have hs := Complex.norm_mul_sin_arg (asComplex (q - p))
  rw [hn, one_mul] at hc hs
  exact ⟨hc.symm, hs.symm⟩
private theorem cos_gap (a b : ℝ² × ℝ²) : cos (dartGap a b) = cos (dartArg b - dartArg a) ∧
    sin (dartGap a b) = sin (dartArg b - dartArg a) := by
  unfold dartGap
  split_ifs <;> simp
section Sten
variable (hsep : Sep C)
  (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
private noncomputable abbrev uh (d : {z // z ∈ contactDarts C}) : ℝ :=
  uhel (H1Planar.contactDarts_nonCrossing hsep) d
end Sten
section Ucet
open scoped Classical
variable (hsep : Sep C)
private theorem Sit.vnejsi (h : Sit A V I C) :
    ∃ O ∈ orbitsOf (CombMap.phi (mapa C h.sepC)), O.image (fun d => d.1.1) = V ∧
      ∀ d ∈ O, d.1.2 ∈ V ∧ ∀ x ∈ C, x ≠ d.1.1 → x ≠ d.1.2 →
        0 < det2 (d.1.2 - d.1.1) (x - d.1.1) := by
  obtain ⟨h3, c, hper, hinj, himg, hstep⟩ := rim_cycle_V A V h.hV h.sep h.two_le h.ne h.deg
  have hmod : ∀ n, c (n % V.card) = c n := fun n => Function.Periodic.map_mod_nat hper n
  have hcV : ∀ n, c n ∈ V := fun n => by
    have := Finset.mem_image_of_mem c (Finset.mem_range.mpr (Nat.mod_lt n (show 0 < V.card by omega)))
    rwa [himg, hmod] at this
  have : NeZero V.card := ⟨by omega⟩
  have hVA : ∀ x ∈ V, x ∈ A := fun x hx => ((h.hV x).mp hx).1
  let d : Fin V.card → {z // z ∈ contactDarts C} := fun i =>
    ⟨(c i, c (i + 1)), (h.mem_darts _).mpr ⟨hVA _ (hcV _), hVA _ (hcV _), (hstep i).1⟩⟩
  have hrot : ∀ i : Fin V.card, ((finRotate V.card i : Fin V.card) : ℕ) = (i + 1) % V.card := by
    intro i
    obtain ⟨k, hk⟩ : ∃ k, V.card = k + 1 := ⟨V.card - 1, by omega⟩
    revert i; rw [hk]; intro i
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have hnext : ∀ i, (d (finRotate V.card i)).1.1 = (d i).1.2 := fun i => by
    change c _ = c _; rw [hrot, hmod]
  have hno : ∀ i, (d i).1.1 ≠ (d (finRotate V.card i)).1.2 := by
    intro i he
    change c i = c (_ + 1) at he
    have hi := i.2
    rw [hrot, ← hmod (_ + 1), Nat.mod_add_mod] at he
    have := hinj _ hi _ (Nat.mod_lt _ (by omega)) he
    rcases lt_or_ge (i.1 + 1 + 1) V.card with hl | hl
    · rw [Nat.mod_eq_of_lt hl] at this; omega
    · rw [Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (by omega)] at this; omega
  have hs : ∀ i, ∀ x ∈ C, x ≠ (d i).1.1 → x ≠ (d i).1.2 →
      0 < det2 ((d i).1.2 - (d i).1.1) (x - (d i).1.1) := fun i x hx h1 h2 =>
    (hstep i).2 x ((h.hC x).mp hx).1 h1 h2
  have ho := (H1Planar.L3Two.exterior_orbit_of_supporting_cycle
    (H1Planar.contactDarts_nonCrossing h.sepC) d hnext hno hs 0).1
  refine ⟨orbitOf (CombMap.phi (mapa C h.sepC)) (d 0),
    (H1Planar.mem_orbitsOf_iff _).mpr ⟨_, rfl⟩, ?_, ?_⟩
  · refine (congrArg (Finset.image fun d => d.1.1) ho).trans ?_
    ext x
    have hx : x ∈ V ↔ ∃ n < V.card, c n = x := by
      conv_lhs => rw [← himg]
      simp
    rw [hx]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, i.2, hi⟩, fun ⟨i, hi, hx⟩ => ⟨⟨i, hi⟩, hx⟩⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (ho ▸ he)
    exact ⟨hcV _, hs i⟩
end Ucet
end Most
end
section
open EuclideanGeometry
open scoped InnerProductSpace
namespace Pasy
private theorem ic (v w : ℝ²) : ⟪v, w⟫_ℝ = v 0 * w 0 + v 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
private theorem nc (v : ℝ²) : ‖v‖ = 1 ↔ v 0 ^ 2 + v 1 ^ 2 = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]; simp
private theorem rozklad {e n : ℝ²} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hen : ⟪e, n⟫_ℝ = 0) (v w : ℝ²) :
    ⟪v, w⟫_ℝ = ⟪v, e⟫_ℝ * ⟪w, e⟫_ℝ + ⟪v, n⟫_ℝ * ⟪w, n⟫_ℝ := by
  rw [nc] at he hn
  simp only [ic] at *
  have h0 : n 0 ^ 2 = e 1 ^ 2 := by
    linear_combination (e 0 * n 0 - e 1 * n 1) * hen - (n 0 ^ 2) * he + (e 1 ^ 2) * hn
  have h1 : n 1 ^ 2 = e 0 ^ 2 := by linarith
  have h2 : e 0 * e 1 + n 0 * n 1 = 0 := by
    linear_combination (e 0 * n 1 + e 1 * n 0) * hen - (n 0 * n 1) * he - (e 0 * e 1) * hn
  linear_combination (-(v 0 * w 0)) * (he + h0) - (v 1 * w 1) * (he + h1) - (v 0 * w 1 + v 1 * w 0) * h2
variable {p p' : ℕ → ℝ²} {e n e' n' : ℝ²} {k k' : ℕ}
end Pasy
end
section
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha NonCrossing
  NonCrossing.toCombMap contactDarts dartArg dartGap dartGap_bounds det2
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Most
variable {C : Finset ℝ²}
section Mapa
variable (hsep : Sep C)
private def vek (d : {z // z ∈ contactDarts C}) : ℝ² := d.1.2 - d.1.1
private def A3h (O : Finset {z // z ∈ contactDarts C}) : Prop :=
  ∀ d, CombMap.sigma (mapa C hsep) d ∉ O → uh hsep d ≤ π
private def Kosy (O : Finset {z // z ∈ contactDarts C}) (d : {z // z ∈ contactDarts C}) : Prop :=
  d ∉ O ∧ (orbitOf (CombMap.phi (mapa C hsep)) d).card = 4
private theorem phi1 (d : {z // z ∈ contactDarts C}) : (CombMap.phi (mapa C hsep) d).1.1 = d.1.2 :=
  CombMap.sigma_fst (mapa C hsep) (CombMap.alpha (mapa C hsep) d)
variable {hsep} {O : Finset {z // z ∈ contactDarts C}}
private theorem phi_mem (hO : O ∈ orbitsOf (CombMap.phi (mapa C hsep))) (d : {z // z ∈ contactDarts C}) :
    CombMap.phi (mapa C hsep) d ∈ O ↔ d ∈ O := by
  obtain ⟨x, rfl⟩ := (H1Planar.mem_orbitsOf_iff _).mp hO
  rw [H1Planar.mem_orbitOf_iff, H1Planar.mem_orbitOf_iff, Equiv.Perm.sameCycle_apply_right]
private noncomputable def tau (hsep : Sep C) (d : {z // z ∈ contactDarts C}) : {z // z ∈ contactDarts C} :=
  CombMap.phi (mapa C hsep) (CombMap.phi (mapa C hsep) (CombMap.alpha (mapa C hsep) d))
variable (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
  (hO : O ∈ orbitsOf (CombMap.phi (mapa C hsep))) (h3 : A3h hsep O)
include htri hO h3
variable {d d' : {z // z ∈ contactDarts C}} {k k' : ℕ}
end Mapa
end Most
end
section
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha NonCrossing
  NonCrossing.toCombMap contactDarts
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (rim_cycle_V)
namespace Most
variable {C : Finset ℝ²} {hsep : Sep C} {O : Finset {z // z ∈ contactDarts C}}
private def Konec (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C}) (d : {z // z ∈ contactDarts C}) :
    Prop := ¬ Kosy hsep O d
private noncomputable def pocetK (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C})
    (d : {z // z ∈ contactDarts C}) : ℕ :=
  sInf {k | Konec hsep O (CombMap.alpha (mapa C hsep) ((tau hsep)^[k] d))}
variable (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
  (hO : O ∈ orbitsOf (CombMap.phi (mapa C hsep))) (h3 : A3h hsep O)
include htri hO h3
end Most
end
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
open private orbitOf orbitsOf orbitCount CombMap CombMap.phi CombMap.alpha GraphConnected NonCrossing
  NonCrossing.toCombMap contactDarts dartArg dartGap dartGap_bounds dartGap_lt_pi_iff_det dartArg_eq_of_gap_eq
  CombMap.phi_two_ne det2 asComplex asComplex_norm
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (rim_cycle_V)
namespace Most
variable {A V I C : Finset ℝ²}
private def Vnejsi (V : Finset ℝ²) (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C}) : Prop :=
  O ∈ orbitsOf (CombMap.phi (mapa C hsep)) ∧ O.image (fun d => d.1.1) = V ∧
    ∀ d ∈ O, d.1.2 ∈ V ∧ ∀ x ∈ C, x ≠ d.1.1 → x ≠ d.1.2 → 0 < det2 (d.1.2 - d.1.1) (x - d.1.1)
private theorem Sit.ex_vnejsi (h : Sit A V I C) : ∃ O, Vnejsi V h.sepC O := by
  obtain ⟨O, a, b, c⟩ := h.vnejsi
  exact ⟨O, a, b, c⟩
private theorem ne_dart (d : {z // z ∈ contactDarts C}) : d.1.1 ≠ d.1.2 := by
  intro h
  have := (H1Planar.mem_contactDarts.mp d.2).2.2
  rw [h, dist_self] at this
  exact zero_ne_one this
private theorem Vnejsi.card (hsep : Sep C) {O : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V hsep O) :
    O.card = V.card := by
  classical
  obtain ⟨-, hV, hl⟩ := hO
  rw [← hV]
  refine (Finset.card_image_of_injOn fun d hd e he hde => ?_).symm
  have hde : d.1.1 = e.1.1 := hde
  by_contra hne
  have h2 : d.1.2 ≠ e.1.2 := fun h => hne (Subtype.ext (Prod.ext hde h))
  have nd := ne_dart d
  have ne := ne_dart e
  have a := (hl d hd).2 e.1.2 (H1Planar.mem_contactDarts.mp e.2).2.1 (hde ▸ ne.symm) h2.symm
  have b := (hl e he).2 d.1.2 (H1Planar.mem_contactDarts.mp d.2).2.1 (hde ▸ nd.symm) h2
  rw [hde] at a
  rw [H1Planar.det2_skew] at a
  linarith
section A2
open scoped Classical
private theorem A2 (h : Sit A V I C) (E : Finset (ℝ² × ℝ²))
    (hE : ∀ z, z ∈ E ↔ (z.1 ∈ A ∧ z.2 ∈ A) ∧ dist z.1 z.2 = 1 ∧ (z.1 ∉ V ∨ z.2 ∉ V))
    {O : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O) :
    (4 + E.card - 4 * I.card : ℤ) =
      V.card - ∑ f ∈ (orbitsOf (CombMap.phi (mapa C h.sepC))).erase O, ((f.card : ℤ) - 4) := by
  have he := h.euler E hE
  have hd := h.card_darts E hE
  have hc : pocetSten C h.sepC = (orbitsOf (CombMap.phi (mapa C h.sepC))).card :=
    H1Planar.orbitCount_eq_card_orbitsOf _
  have h1 := Finset.card_erase_add_one hO.1
  have h2 := H1Planar.sum_orbit_cards (CombMap.phi (mapa C h.sepC))
  rw [← Finset.sum_erase_add _ _ hO.1, hO.card, Fintype.card_coe] at h2
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum]
  omega
private theorem A2_zaver (h : Sit A V I C) (E : Finset (ℝ² × ℝ²))
    (hE : ∀ z, z ∈ E ↔ (z.1 ∈ A ∧ z.2 ∈ A) ∧ dist z.1 z.2 = 1 ∧ (z.1 ∉ V ∨ z.2 ∉ V))
    {O : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O) :
    E.card ≤ 4 * I.card ↔ (V.card : ℤ) ≤
      4 + ∑ f ∈ (orbitsOf (CombMap.phi (mapa C h.sepC))).erase O, ((f.card : ℤ) - 4) := by
  have := A2 h E hE hO
  omega
end A2
private theorem dartArg_mem (z : ℝ² × ℝ²) : -π < dartArg z ∧ dartArg z ≤ π :=
  ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
private theorem dist_gap {p q r : ℝ²} (hq : dist p q = 1) (hr : dist p r = 1) :
    dist q r ^ 2 = 2 - 2 * cos (dartGap (p, q) (p, r)) := by
  obtain ⟨a, b⟩ := souradnice hq
  obtain ⟨c, d⟩ := souradnice hr
  have h1 := sin_sq_add_cos_sq (dartArg (p, q))
  have h2 := sin_sq_add_cos_sq (dartArg (p, r))
  rw [(cos_gap _ _).1, cos_sub, EuclideanSpace.dist_eq,
    sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]
  rw [← a, ← b] at *
  rw [← c, ← d] at *
  linear_combination h1 + h2
private theorem det_gap {p q r : ℝ²} (hq : dist p q = 1) (hr : dist p r = 1) :
    det2 (q - p) (r - p) = sin (dartGap (p, q) (p, r)) := by
  obtain ⟨a, b⟩ := souradnice hq
  obtain ⟨c, d⟩ := souradnice hr
  rw [(cos_gap _ _).2, sin_sub, ← a, ← b, ← c, ← d]
  simp only [det2, PiLp.sub_apply]
  ring
private theorem dart_rep {d : {z // z ∈ contactDarts C}} {p : ℝ²} (h : d.1.1 = p) : d.1 = (p, d.1.2) :=
  Prod.ext h rfl
private theorem A3_dolni (hsep : Sep C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (d : {z // z ∈ contactDarts C}) : π / 3 < uh hsep d := by
  by_contra! hle
  let e := CombMap.sigma (mapa C hsep) d
  have he : e.1.1 = d.1.1 := CombMap.sigma_fst _ d
  obtain ⟨d1, d2, dd⟩ := H1Planar.mem_contactDarts.mp d.2
  obtain ⟨-, e2, de⟩ := H1Planar.mem_contactDarts.mp e.2
  rw [he] at de
  have hu : uh hsep d = dartGap (d.1.1, d.1.2) (d.1.1, e.1.2) := by
    change dartGap d.1 e.1 = _
    rw [← dart_rep he]
  have hg := dist_gap dd de
  rw [← hu] at hg
  have hpos : 0 < uh hsep d := uhel_pos _ d
  have hc : 1 / 2 ≤ cos (uh hsep d) := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi hpos.le (by linarith [pi_pos]) hle
  by_cases hne : d.1.2 = e.1.2
  · have hgap : uh hsep d = 2 * π := by
      rw [hu, ← hne]; simp [dartGap]
    linarith [pi_pos]
  · have h1 := hsep _ d2 _ e2 hne
    have h2 : dist d.1.2 e.1.2 = 1 := by nlinarith
    exact htri ⟨_, d1, _, d2, _, e2, dd, h2, de⟩
end Most
end
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
open private orbitOf orbitsOf orbitCount CombMap CombMap.phi CombMap.alpha GraphConnected NonCrossing
  NonCrossing.toCombMap contactDarts dartArg dartGap dartGap_bounds dartGap_lt_pi_iff_det dartArg_eq_of_gap_eq
  CombMap.phi_two_ne det2
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (rim_cycle_V)
namespace Most
variable {A V I C : Finset ℝ²}
private theorem A3_horni_I (h : Sit A V I C) (d : {z // z ∈ contactDarts C}) (hd : d.1.1 ∉ V) :
    uh h.sepC d ≤ π := by
  by_contra! hgt
  obtain ⟨s, h0, h1, h2⟩ := h.napeti
  obtain ⟨hpA, hqA, hpq⟩ := (h.mem_darts _).mp d.2
  have hNC := H1Planar.contactDarts_nonCrossing h.sepC
  have hpI : d.1.1 ∈ I := (h.hI _).mpr ⟨hpA, hd, _, hqA, hpq⟩
  have key : ∀ r ∈ A, dist d.1.1 r = 1 → r ≠ d.1.2 → det2 (d.1.2 - d.1.1) (r - d.1.1) < 0 := by
    intro r hr hpr hne
    have hm := H1Planar.NonCrossing.sigma_minimizes_dartGap hNC d
      ⟨(d.1.1, r), (h.mem_darts _).mpr ⟨hpA, hr, hpr⟩⟩ rfl
    have hm : uh h.sepC d ≤ dartGap (d.1.1, d.1.2) (d.1.1, r) := hm
    have hb := (dartGap_bounds (d.1.1, d.1.2) (d.1.1, r)).2
    have hlt : dartGap (d.1.1, d.1.2) (d.1.1, r) < 2 * π := by
      refine lt_of_le_of_ne hb fun he => hne ?_
      have ha : dartArg (d.1.1, r) = dartArg (d.1.1, d.1.2) := by
        refine dartArg_eq_of_gap_eq (a := (d.1.1, d.1.2)) ?_
        rw [he]; simp [dartGap]
      exact H1Planar.NonCrossing.dartArg_inj hNC ((h.mem_darts _).mpr ⟨hpA, hr, hpr⟩) d.2 ha
    rw [det_gap hpq hpr, ← sin_sub_two_pi]
    exact sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  have hdet : ∑ r ∈ A, s d.1.1 r * det2 (d.1.2 - d.1.1) (r - d.1.1) = 0 := by
    have h3 := h2 _ hpI
    have e0 := congrArg (fun x : ℝ² => x 0) h3
    have e1 := congrArg (fun x : ℝ² => x 1) h3
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      PiLp.zero_apply] at e0 e1
    have e : ∀ r, s d.1.1 r * det2 (d.1.2 - d.1.1) (r - d.1.1) =
        (d.1.2 1 - d.1.1 1) * (s d.1.1 r * (d.1.1 0 - r 0)) -
          (d.1.2 0 - d.1.1 0) * (s d.1.1 r * (d.1.1 1 - r 1)) := by
      intro r; simp only [det2, PiLp.sub_apply]; ring
    rw [Finset.sum_congr rfl fun r _ => e r, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, e0, e1]
    ring
  have hle : ∀ r ∈ A, s d.1.1 r * det2 (d.1.2 - d.1.1) (r - d.1.1) ≤ 0 := by
    intro r hr
    by_cases hs : s d.1.1 r = 0
    · simp [hs]
    by_cases hne : r = d.1.2
    · rw [hne, H1Planar.det2_self, mul_zero]
    · exact mul_nonpos_of_nonneg_of_nonpos (h0 _ _).1 (key r hr ((h1 _ hpA r hr).mp hs).1 hne).le
  have hz := (Finset.sum_eq_zero_iff_of_nonpos hle).mp hdet
  have honly : ∀ r ∈ A, r ≠ d.1.2 → s d.1.1 r = 0 := by
    intro r hr hne
    by_contra hs
    rcases mul_eq_zero.mp (hz r hr) with h' | h'
    · exact hs h'
    · exact (key r hr ((h1 _ hpA r hr).mp hs).1 hne).ne h'
  have h3 := h2 _ hpI
  rw [Finset.sum_eq_single_of_mem _ hqA fun r hr hne => by rw [honly r hr hne, zero_smul]] at h3
  rcases smul_eq_zero.mp h3 with h' | h'
  · exact (h1 _ hpA _ hqA).mpr ⟨hpq, Or.inl hd⟩ h'
  · exact ne_dart d (sub_eq_zero.mp h')
private theorem A3_horni_V (hsep : Sep C) {O : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V hsep O)
    (d : {z // z ∈ contactDarts C}) (hd : d.1.1 ∈ V)
    (hσ : CombMap.sigma (mapa C hsep) d ∉ O) : uh hsep d < π := by
  classical
  have hNC := H1Planar.contactDarts_nonCrossing hsep
  rw [← hO.2.1] at hd
  obtain ⟨x, hxO, hx⟩ := Finset.mem_image.mp hd
  have hx : x.1.1 = d.1.1 := hx
  have hl := (hO.2.2 x hxO).2
  let e := CombMap.sigma (mapa C hsep) d
  have he : e.1.1 = d.1.1 := CombMap.sigma_fst _ d
  have hex : e ≠ x := fun h => hσ (show e ∈ O by rw [h]; exact hxO)
  have gap : ∀ y : {z // z ∈ contactDarts C}, y.1.1 = d.1.1 → y ≠ x → dartGap x.1 y.1 < π := by
    intro y hy hyx
    refine (dartGap_lt_pi_iff_det x.1 y.1 (ne_dart x) (ne_dart y)).mpr ?_
    rw [hy, ← hx]
    refine hl _ (H1Planar.mem_contactDarts.mp y.2).2.1 ?_ fun h => hyx ?_
    · rw [hx, ← hy]; exact (ne_dart y).symm
    · exact Subtype.ext (Prod.ext (hy.trans hx.symm) h)
  change dartGap d.1 e.1 < π
  by_cases hdx : d = x
  · rw [hdx]; exact gap e he hex
  have g1 := gap d rfl hdx
  have g2 := gap e he hex
  have g3 : dartGap d.1 e.1 ≤ dartGap d.1 x.1 :=
    H1Planar.NonCrossing.sigma_minimizes_dartGap hNC d x hx
  have b1 := dartGap_bounds x.1 d.1
  have b2 := dartGap_bounds x.1 e.1
  have m1 := dartArg_mem x.1
  have m2 := dartArg_mem d.1
  have m3 := dartArg_mem e.1
  unfold dartGap at *
  split_ifs at * <;> linarith [m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, b1.1, b1.2, b2.1, b2.2]
private theorem A3 (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {O : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O)
    (d : {z // z ∈ contactDarts C}) (hσ : CombMap.sigma (mapa C h.sepC) d ∉ O) :
    π / 3 < uh h.sepC d ∧ uh h.sepC d ≤ π := by
  refine ⟨A3_dolni h.sepC htri d, ?_⟩
  by_cases hd : d.1.1 ∈ V
  · exact (A3_horni_V h.sepC hO d hd hσ).le
  · exact A3_horni_I h d hd
end Most
end
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
open private orbitOf orbitsOf orbitCount CombMap CombMap.phi CombMap.alpha GraphConnected NonCrossing
  NonCrossing.toCombMap contactDarts dartArg dartGap dartGap_bounds
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (rim_cycle_V)
namespace Most
variable {A V I C : Finset ℝ²}
private theorem phi_ve_stene (hsep : Sep C) {f : Finset {z // z ∈ contactDarts C}}
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep))) {d : {z // z ∈ contactDarts C}} (hd : d ∈ f) :
    CombMap.phi (mapa C hsep) d ∈ f := by
  obtain ⟨x, rfl⟩ := (H1Planar.mem_orbitsOf_iff _).mp hf
  rw [H1Planar.mem_orbitOf_iff] at hd ⊢
  exact hd.trans ⟨1, by simp⟩
private theorem notMem_O (hsep : Sep C) {f O : Finset {z // z ∈ contactDarts C}}
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep))) (hO : O ∈ orbitsOf (CombMap.phi (mapa C hsep)))
    (hne : f ≠ O) {d : {z // z ∈ contactDarts C}} (hd : d ∈ f) : d ∉ O := by
  intro hdO
  obtain ⟨x, rfl⟩ := (H1Planar.mem_orbitsOf_iff _).mp hf
  obtain ⟨y, rfl⟩ := (H1Planar.mem_orbitsOf_iff _).mp hO
  rw [H1Planar.mem_orbitOf_iff] at hd hdO
  exact hne ((H1Planar.orbitOf_eq_iff _).mpr (hd.trans hdO.symm))
private theorem A3_roh (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {O f : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O)
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hne : f ≠ O)
    {d : {z // z ∈ contactDarts C}} (hd : d ∈ f) :
    π / 3 < uh h.sepC (CombMap.alpha (mapa C h.sepC) d) ∧
      uh h.sepC (CombMap.alpha (mapa C h.sepC) d) ≤ π :=
  A3 h htri hO _ (notMem_O h.sepC hf hO.1 hne (phi_ve_stene h.sepC hf hd))
private theorem A5_ctyri (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {f : Finset {z // z ∈ contactDarts C}} (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) :
    4 ≤ f.card := by
  have h3 := (rim_cycle_V A V h.hV h.sep h.two_le h.ne h.deg).1
  have hc := h.card_C
  exact H1Planar.contact_face_card_ge_four (mapa C h.sepC) (by omega) h.connected htri hf
end Most
end
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
open private orbitOf orbitsOf orbitCount CombMap CombMap.phi CombMap.alpha GraphConnected NonCrossing
  NonCrossing.toCombMap contactDarts dartArg dartGap dartGap_bounds det2
  CombMap.cornerIndex CombMap.faceTurn CombMap.cornerExcess CombMap.sum_cornerExcess
  NonCrossing.cornerExcess_eq_gap
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (rim_cycle_V)
namespace Most
variable {A V I C : Finset ℝ²}
private theorem phi_fst (hsep : Sep C) (d : {z // z ∈ contactDarts C}) :
    (CombMap.phi (mapa C hsep) d).1.1 = d.1.2 :=
  CombMap.sigma_fst (mapa C hsep) (CombMap.alpha (mapa C hsep) d)
private theorem Vnejsi.inj (hsep : Sep C) {O : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V hsep O)
    {d e : {z // z ∈ contactDarts C}} (hd : d ∈ O) (he : e ∈ O) (h : d.1.1 = e.1.1) : d = e := by
  classical
  have hc : (O.image fun d => d.1.1).card = O.card := by rw [hO.2.1, hO.card]
  exact Finset.card_image_iff.mp hc hd he h
private theorem excess (hsep : Sep C) (d : {z // z ∈ contactDarts C}) :
    CombMap.cornerExcess (mapa C hsep) d = uh hsep (CombMap.alpha (mapa C hsep) d) - π :=
  NonCrossing.cornerExcess_eq_gap (H1Planar.contactDarts_nonCrossing hsep) d
private theorem soucet_stran (hsep : Sep C) {f : Finset {z // z ∈ contactDarts C}}
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep))) (i : Fin 2) :
    ∑ d ∈ f, (d.1.2 i - d.1.1 i) = 0 := by
  have h : ∑ d ∈ f, (CombMap.phi (mapa C hsep) d).1.1 i = ∑ d ∈ f, d.1.1 i := by
    refine Finset.sum_equiv (CombMap.phi (mapa C hsep)) (fun d => ?_) fun _ _ => rfl
    obtain ⟨x, rfl⟩ := (H1Planar.mem_orbitsOf_iff _).mp hf
    simp only [H1Planar.mem_orbitOf_iff]
    exact Equiv.Perm.sameCycle_apply_right.symm
  rw [Finset.sum_sub_distrib, sub_eq_zero, ← h]
  exact Finset.sum_congr rfl fun d _ => by rw [phi_fst]
private theorem primy_roh (hsep : Sep C) (d : {z // z ∈ contactDarts C})
    (h : uh hsep (CombMap.alpha (mapa C hsep) d) = π) (i : Fin 2) :
    let e := CombMap.phi (mapa C hsep) d
    e.1.2 i - e.1.1 i = d.1.2 i - d.1.1 i := by
  intro e
  have he : e.1.1 = d.1.2 := phi_fst hsep d
  have h1 := (H1Planar.mem_contactDarts.mp d.2).2.2
  have h2 := (H1Planar.mem_contactDarts.mp e.2).2.2
  rw [he] at h2 ⊢
  have h1' := (dist_comm _ _).trans h1
  have hu : uh hsep (CombMap.alpha (mapa C hsep) d) = dartGap (d.1.2, d.1.1) (d.1.2, e.1.2) := by
    change dartGap (d.1.2, d.1.1) e.1 = _
    rw [← dart_rep he]
  obtain ⟨c0, s0⟩ := souradnice h1'
  obtain ⟨c1, s1⟩ := souradnice h2
  rw [hu] at h
  have hc := (cos_gap (d.1.2, d.1.1) (d.1.2, e.1.2)).1
  have hs := (cos_gap (d.1.2, d.1.1) (d.1.2, e.1.2)).2
  rw [h, cos_pi, cos_sub] at hc
  rw [h, sin_pi, sin_sub] at hs
  have n0 := sin_sq_add_cos_sq (dartArg (d.1.2, d.1.1))
  have n1 := sin_sq_add_cos_sq (dartArg (d.1.2, e.1.2))
  rw [← c0, ← s0] at n0 hc hs
  rw [← c1, ← s1] at n1 hc hs
  fin_cases i
  · change e.1.2 0 - d.1.2 0 = d.1.2 0 - d.1.1 0
    linear_combination (-(d.1.1 0 - d.1.2 0)) * hc + (d.1.1 1 - d.1.2 1) * hs +
      (e.1.2 0 - d.1.2 0) * n0 * (-1)
  · change e.1.2 1 - d.1.2 1 = d.1.2 1 - d.1.1 1
    linear_combination (-(d.1.1 1 - d.1.2 1)) * hc - (d.1.1 0 - d.1.2 0) * hs +
      (e.1.2 1 - d.1.2 1) * n0 * (-1)
private theorem turn_vnitrni (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {O f : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O)
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hne : f ≠ O) :
    CombMap.faceTurn (mapa C h.sepC) f ≤ -1 := by
  have hs := CombMap.sum_cornerExcess (mapa C h.sepC) hf
  have hle : ∀ d ∈ f, CombMap.cornerExcess (mapa C h.sepC) d ≤ 0 := fun d hd => by
    rw [excess]; linarith [(A3_roh h htri hO hf hne hd).2]
  have h0 := Finset.sum_nonpos hle
  rw [hs] at h0
  have ht : CombMap.faceTurn (mapa C h.sepC) f ≤ 0 := by
    by_contra! hc
    have : (0 : ℝ) < CombMap.faceTurn (mapa C h.sepC) f := by exact_mod_cast hc
    nlinarith [pi_pos]
  rcases ht.lt_or_eq with ht | ht
  · omega
  exfalso
  rw [ht, Int.cast_zero, mul_zero] at hs
  have hz := (Finset.sum_eq_zero_iff_of_nonpos hle).mp hs
  obtain ⟨x, rfl⟩ := (H1Planar.mem_orbitsOf_iff _).mp hf
  let φ := CombMap.phi (mapa C h.sepC)
  have hconst : ∀ i : Fin 2, ∀ n : ℕ, ((φ ^ n) x).1.2 i - ((φ ^ n) x).1.1 i = x.1.2 i - x.1.1 i := by
    intro i n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ← ih]
      refine primy_roh h.sepC _ ?_ i
      have := hz ((φ ^ n) x) ((H1Planar.mem_orbitOf_iff _).mpr ⟨n, by simp [φ]⟩)
      rw [excess] at this
      linarith
  have hx : ∀ i : Fin 2, x.1.2 i = x.1.1 i := by
    intro i
    have h1 := soucet_stran h.sepC hf i
    have h2 : ∀ d ∈ orbitOf (CombMap.phi (mapa C h.sepC)) x,
        d.1.2 i - d.1.1 i = x.1.2 i - x.1.1 i := by
      intro d hd
      obtain ⟨n, rfl⟩ := ((H1Planar.mem_orbitOf_iff _).mp hd).exists_nat_pow_eq
      exact hconst i n
    rw [Finset.sum_congr rfl h2] at h1
    rw [Finset.sum_const, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · have := A5_ctyri h htri hf; omega
    · linarith
  exact ne_dart x (by ext i; exact (hx i).symm)
private theorem turn_vnejsi (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {O : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O) :
    CombMap.faceTurn (mapa C h.sepC) O ≤ 1 := by
  classical
  let M := mapa C h.sepC
  let ix := CombMap.cornerIndex M
  have key : ∀ d ∈ O, ix d ≤ 1 ∧ (1 ≤ ix d → 0 < dartArg d.1 ∧ 0 ≤ d.1.2 1 - d.1.1 1 ∧
      (CombMap.phi M d).1.2 1 - d.1.2 1 < 0 ∧
      ∀ x ∈ C, x ≠ d.1.2 → x ≠ d.1.1 → x 1 < d.1.2 1) := by
    intro d hd
    have hdef : ix d = (if dartArg (CombMap.phi M d).1 ≤ dartArg (CombMap.alpha M d).1 then 1 else 0) +
      (if 0 < dartArg d.1 then 1 else 0) - 1 := rfl
    refine ⟨by rw [hdef]; split_ifs <;> norm_num, fun h1 => ?_⟩
    let e := CombMap.phi M d
    have heO : e ∈ O := phi_ve_stene h.sepC hO.1 hd
    have he : e.1.1 = d.1.2 := CombMap.sigma_fst M (CombMap.alpha M d)
    have hix : ix d = 1 := le_antisymm (by rw [hdef]; split_ifs <;> norm_num) h1
    have hd0 : 0 < dartArg d.1 := by
      by_contra hc
      rw [hdef, if_neg hc] at hix
      split_ifs at hix <;> norm_num at hix
    have m1 := dartArg_mem d.1
    have m2 := dartArg_mem e.1
    have hle : uh h.sepC (CombMap.alpha M d) ≤ 2 * π := (dartGap_bounds _ _).2
    have hex := excess h.sepC d
    have hex2 : CombMap.cornerExcess M d = 2 * π * (ix d : ℝ) + (dartArg e.1 - dartArg d.1) := rfl
    rw [hix, Int.cast_one, mul_one] at hex2
    have n1 := (H1Planar.mem_contactDarts.mp d.2).2.2
    have n2 := (H1Planar.mem_contactDarts.mp e.2).2.2
    rw [he] at n2
    have s1 := (souradnice n1).2
    have s2 := (souradnice n2).2
    rw [← dart_rep he] at s2
    have hltπ : uh h.sepC (CombMap.alpha M d) < 2 * π := by
      refine lt_of_le_of_ne hle fun hh => ?_
      have ha : dartArg e.1 = dartArg (CombMap.alpha M d).1 := by
        have hh : dartGap (CombMap.alpha M d).1 e.1 = 2 * π := hh
        have m3 := dartArg_mem (CombMap.alpha M d).1
        unfold dartGap at hh
        split_ifs at hh <;> linarith [m2.1, m2.2, m3.1, m3.2]
      have hee : e = CombMap.alpha M d := by
        have hNC := H1Planar.contactDarts_nonCrossing h.sepC
        have q1 : (d.1.2, e.1.2) ∈ contactDarts C := by rw [← dart_rep he]; exact e.2
        have := H1Planar.NonCrossing.dartArg_inj hNC q1 (show (d.1.2, d.1.1) ∈ contactDarts C from (CombMap.alpha M d).2)
          (by rw [← dart_rep he]; exact ha)
        exact Subtype.ext (Prod.ext he this)
      have h4 := A5_ctyri h htri hO.1
      have h3 : 2 < V.card := by rw [← hO.card]; omega
      obtain ⟨x, hxV, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (lt_of_le_of_lt (Finset.card_le_two (a := d.1.1) (b := d.1.2)) h3)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      have p1 := (hO.2.2 d hd).2 x (h.VC x hxV) hx.1 hx.2
      have p2 := (hO.2.2 e heO).2 x (h.VC x hxV) (by rw [he]; exact hx.2) (by rw [hee]; exact hx.1)
      rw [hee] at p2
      change 0 < det2 (d.1.1 - d.1.2) (x - d.1.2) at p2
      simp only [det2, PiLp.sub_apply] at p1 p2
      linarith
    have harg : dartArg e.1 < dartArg d.1 - π := by linarith
    have y1 : 0 ≤ d.1.2 1 - d.1.1 1 := by
      rw [s1]; exact sin_nonneg_of_nonneg_of_le_pi hd0.le m1.2
    have y2 : e.1.2 1 - d.1.2 1 < 0 := by
      rw [s2]; exact sin_neg_of_neg_of_neg_pi_lt (by linarith) m2.1
    refine ⟨hd0, y1, y2, fun x hx hx2 hx1 => ?_⟩
    by_cases hxe : x = e.1.2
    · rw [hxe]; linarith
    have p1 := (hO.2.2 d hd).2 x hx hx1 hx2
    have p2 := (hO.2.2 e heO).2 x hx (by rw [he]; exact hx2) hxe
    have p3 := (hO.2.2 d hd).2 e.1.2 (H1Planar.mem_contactDarts.mp e.2).2.1
      (fun hh => by
        have t := (hO.2.2 e heO).2 x hx (by rw [he]; exact hx2) hxe
        rw [hh, he] at t
        simp only [det2, PiLp.sub_apply] at t p1
        linarith)
      (fun hh => by rw [hh, dist_self] at n2; exact zero_ne_one n2)
    rw [he] at p2
    simp only [det2, PiLp.sub_apply] at p1 p2 p3
    generalize d.1.1 0 = a0 at *; generalize d.1.1 1 = a1 at *
    generalize d.1.2 0 = b0 at *; generalize d.1.2 1 = b1 at *
    generalize e.1.2 0 = c0 at *; generalize e.1.2 1 = c1 at *
    generalize x 0 = x0 at *; generalize x 1 = x1 at *
    by_contra! hxy
    have id : ((b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0)) * (x1 - b1) =
        -((c0 - b0) * (x1 - b1) - (c1 - b1) * (x0 - b0)) * (b1 - a1) +
        ((b0 - a0) * (x1 - a1) - (b1 - a1) * (x0 - a0)) * (c1 - b1) := by ring
    have := mul_nonneg p3.le (sub_nonneg.mpr hxy)
    have t1 := mul_nonneg p2.le y1
    have t2 := mul_pos_of_neg_of_neg (neg_neg_of_pos p1) y2
    linarith
  have hone : (O.filter fun d => 1 ≤ ix d).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun d hd e he => ?_
    obtain ⟨hdO, hd⟩ := Finset.mem_filter.mp hd
    obtain ⟨heO, he⟩ := Finset.mem_filter.mp he
    obtain ⟨ad, yd, -, ld⟩ := (key d hdO).2 hd
    obtain ⟨ae, ye, -, le⟩ := (key e heO).2 he
    have cd := (H1Planar.mem_contactDarts.mp d.2).2.1
    have ce := (H1Planar.mem_contactDarts.mp e.2).2.1
    by_cases hp : d.1.2 = e.1.2
    · refine (CombMap.phi M).injective (hO.inj h.sepC (phi_ve_stene h.sepC hO.1 hdO) (phi_ve_stene h.sepC hO.1 heO) ?_)
      exact (CombMap.sigma_fst M (CombMap.alpha M d)).trans
        (hp.trans (CombMap.sigma_fst M (CombMap.alpha M e)).symm)
    exfalso
    have q1 : e.1.2 = d.1.1 := by
      by_contra hc
      have := ld _ ce (Ne.symm hp) hc
      by_cases hc' : d.1.2 = e.1.1
      · rw [← hc'] at ye; linarith
      · linarith [le _ cd hp hc']
    have q2 : d.1.2 = e.1.1 := by
      by_contra hc
      have := le _ cd hp hc
      rw [q1] at this; linarith
    rw [q1, ← q2] at ye
    have z : ∀ x : {z // z ∈ contactDarts C}, 0 < dartArg x.1 → x.1.2 1 - x.1.1 1 = 0 →
        x.1.2 0 - x.1.1 0 = -1 := by
      intro x hx hx0
      obtain ⟨c, s⟩ := souradnice (H1Planar.mem_contactDarts.mp x.2).2.2
      have m := dartArg_mem x.1
      rw [hx0] at s
      have : dartArg x.1 = π := by
        refine le_antisymm m.2 (not_lt.mp fun hlt => ?_)
        exact (sin_pos_of_pos_of_lt_pi hx hlt).ne s
      rw [c]
      change cos (dartArg x.1) = -1
      rw [this, cos_pi]
    have z1 := z d ad (by linarith)
    have z2 := z e ae (by rw [q1, ← q2]; linarith)
    rw [q1, ← q2] at z2
    linarith
  calc CombMap.faceTurn M O = ∑ d ∈ O, ix d := rfl
    _ ≤ ∑ d ∈ O, (if 1 ≤ ix d then 1 else 0) := Finset.sum_le_sum fun d hd => by
        have := (key d hd).1
        split_ifs <;> omega
    _ = ((O.filter fun d => 1 ≤ ix d).card : ℤ) := by rw [Finset.sum_ite]; simp
    _ ≤ 1 := by exact_mod_cast hone
private theorem B6i (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {O f : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O)
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hne : f ≠ O) :
    ∑ d ∈ f, (π - uh h.sepC (CombMap.alpha (mapa C h.sepC) d)) = 2 * π := by
  classical
  let M := mapa C h.sepC
  have h3 := (rim_cycle_V A V h.hV h.sep h.two_le h.ne h.deg).1
  have hc := h.card_C
  have hEu := H1Planar.contact_euler_input C h.sepC (by omega) h.connected
  dsimp only at hEu
  have hT := H1Planar.NonCrossing.sum_faceTurn (H1Planar.contactDarts_nonCrossing h.sepC)
    (by omega) h.connected
  dsimp only at hT
  change 2 * C.card + 2 * orbitCount (CombMap.phi M) = _ at hEu
  change 2 * (∑ g ∈ orbitsOf (CombMap.phi M), CombMap.faceTurn M g) = _ at hT
  have hO1 : O ∈ orbitsOf (CombMap.phi M) := hO.1
  rw [H1Planar.orbitCount_eq_card_orbitsOf, ← Finset.card_erase_add_one hO1] at hEu
  rw [← Finset.sum_erase_add _ _ hO1] at hT
  have hin : ∀ g ∈ (orbitsOf (CombMap.phi M)).erase O, CombMap.faceTurn M g + 1 ≤ 0 := fun g hg => by
    have := turn_vnitrni h htri hO (Finset.mem_of_mem_erase hg) (Finset.ne_of_mem_erase hg)
    change CombMap.faceTurn M g ≤ -1 at this
    omega
  have hout : CombMap.faceTurn M O ≤ 1 := turn_vnejsi h htri hO
  have hsum : ∑ g ∈ (orbitsOf (CombMap.phi M)).erase O, (CombMap.faceTurn M g + 1) = 0 := by
    refine le_antisymm (Finset.sum_nonpos hin) ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    omega
  have h1 := (Finset.sum_eq_zero_iff_of_nonpos hin).mp hsum f (Finset.mem_erase.mpr ⟨hne, hf⟩)
  have h2 := CombMap.sum_cornerExcess M hf
  rw [show CombMap.faceTurn M f = -1 by omega] at h2
  rw [Finset.sum_congr rfl fun d _ => excess h.sepC d] at h2
  push_cast at h2
  rw [Finset.sum_sub_distrib] at h2 ⊢
  linarith
end Most
end
section
open EuclideanGeometry
open scoped InnerProductSpace
private structure IsStar {ι : Type*} [Fintype ι] (d : ι → ℝ²) : Prop where
  unit : ∀ i, ‖d i‖ = 1
  sum : ∑ i, d i = 0
  card : 5 ≤ Fintype.card ι
  gap : ∀ u : ℝ², ‖u‖ = 1 → ∃ i, 1 / 2 ≤ ⟪d i, u⟫_ℝ
end
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha contactDarts dartArg dartGap det2
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Most
variable {A V I C : Finset ℝ²}
private theorem cyklus (hsep : Sep C) {f : Finset {z // z ∈ contactDarts C}}
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep))) :
    (CombMap.phi (mapa C hsep)).IsCycleOn (f : Set {z // z ∈ contactDarts C}) := by
  obtain ⟨x, rfl⟩ := (H1Planar.mem_orbitsOf_iff _).mp hf
  refine ⟨(CombMap.phi (mapa C hsep)).bijOn fun y => ?_, fun y hy z hz => ?_⟩
  · simp only [Finset.mem_coe, H1Planar.mem_orbitOf_iff]
    exact Equiv.Perm.sameCycle_apply_right
  · rw [Finset.mem_coe, H1Planar.mem_orbitOf_iff] at hy hz
    exact hy.symm.trans hz
private theorem soucet_cyklu {α : Type*} [DecidableEq α] {ψ : Equiv.Perm α} {f : Finset α}
    (h : ψ.IsCycleOn (f : Set α)) {a : α} (ha : a ∈ f) (g : α → ℝ) :
    ∑ k ∈ Finset.range f.card, g ((ψ ^ k) a) = ∑ x ∈ f, g x := by
  refine Finset.sum_nbij (fun k => (ψ ^ k) a) (fun k _ => ?_) (fun i hi j hj hij => ?_)
    (fun x hx => ?_) fun _ _ => rfl
  · exact (h.1.perm_pow k).mapsTo ha
  · have := (h.pow_apply_eq_pow_apply ha).mp hij
    exact Nat.ModEq.eq_of_lt_of_lt this (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  · obtain ⟨n, hn, hx⟩ := h.exists_pow_eq ha hx
    exact ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr hn), hx⟩
private theorem smer (hsep : Sep C) (d : {z // z ∈ contactDarts C}) (t : ℝ)
    (hc : cos t = -((CombMap.phi (mapa C hsep) d).1.2 1 - (CombMap.phi (mapa C hsep) d).1.1 1))
    (hs : sin t = (CombMap.phi (mapa C hsep) d).1.2 0 - (CombMap.phi (mapa C hsep) d).1.1 0) :
    cos (t + (π - uh hsep (CombMap.alpha (mapa C hsep) d))) = -(d.1.2 1 - d.1.1 1) ∧
      sin (t + (π - uh hsep (CombMap.alpha (mapa C hsep) d))) = d.1.2 0 - d.1.1 0 := by
  let e := CombMap.phi (mapa C hsep) d
  have he : e.1.1 = d.1.2 := phi_fst hsep d
  have h1 := (H1Planar.mem_contactDarts.mp d.2).2.2
  have h2 := (H1Planar.mem_contactDarts.mp e.2).2.2
  rw [he] at h2
  have h1' := (dist_comm _ _).trans h1
  have hu : uh hsep (CombMap.alpha (mapa C hsep) d) = dartGap (d.1.2, d.1.1) (d.1.2, e.1.2) := by
    change dartGap (d.1.2, d.1.1) e.1 = _
    rw [← dart_rep he]
  change cos t = -(e.1.2 1 - e.1.1 1) at hc
  change sin t = e.1.2 0 - e.1.1 0 at hs
  rw [he] at hc hs
  obtain ⟨c0, s0⟩ := souradnice h1'
  obtain ⟨c1, s1⟩ := souradnice h2
  have gc := (cos_gap (d.1.2, d.1.1) (d.1.2, e.1.2)).1
  have gs := (cos_gap (d.1.2, d.1.1) (d.1.2, e.1.2)).2
  rw [cos_sub] at gc
  rw [sin_sub] at gs
  have n1 := sin_sq_add_cos_sq (dartArg (d.1.2, e.1.2))
  rw [← hu] at gc gs
  rw [cos_add, sin_add, cos_pi_sub, sin_pi_sub, gc, gs, hc, hs]
  rw [← c0, ← s0, ← c1, ← s1]
  rw [← c1, ← s1] at n1
  constructor
  · linear_combination (d.1.1 1 - d.1.2 1) * n1
  · linear_combination (-(d.1.1 0 - d.1.2 0)) * n1
private theorem A6_od (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {O f : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O)
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hne : f ≠ O)
    {d : {z // z ∈ contactDarts C}} (hd : d ∈ f) :
    ∃ (e : ℕ → {z // z ∈ contactDarts C}) (θ : ℕ → ℝ),
      e 0 = d ∧ ((∀ n, e n ∈ f) ∧ e f.card = e 0) ∧ Set.InjOn e (Finset.range f.card) ∧ (∀ x ∈ f, ∃ n < f.card, e n = x) ∧
      (∀ n, CombMap.phi (mapa C h.sepC) (e (n + 1)) = e n) ∧
      (∀ n, cos (θ n) = -((e n).1.2 1 - (e n).1.1 1) ∧ sin (θ n) = (e n).1.2 0 - (e n).1.1 0) ∧
      (∀ n, θ n ≤ θ (n + 1) ∧ θ (n + 1) - θ n < 2 * π / 3) ∧
      θ f.card = θ 0 + 2 * π ∧
      ∑ n ∈ Finset.range f.card, cos (θ n) = 0 ∧ ∑ n ∈ Finset.range f.card, sin (θ n) = 0 := by
  classical
  let φ := CombMap.phi (mapa C h.sepC)
  have hcyc : (φ⁻¹).IsCycleOn (f : Set {z // z ∈ contactDarts C}) := (cyklus h.sepC hf).inv
  let e : ℕ → {z // z ∈ contactDarts C} := fun n => (φ⁻¹ ^ n) d
  let g : {z // z ∈ contactDarts C} → ℝ := fun x =>
    π - uh h.sepC (CombMap.alpha (mapa C h.sepC) x)
  let θ : ℕ → ℝ := fun n => dartArg d.1 + π / 2 + ∑ k ∈ Finset.range n, g (e (k + 1))
  have hef : ∀ n, e n ∈ f := fun n => (hcyc.1.perm_pow n).mapsTo hd
  have hφ : ∀ n, φ (e (n + 1)) = e n := by
    intro n
    change φ ((φ⁻¹ ^ (n + 1)) d) = _
    rw [pow_succ', Equiv.Perm.mul_apply]; exact Equiv.apply_symm_apply φ _
  have hθ : ∀ n, θ (n + 1) = θ n + g (e (n + 1)) := fun n => by
    change _ + ∑ k ∈ Finset.range (n + 1), _ = _
    rw [Finset.sum_range_succ, ← add_assoc]
  have hdir : ∀ n, cos (θ n) = -((e n).1.2 1 - (e n).1.1 1) ∧ sin (θ n) = (e n).1.2 0 - (e n).1.1 0 := by
    intro n
    induction n with
    | zero =>
      obtain ⟨c, s⟩ := souradnice (H1Planar.mem_contactDarts.mp d.2).2.2
      change cos (dartArg d.1 + π / 2 + ∑ k ∈ Finset.range 0, _) = -(d.1.2 1 - d.1.1 1) ∧
        sin (dartArg d.1 + π / 2 + ∑ k ∈ Finset.range 0, _) = d.1.2 0 - d.1.1 0
      rw [Finset.sum_range_zero, add_zero, cos_add_pi_div_two, sin_add_pi_div_two, c, s]
      exact ⟨rfl, rfl⟩
    | succ n ih =>
      rw [hθ]
      refine smer h.sepC (e (n + 1)) (θ n) ?_ ?_
      · rw [show CombMap.phi (mapa C h.sepC) (e (n + 1)) = e n from hφ n]; exact ih.1
      · rw [show CombMap.phi (mapa C h.sepC) (e (n + 1)) = e n from hφ n]; exact ih.2
  refine ⟨e, θ, rfl, ⟨hef, hcyc.pow_card_apply hd⟩, ?_, ?_, hφ, hdir, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    exact Nat.ModEq.eq_of_lt_of_lt ((hcyc.pow_apply_eq_pow_apply hd).mp hij)
      (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  · intro x hx
    exact hcyc.exists_pow_eq hd hx
  · intro n
    have := A3_roh h htri hO hf hne (hef (n + 1))
    have hg : θ (n + 1) = θ n + (π - uh h.sepC (CombMap.alpha (mapa C h.sepC) (e (n + 1)))) := hθ n
    constructor <;> linarith [this.1, this.2]
  · have h1 := soucet_cyklu hcyc (hef 1) g
    have h2 : ∑ x ∈ f, g x = 2 * π := B6i h htri hO hf hne
    have h3 : ∀ k, (φ⁻¹ ^ k) (e 1) = e (k + 1) := fun k => by
      change (φ⁻¹ ^ k) ((φ⁻¹ ^ 1) d) = (φ⁻¹ ^ (k + 1)) d
      rw [pow_add, Equiv.Perm.mul_apply]
    simp only [h3] at h1
    change dartArg d.1 + π / 2 + ∑ k ∈ Finset.range f.card, g (e (k + 1)) =
      dartArg d.1 + π / 2 + ∑ k ∈ Finset.range 0, g (e (k + 1)) + 2 * π
    rw [h1, h2, Finset.sum_range_zero, add_zero]
  · rw [Finset.sum_congr rfl fun n _ => (hdir n).1, Finset.sum_neg_distrib, neg_eq_zero]
    exact (soucet_cyklu hcyc hd fun x => x.1.2 1 - x.1.1 1).trans (soucet_stran h.sepC hf 1)
  · rw [Finset.sum_congr rfl fun n _ => (hdir n).2]
    exact (soucet_cyklu hcyc hd fun x => x.1.2 0 - x.1.1 0).trans (soucet_stran h.sepC hf 0)
private theorem A6 (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {O f : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O)
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hne : f ≠ O) :
    ∃ (e : ℕ → {z // z ∈ contactDarts C}) (θ : ℕ → ℝ),
      (∀ n, e n ∈ f) ∧ Set.InjOn e (Finset.range f.card) ∧ (∀ x ∈ f, ∃ n < f.card, e n = x) ∧
      (∀ n, cos (θ n) = -((e n).1.2 1 - (e n).1.1 1) ∧ sin (θ n) = (e n).1.2 0 - (e n).1.1 0) ∧
      (∀ n, θ n ≤ θ (n + 1) ∧ θ (n + 1) - θ n < 2 * π / 3) ∧
      θ f.card = θ 0 + 2 * π ∧
      ∑ n ∈ Finset.range f.card, cos (θ n) = 0 ∧ ∑ n ∈ Finset.range f.card, sin (θ n) = 0 := by
  obtain ⟨d, hd⟩ : f.Nonempty := Finset.card_pos.mp (by have := A5_ctyri h htri hf; omega)
  obtain ⟨e, θ, -, h1, h2, h3, -, h4⟩ := A6_od h htri hO hf hne hd
  exact ⟨e, θ, h1.1, h2, h3, h4⟩
private theorem A6_hvezda (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {O f : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O)
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hne : f ≠ O) (h5 : 5 ≤ f.card) :
    IsStar (fun d : f => (!₂[-(d.1.1.2 1 - d.1.1.1 1), d.1.1.2 0 - d.1.1.1 0] : ℝ²)) := by
  obtain ⟨e, θ, h1, -, -, h4, hstep, h6, -, -⟩ := A6 h htri hO hf hne
  refine ⟨fun d => ?_, ?_, by simpa using h5, fun u hu => ?_⟩
  · have := (H1Planar.mem_contactDarts.mp d.1.2).2.2
    obtain ⟨c, s⟩ := souradnice this
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    change (-(d.1.1.2 1 - d.1.1.1 1)) ^ 2 + (d.1.1.2 0 - d.1.1.1 0) ^ 2 = 1
    rw [c, s, neg_sq]; exact sin_sq_add_cos_sq _
  · rw [Finset.sum_coe_sort f (fun d => (!₂[-(d.1.2 1 - d.1.1 1), d.1.2 0 - d.1.1 0] : ℝ²))]
    have s0 := soucet_stran h.sepC hf 0
    have s1 := soucet_stran h.sepC hf 1
    ext i
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    fin_cases i
    · change ∑ d ∈ f, -(d.1.2 1 - d.1.1 1) = 0
      rw [Finset.sum_neg_distrib, s1, neg_zero]
    · exact s0
  · have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at hu
      simpa using hu
    let z : ℂ := ⟨u 0, u 1⟩
    have hz : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]; linarith
    let t := toIcoMod two_pi_pos (θ 0) z.arg
    have ht := toIcoMod_mem_Ico two_pi_pos (θ 0) z.arg
    have htz : t = z.arg - toIcoDiv two_pi_pos (θ 0) z.arg • (2 * π) := rfl
    have hct : cos t = u 0 := by
      have := Complex.norm_mul_cos_arg z
      rw [hz, one_mul] at this
      rw [htz, zsmul_eq_mul, cos_sub_int_mul_two_pi]; exact this
    have hst : sin t = u 1 := by
      have := Complex.norm_mul_sin_arg z
      rw [hz, one_mul] at this
      rw [htz, zsmul_eq_mul, sin_sub_int_mul_two_pi]; exact this
    have hin : ∀ n, ⟪(!₂[-((e n).1.2 1 - (e n).1.1 1), (e n).1.2 0 - (e n).1.1 0] : ℝ²), u⟫_ℝ =
        cos (θ n - t) := by
      intro n
      rw [cos_sub, (h4 n).1, (h4 n).2, hct, hst]
      simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
    have hex : ∃ n, t < θ n := ⟨f.card, by rw [h6]; exact ht.2⟩
    have hsp := Nat.find_spec hex
    have hmin := fun k => Nat.find_min hex (m := k)
    set N := Nat.find hex
    have hN : N ≠ 0 := by intro h0; rw [h0] at hsp; exact not_lt.mpr ht.1 hsp
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hN
    have hlo : θ n ≤ t := not_lt.mp (hmin n (by omega))
    rw [hn] at hsp
    have hgap := (hstep n).2
    have hthird : ∀ k, |θ k - t| ≤ π / 3 → 1 / 2 ≤ cos (θ k - t) := by
      intro k hk
      rw [← cos_abs, ← cos_pi_div_three]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hk
    rcases le_or_gt (t - θ n) (π / 3) with hc | hc
    · refine ⟨⟨e n, h1 n⟩, ?_⟩
      change 1 / 2 ≤ ⟪(!₂[-((e n).1.2 1 - (e n).1.1 1), (e n).1.2 0 - (e n).1.1 0] : ℝ²), u⟫_ℝ
      rw [hin]
      exact hthird n (abs_le.mpr ⟨by linarith, by linarith [pi_pos]⟩)
    · refine ⟨⟨e (n + 1), h1 _⟩, ?_⟩
      change 1 / 2 ≤ ⟪(!₂[-((e (n + 1)).1.2 1 - (e (n + 1)).1.1 1),
        (e (n + 1)).1.2 0 - (e (n + 1)).1.1 0] : ℝ²), u⟫_ℝ
      rw [hin]
      have hsp : t < θ (n + 1) := hsp
      exact hthird (n + 1) (abs_le.mpr ⟨by linarith [pi_pos], by linarith⟩)
end Most
end
section
namespace VahaW
open Real Finset EuclideanGeometry
open scoped InnerProductSpace
private noncomputable def dir (φ : ℝ) : ℝ² := !₂[cos φ, sin φ]
end VahaW
end
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha contactDarts
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Kostra
open Most
open scoped Classical
private structure Vst (A V I C : Finset ℝ²) (h : Sit A V I C) (O : Finset {z // z ∈ contactDarts C}) : Prop where
  hust : diam (A : Set ℝ²) < √(2 * √3 / π * A.card) - 43 / 1250
  obvod : π * diam (A : Set ℝ²) - 1 < V.card
  tri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1
  ne : I.Nonempty
  vne : Vnejsi V h.sepC O
section Pojmy
variable {C : Finset ℝ²} (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C})
private noncomputable def exc : ℤ := ∑ f ∈ (orbitsOf (CombMap.phi (mapa C hsep))).erase O, ((f.card : ℤ) - 4)
private noncomputable def hvezdy : Finset (Finset {z // z ∈ contactDarts C}) :=
  ((orbitsOf (CombMap.phi (mapa C hsep))).erase O).filter fun f => 5 ≤ f.card
private def telo (f : Finset {z // z ∈ contactDarts C}) : Set ℝ² := convexHull ℝ (f.image fun d => d.1.1 : Finset ℝ²)
private noncomputable def stred (d : {z // z ∈ contactDarts C}) : ℝ² := midpoint ℝ d.1.1 d.1.2
private noncomputable def strany (c : ℝ²) (r : ℝ) : ℕ :=
  (Finset.univ.filter fun d => Konec hsep O d ∧ d ∉ O ∧ dist (stred d) c < r).card
private noncomputable def protne (c : ℝ²) (r : ℝ) : ℕ :=
  (Finset.univ.filter fun d : {z // z ∈ contactDarts C} =>
    Konec hsep O d ∧ d ∉ O ∧ ∃ z ∈ segment ℝ d.1.1 d.1.2, dist z c < r).card
private def zasahne (d : {z // z ∈ contactDarts C}) (c : ℝ²) (r : ℝ) : Prop :=
  ∃ i ≤ pocetK hsep O d, dist (stred ((tau hsep)^[i] d)) c < r
private def nor (d : {z // z ∈ contactDarts C}) : ℝ² := !₂[-(vek d 1), vek d 0]
private def Orientace (c : ℝ²) (r η D Θ : ℝ) : Prop :=
  ((Finset.univ.filter fun d => Konec hsep O d ∧ zasahne hsep O d c r ∧
    ∀ k : ℤ, ⟪nor d, VahaW.dir (Θ + k * (π / 3))⟫_ℝ < cos η).card : ℝ) ≤ 2 * η * D
private def Male (A : Finset ℝ²) (c : ℝ²) (r κ D : ℝ) : Prop :=
  ((A.filter fun x => dist x c < r ∧ ∃ f ∈ hvezdy hsep O, x ∈ telo f).card : ℝ) ≤ 6 * κ ^ 2 * D ^ 2 ∧
  ∀ f ∈ hvezdy hsep O, ∀ x ∈ telo f, ∀ y ∈ telo f, dist x c < r → dist y c < r → dist x y ≤ 151 / 100 * κ * D
end Pojmy
private def Blizko (V : Finset ℝ²) (D δ : ℝ) (c : ℝ²) : Prop := ∀ v ∈ V, |dist v c - D / 2| ≤ δ * D
private theorem Blizko.mono {V : Finset ℝ²} {D δ δ' : ℝ} {c : ℝ²} (h : Blizko V D δ c) (hD : 0 ≤ D)
    (hd : δ ≤ δ') : Blizko V D δ' c :=
  fun v hv => (h v hv).trans (mul_le_mul_of_nonneg_right hd hD)
private def C7 : Prop := ∀ δ : ℝ, 0 < δ → ∃ D₁ : ℝ, ∀ A V I C (h : Sit A V I C) O, Vst A V I C h O →
  D₁ ≤ diam (A : Set ℝ²) → ∃ c, Blizko V (diam (A : Set ℝ²)) δ c
private def D5 : Prop := ∀ ε β₁ z : ℝ, 0 < ε → ε ≤ 1 / 100 → 0 < β₁ → β₁ ≤ 1 / 100 → 0 < z →
  ∃ δ > 0, ∃ D₁ : ℝ, ∀ A V I C (h : Sit A V I C) O, Vst A V I C h O →
  let D := diam (A : Set ℝ²)
  D₁ ≤ D → ∀ c, Blizko V D δ c → exc h.sepC O < 2 * V.card →
  ∃ β, 0 < β ∧ β ≤ ε ^ 3 * β₁ ∧
    (V.card : ℝ) - exc h.sepC O ≤ (480 * ε + z) * D - strany h.sepC O c ((1 / 2 - β) * D) / 5
private def D7 : Prop := ∀ β₁ κ : ℝ, 0 < β₁ → β₁ ≤ 1 / 100 → 0 < κ → κ ≤ 1 / 10 →
  ∀ A V I C (h : Sit A V I C) O, Vst A V I C h O → let D := diam (A : Set ℝ²)
  ∀ c, (protne h.sepC O c ((1 / 2 - β₁) * D) : ℝ) ≤ κ * D →
  (∃ f ∈ hvezdy h.sepC O, ball c ((1 / 2 - β₁ - 52 / 100 * κ ^ 2) * D) ⊆ telo f) ∨
    Male h.sepC O A c ((1 / 2 - β₁) * D) κ D
private def D6 : Prop := ∀ A V I C (h : Sit A V I C) O, Vst A V I C h O → let D := diam (A : Set ℝ²)
  100 ≤ D → ∀ c, ∀ f ∈ hvezdy h.sepC O, ball c ((1 / 2 - 1 / 200) * D) ⊆ telo f →
  (V.card : ℤ) - exc h.sepC O ≤ 4
private def D4 : Prop := ∀ β₁ η κ : ℝ, 0 < β₁ → β₁ ≤ 1 / 100 → 0 < η → η ≤ 1 / 10 → 0 < κ → κ ≤ β₁ * η / 10 ^ 6 →
  ∃ δ > 0, ∃ D₁ : ℝ, ∀ A V I C (h : Sit A V I C) O, Vst A V I C h O → let D := diam (A : Set ℝ²)
  D₁ ≤ D → ∀ c, Blizko V D δ c → (strany h.sepC O c ((1 / 2 - β₁) * D) : ℝ) < κ * D →
  Male h.sepC O A c ((1 / 2 - β₁) * D) κ D → ∃ Θ, Orientace h.sepC O c ((1 / 2 - 2 * β₁) * D) η D Θ
private def D3 : Prop := ∀ (K : ℕ) (β₁ η κ z : ℝ), 0 < K → 0 < β₁ → β₁ ≤ 1 / 10 ^ 6 → 0 < η → η < π / 360 →
  η < π / K → 0 < κ → κ ≤ 1 / 1000 → 0 < z →
  ∃ δ > 0, ∃ D₁ : ℝ, ∀ A V I C (h : Sit A V I C) O, Vst A V I C h O → let D := diam (A : Set ℝ²)
  D₁ ≤ D → ∀ c, Blizko V D δ c → exc h.sepC O < 2 * V.card →
  (strany h.sepC O c ((1 / 2 - β₁) * D) : ℝ) < κ * D → Male h.sepC O A c ((1 / 2 - β₁) * D) κ D →
  ∀ Θ, Orientace h.sepC O c ((1 / 2 - 2 * β₁) * D) η D Θ →
  (V.card : ℝ) + (5 / 100 * π / 30 - (41.8 / K + 21 / 20 *
    (160 * K * β₁ + 6 * K * (7 * √β₁ + 5 * κ) + 2 * η + 2 * κ)) - z) * D ≤ exc h.sepC O
private theorem protne_le {C : Finset ℝ²} (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C}) (c : ℝ²)
    {r s : ℝ} (hrs : r + 1 / 2 ≤ s) : protne hsep O c r ≤ strany hsep O c s := by
  refine Finset.card_le_card fun d hd => ?_
  obtain ⟨-, h1, h2, z, hz, hzc⟩ := Finset.mem_filter.mp hd
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, ?_⟩
  have h3 : dist (stred d) z ≤ 1 / 2 := by
    have hd1 := (H1Planar.mem_contactDarts.mp d.2).2.2
    have hs : segment ℝ d.1.1 d.1.2 ⊆ closedBall (stred d) (1 / 2) := by
      refine (convex_closedBall _ _).segment_subset ?_ ?_
      · rw [mem_closedBall, stred, dist_left_midpoint, hd1]; norm_num
      · rw [mem_closedBall, stred, dist_right_midpoint, hd1]; norm_num
    have := hs hz
    rwa [mem_closedBall, dist_comm] at this
  linarith [dist_triangle (stred d) z c]
private theorem strany_mono {C : Finset ℝ²} (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C}) (c : ℝ²)
    {r s : ℝ} (hrs : r ≤ s) : strany hsep O c r ≤ strany hsep O c s := by
  refine Finset.card_le_card fun d hd => ?_
  obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.mp hd
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3.trans_le hrs⟩
private theorem jadro (h3 : D3) (h4 : D4) (h5 : D5) (h6 : D6) (h7c : C7) (h7 : D7) :
    ∃ D₁ : ℝ, ∀ A V I C (h : Sit A V I C) O, Vst A V I C h O → D₁ ≤ diam (A : Set ℝ²) →
      (V.card : ℤ) - exc h.sepC O ≤ 4 := by
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 22 / 10 ^ 11 := ⟨_, rfl⟩
  obtain ⟨β₁, hβ⟩ : ∃ x : ℝ, x = b ^ 2 := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ x : ℝ, x = 48 / 10 ^ 6 := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ x : ℝ, x = β₁ * η / 10 ^ 6 := ⟨_, rfl⟩
  have hs : √β₁ = b := by rw [hβ, sqrt_sq (by rw [hb]; norm_num)]
  have hβv : β₁ = 484 / 10 ^ 22 := by rw [hβ, hb]; norm_num
  have hκv : κ = 23232 / 10 ^ 34 := by rw [hκ, hβv, hη]; norm_num
  have hpi := pi_gt_d2
  obtain ⟨δ₃, hδ₃, D₃, H3⟩ := h3 64308 β₁ η κ (1 / 1000) (by norm_num) (by rw [hβv]; norm_num)
    (by rw [hβv]; norm_num) (by rw [hη]; norm_num) (by rw [hη]; linarith)
    (by rw [hη, lt_div_iff₀ (by norm_num)]; norm_num; linarith) (by rw [hκv]; norm_num)
    (by rw [hκv]; norm_num) (by norm_num)
  obtain ⟨δ₄, hδ₄, D₄, H4⟩ := h4 β₁ η κ (by rw [hβv]; norm_num) (by rw [hβv]; norm_num)
    (by rw [hη]; norm_num) (by rw [hη]; norm_num) (by rw [hκv]; norm_num) hκ.le
  obtain ⟨δ₅, hδ₅, D₅, H5⟩ := h5 (κ / 4500) β₁ (κ / 100) (by rw [hκv]; norm_num) (by rw [hκv]; norm_num)
    (by rw [hβv]; norm_num) (by rw [hβv]; norm_num) (by rw [hκv]; norm_num)
  obtain ⟨D₀, H0⟩ := h7c (min δ₃ (min δ₄ δ₅)) (lt_min hδ₃ (lt_min hδ₄ hδ₅))
  refine ⟨max (max D₃ D₄) (max (max D₅ D₀) (10 ^ 20)), fun A V I C h O hv hD => ?_⟩
  simp only [max_le_iff] at hD
  obtain ⟨⟨hD3, hD4⟩, ⟨hD5, hD0⟩, hDv⟩ := hD
  obtain ⟨c, hc⟩ := H0 A V I C h O hv hD0
  by_contra hX
  push Not at hX
  set D := diam (A : Set ℝ²) with hDdef
  have hDpos : 0 < D := lt_of_lt_of_le (by norm_num) hDv
  have hXr : (5 : ℝ) ≤ V.card - exc h.sepC O := by exact_mod_cast hX
  have hexc : exc h.sepC O < 2 * V.card := by omega
  obtain ⟨β, hβ0, hβ1, hL⟩ := H5 A V I C h O hv hD5 c
    (hc.mono hDpos.le ((min_le_right _ _).trans (min_le_right _ _))) hexc
  have hκ0 : 0 < κ := by rw [hκv]; norm_num
  have hκD : 0 < κ * D := mul_pos hκ0 hDpos
  have he : (strany h.sepC O c ((1 / 2 - β) * D) : ℝ) < κ * D := by nlinarith
  have hβ2 : β ≤ β₁ / 2 := by
    refine hβ1.trans ?_
    have : (κ / 4500) ^ 3 ≤ 1 / 2 := by rw [hκv]; norm_num
    nlinarith [show 0 < β₁ by rw [hβv]; norm_num]
  have hβD : 1 ≤ β₁ * D := by rw [hβv]; nlinarith
  have he1 : (strany h.sepC O c ((1 / 2 - β₁) * D) : ℝ) < κ * D :=
    lt_of_le_of_lt (Nat.cast_le.mpr (strany_mono _ _ _ (by nlinarith))) he
  have hp : (protne h.sepC O c ((1 / 2 - β₁) * D) : ℝ) ≤ κ * D :=
    (Nat.cast_le.mpr (protne_le _ _ _ (by nlinarith))).trans he.le
  rcases h7 β₁ κ (by rw [hβv]; norm_num) (by rw [hβv]; norm_num) hκ0 (by rw [hκv]; norm_num)
    A V I C h O hv c hp with ⟨f, hf, hball⟩ | hM
  · refine absurd (h6 A V I C h O hv (by linarith) c f hf ((ball_subset_ball ?_).trans hball)) (not_le.mpr hX)
    refine mul_le_mul_of_nonneg_right ?_ hDpos.le
    rw [hβv, hκv]; norm_num
  · obtain ⟨Θ, hΘ⟩ := H4 A V I C h O hv hD4 c
      (hc.mono hDpos.le ((min_le_right _ _).trans (min_le_left _ _))) he1 hM
    have hZ := H3 A V I C h O hv hD3 c (hc.mono hDpos.le (min_le_left _ _)) hexc he1 hM Θ hΘ
    rw [hs] at hZ
    have hpos : 0 < 5 / 100 * π / 30 - (41.8 / (64308 : ℕ) + 21 / 20 * (160 * (64308 : ℕ) * β₁ +
        6 * (64308 : ℕ) * (7 * b + 5 * κ) + 2 * η + 2 * κ)) - 1 / 1000 := by
      rw [hβv, hκv, hη, hb]; norm_num; linarith
    have := mul_pos hpos hDpos
    linarith
private theorem plus_z_casti (h3 : D3) (h4 : D4) (h5 : D5) (h6 : D6) (h7c : C7) (h7 : D7) :
    Prihrada.TrussBoundPlus := by
  obtain ⟨D₁, H⟩ := jadro h3 h4 h5 h6 h7c h7
  have hlim : Tendsto (fun n : ℕ => √(2 * √3 / π * n) - 2 / √3) atTop atTop := by
    refine tendsto_atTop_add_const_right _ _ (tendsto_sqrt_atTop.comp ?_)
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [hlim.eventually_ge_atTop D₁, eventually_ge_atTop 65] with n hn h65
  intro A hc D V I sep lo hi card _ deg _ _ st tri
  have hD2 : 2 ≤ diam (A : Set ℝ²) :=
    OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.diam_ge_two A (hc ▸ h65) sep
  have hS : Sit A V I (A.filter (fun p => ∃ q ∈ A, dist p q = 1)) := by
    refine ⟨fun x => Finset.mem_filter, fun x => Finset.mem_filter, fun x => Finset.mem_filter,
      sep, hD2, ?_, deg, st⟩
    rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ)]
    have : 0 ≤ (π - 1) * (D - 1) := mul_nonneg (by linarith [pi_gt_three]) (by linarith)
    nlinarith [pi_gt_three]
  have hE : ∀ z, z ∈ ((A ×ˢ A).filter fun z => dist z.1 z.2 = 1 ∧ (z.1 ∉ V ∨ z.2 ∉ V)) ↔
      (z.1 ∈ A ∧ z.2 ∈ A) ∧ dist z.1 z.2 = 1 ∧ (z.1 ∉ V ∨ z.2 ∉ V) := by
    intro z; rw [Finset.mem_filter, Finset.mem_product]
  rcases I.eq_empty_or_nonempty with hI | hI
  ·
    have : ((A ×ˢ A).filter fun z => dist z.1 z.2 = 1 ∧ (z.1 ∉ V ∨ z.2 ∉ V)) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨⟨a, b⟩, d, h | h⟩ := (hE z).mp hz
      · exact Finset.notMem_empty z.1 (hI ▸ (hS.hI z.1).mpr ⟨a, h, z.2, b, d⟩)
      · exact Finset.notMem_empty z.2 (hI ▸ (hS.hI z.2).mpr ⟨b, h, z.1, a, by rwa [dist_comm]⟩)
    exact (Finset.card_eq_zero.mpr this).le.trans (Nat.zero_le _)
  · obtain ⟨O, hO⟩ := hS.ex_vnejsi
    have hx := H A V I _ hS O ⟨hc ▸ hi, card, fun ⟨p, hp, q, hq, r, hr, t⟩ => tri
      ⟨p, (Finset.mem_filter.mp hp).1, q, (Finset.mem_filter.mp hq).1, r, (Finset.mem_filter.mp hr).1, t⟩,
      hI, hO⟩ (hn.trans lo)
    refine (A2_zaver hS _ hE hO).mpr ?_
    unfold exc at hx
    linarith
end Kostra
end
section
open Set Metric EuclideanGeometry MeasureTheory
open scoped InnerProductSpace
namespace D7
variable {C : Set ℝ²} {c u v : ℝ²} {r N : ℝ}
private theorem hranice {t s : Set ℝ²} (ht : IsPreconnected t) (h1 : (t ∩ s).Nonempty) (h2 : (t ∩ sᶜ).Nonempty) :
    (t ∩ frontier s).Nonempty := by
  by_contra h
  have hf : ∀ x ∈ t, x ∉ frontier s := fun x hx hxf => h ⟨x, hx, hxf⟩
  obtain ⟨p, hp, hps⟩ := h1
  obtain ⟨q, hq, hqs⟩ := h2
  have hin : ∀ x ∈ t, x ∈ s → x ∈ interior s := fun x hx hxs => by
    by_contra hi; exact hf x hx ⟨subset_closure hxs, hi⟩
  have hout : ∀ x ∈ t, x ∉ s → x ∈ (closure s)ᶜ := fun x hx hxs hc =>
    hf x hx ⟨hc, fun hi => hxs (interior_subset hi)⟩
  obtain ⟨x, -, hx1, hx2⟩ := ht _ _ isOpen_interior isClosed_closure.isOpen_compl
    (fun x hx => (em (x ∈ s)).imp (hin x hx) (hout x hx)) ⟨p, hp, hin p hp hps⟩ ⟨q, hq, hout q hq hqs⟩
  exact hx2 (subset_closure (interior_subset hx1))
private theorem prumet {ι : Type*} (S : Finset ι) (a b : ι → ℝ²) (hab : ∀ i ∈ S, dist (a i) (b i) ≤ 1)
    (hu : ‖u‖ = 1) (T : Set ℝ) (hT : ∀ t ∈ T, ∃ i ∈ S, ∃ z ∈ segment ℝ (a i) (b i), ⟪z - c, u⟫_ℝ = t) :
    volume T ≤ ENNReal.ofReal S.card := by
  have h1 : T ⊆ ⋃ i ∈ S, uIcc ⟪a i - c, u⟫_ℝ ⟪b i - c, u⟫_ℝ := by
    intro t ht
    obtain ⟨i, hi, z, ⟨p, q, hp, hq, hpq, rfl⟩, rfl⟩ := hT t ht
    refine mem_iUnion₂.mpr ⟨i, hi, ?_⟩
    rw [← segment_eq_uIcc]
    refine ⟨p, q, hp, hq, hpq, ?_⟩
    have : p • a i + q • b i - c = p • (a i - c) + q • (b i - c) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hpq, one_smul]
    rw [this, inner_add_left, inner_smul_left, inner_smul_left]; simp
  calc volume T ≤ ∑ i ∈ S, volume (uIcc ⟪a i - c, u⟫_ℝ ⟪b i - c, u⟫_ℝ) :=
        (measure_mono h1).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _i ∈ S, 1 := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Real.volume_interval, ← inner_sub_left, sub_sub_sub_cancel_right]
        refine ENNReal.ofReal_le_one.mpr ((abs_real_inner_le_norm _ _).trans ?_)
        rw [hu, mul_one, ← dist_eq_norm, dist_comm]; exact hab i hi
    _ = ENNReal.ofReal S.card := by simp
private def Stin (C : Set ℝ²) (c : ℝ²) (r N : ℝ) (u : ℝ²) : Prop :=
  ∀ s t : ℝ, (∀ x ∈ Ioo s t, ∃ p ∈ C ∩ ball c r, ∃ q ∈ ball c r \ C, ⟪p - c, u⟫_ℝ = x ∧ ⟪q - c, u⟫_ℝ = x) → t - s ≤ N
private theorem stin {ι : Type*} (S : Finset ι) (a b : ι → ℝ²) (hab : ∀ i ∈ S, dist (a i) (b i) ≤ 1)
    (hf : frontier C ∩ ball c r ⊆ ⋃ i ∈ S, segment ℝ (a i) (b i)) (hu : ‖u‖ = 1) :
    Stin C c r S.card u := by
  intro s t h
  have := prumet (c := c) S a b hab hu (Ioo s t) fun x hx => by
    obtain ⟨p, ⟨hp, hpb⟩, q, ⟨hqb, hq⟩, h1, h2⟩ := h x hx
    obtain ⟨z, hz, hzf⟩ := hranice (convex_segment p q).isPreconnected
      ⟨p, left_mem_segment ℝ p q, hp⟩ ⟨q, right_mem_segment ℝ p q, hq⟩
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hf ⟨hzf, (convex_ball c r).segment_subset hpb hqb hz⟩)
    refine ⟨i, hi, z, hzi, ?_⟩
    obtain ⟨α, β, -, -, hαβ, rfl⟩ := hz
    have : α • p + β • q - c = α • (p - c) + β • (q - c) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hαβ, one_smul]
    rw [this, inner_add_left, inner_smul_left, inner_smul_left, h1, h2]
    simp [← add_mul, hαβ]
  rw [Real.volume_Ioo] at this
  exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp this
private structure Baze (u v : ℝ²) : Prop where
  u1 : ‖u‖ = 1
  v1 : ‖v‖ = 1
  uv : ⟪u, v⟫_ℝ = 0
private theorem Baze.symm (h : Baze u v) : Baze v u := ⟨h.v1, h.u1, by rw [real_inner_comm]; exact h.uv⟩
private theorem Baze.bod (h : Baze u v) (c : ℝ²) (x y : ℝ) :
    ∃ q : ℝ², ⟪q - c, u⟫_ℝ = x ∧ ⟪q - c, v⟫_ℝ = y := by
  refine ⟨c + (x • u + y • v), ?_, ?_⟩ <;> rw [add_sub_cancel_left, inner_add_left, inner_smul_left, inner_smul_left]
  · rw [real_inner_self_eq_norm_sq, h.u1, real_inner_comm, h.uv]; simp
  · rw [real_inner_self_eq_norm_sq, h.v1, h.uv]; simp
private theorem Baze.norma (h : Baze u v) (z : ℝ²) : ‖z‖ ^ 2 = ⟪z, u⟫_ℝ ^ 2 + ⟪z, v⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Pasy.rozklad h.u1 h.v1 h.uv z z]; ring
private theorem Baze.kruh (h : Baze u v) (hr : 0 < r) (z : ℝ²) :
    z ∈ ball c r ↔ ⟪z - c, u⟫_ℝ ^ 2 + ⟪z - c, v⟫_ℝ ^ 2 < r ^ 2 := by
  rw [mem_ball, dist_eq_norm, ← h.norma, sq_lt_sq₀ (norm_nonneg _) hr.le]
private theorem mezi (hC : Convex ℝ C) {p q : ℝ²} (hp : p ∈ C ∩ ball c r) (hq : q ∈ C ∩ ball c r) {x : ℝ}
    (h1 : ⟪p - c, u⟫_ℝ ≤ x) (h2 : x ≤ ⟪q - c, u⟫_ℝ) : ∃ z ∈ C ∩ ball c r, ⟪z - c, u⟫_ℝ = x := by
  have hc : IsPreconnected (C ∩ ball c r) := (hC.inter (convex_ball c r)).isPreconnected
  exact hc.intermediate_value hp hq (f := fun z => ⟪z - c, u⟫_ℝ) (by fun_prop) ⟨h1, h2⟩
private theorem uzka (hC : Convex ℝ C) (hr : 0 < r) (hc : c ∈ C) (hS : Stin C c r N u) {g : ℝ} (hg : N < g)
    (h : ∀ x, |x| < g → (∃ p ∈ C ∩ ball c r, ⟪p - c, u⟫_ℝ = x) → ∃ q ∈ ball c r \ C, ⟪q - c, u⟫_ℝ = x) :
    ∀ p ∈ C ∩ ball c r, ∀ q ∈ C ∩ ball c r, ⟪q - c, u⟫_ℝ - ⟪p - c, u⟫_ℝ ≤ N := by
  have hcc : c ∈ C ∩ ball c r := ⟨hc, mem_ball_self hr⟩
  have key : ∀ s t, -g ≤ s → t ≤ g → (∃ p ∈ C ∩ ball c r, ⟪p - c, u⟫_ℝ ≤ s) →
      (∃ q ∈ C ∩ ball c r, t ≤ ⟪q - c, u⟫_ℝ) → t - s ≤ N := by
    rintro s t hs ht ⟨p, hp, hps⟩ ⟨q, hq, hqt⟩
    refine hS s t fun x hx => ?_
    obtain ⟨z, hz, hzx⟩ := mezi (u := u) hC hp hq (hps.trans hx.1.le) (hx.2.le.trans hqt)
    obtain ⟨w, hw, hwx⟩ := h x (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩) ⟨z, hz, hzx⟩
    exact ⟨z, hz, w, hw, hzx, hwx⟩
  have h0 : ⟪c - c, u⟫_ℝ = 0 := by simp
  have hN : 0 ≤ N := by simpa using hS 0 0 (by simp)
  have up : ∀ q ∈ C ∩ ball c r, ⟪q - c, u⟫_ℝ < g := by
    intro q hq; by_contra hh
    linarith [key 0 g (by linarith) le_rfl ⟨c, hcc, h0.le⟩ ⟨q, hq, not_lt.mp hh⟩]
  have lo : ∀ q ∈ C ∩ ball c r, -g < ⟪q - c, u⟫_ℝ := by
    intro q hq; by_contra hh
    linarith [key (-g) 0 le_rfl (by linarith) ⟨q, hq, not_lt.mp hh⟩ ⟨c, hcc, h0.ge⟩]
  exact fun p hp q hq => key _ _ (lo p hp).le (up q hq).le ⟨p, hp, le_rfl⟩ ⟨q, hq, le_rfl⟩
private theorem tetiva (hb : Baze u v) (hr : 0 < r) (hN : 0 ≤ N)
    (hw : ∀ p ∈ C ∩ ball c r, ∀ q ∈ C ∩ ball c r, ⟪q - c, u⟫_ℝ - ⟪p - c, u⟫_ℝ ≤ N) {y : ℝ}
    (hy : y ^ 2 + N ^ 2 / 4 < r ^ 2) : ∃ q ∈ ball c r \ C, ⟪q - c, v⟫_ℝ = y := by
  obtain ⟨s, hs1, hs2⟩ : ∃ s, N / 2 < s ∧ s ^ 2 + y ^ 2 < r ^ 2 := by
    have h1 : N / 2 < √(r ^ 2 - y ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
    obtain ⟨s, h2, h3⟩ := exists_between h1
    refine ⟨s, h2, ?_⟩
    have := (Real.lt_sqrt (by linarith)).mp h3
    linarith
  obtain ⟨p, hp1, hp2⟩ := hb.bod c (-s) y
  obtain ⟨q, hq1, hq2⟩ := hb.bod c s y
  have hp : p ∈ ball c r := (hb.kruh hr p).mpr (by rw [hp1, hp2]; linarith)
  have hq : q ∈ ball c r := (hb.kruh hr q).mpr (by rw [hq1, hq2]; linarith)
  by_cases h : p ∈ C
  · refine ⟨q, ⟨hq, fun h' => ?_⟩, hq2⟩
    have := hw p ⟨h, hp⟩ q ⟨h', hq⟩
    rw [hp1, hq1] at this; linarith
  · exact ⟨p, ⟨hp, h⟩, hp2⟩
private theorem smer (f : ℝ² →L[ℝ] ℝ) (hf : f ≠ 0) :
    ∃ u v : ℝ², Baze u v ∧ ∃ k > 0, ∀ z, f z = k * ⟪z, u⟫_ℝ := by
  set g := (InnerProductSpace.toDual ℝ ℝ²).symm f with hg
  have hfg : ∀ z, f z = ⟪g, z⟫_ℝ := fun z => (InnerProductSpace.toDual_symm_apply).symm
  have hg0 : g ≠ 0 := by
    intro h; apply hf; ext z; rw [hfg, h]; simp
  have hn : 0 < ‖g‖ := norm_pos_iff.mpr hg0
  have hu : ‖(‖g‖⁻¹ • g)‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  set u := ‖g‖⁻¹ • g with hudef
  refine ⟨u, !₂[-(u 1), u 0], ⟨hu, ?_, ?_⟩, ‖g‖, hn, fun z => ?_⟩
  · rw [Pasy.nc] at hu ⊢; simp; linarith
  · rw [Pasy.ic]; simp; ring
  · rw [hfg, hudef, real_inner_comm, inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
private def Mala (C : Set ℝ²) (c : ℝ²) (r N : ℝ) : Prop := ∃ u v : ℝ², Baze u v ∧
  ∀ p ∈ C ∩ ball c r, ∀ q ∈ C ∩ ball c r,
    ⟪q - c, u⟫_ℝ - ⟪p - c, u⟫_ℝ ≤ N ∧ ⟪q - c, v⟫_ℝ - ⟪p - c, v⟫_ℝ ≤ 9 / 8 * N
private theorem pripadA (hC : Convex ℝ C) (hi : (interior C).Nonempty) (hr : 0 < r) (hN0 : 0 ≤ N) (hN : N ≤ r / 2)
    (hS : ∀ u : ℝ², ‖u‖ = 1 → Stin C c r N u) (hc : c ∉ interior C) : Mala C c r N := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hC.interior isOpen_interior hc
  have hf0 : f ≠ 0 := by rintro rfl; obtain ⟨z, hz⟩ := hi; simpa using hf z hz
  obtain ⟨v, u, hb, k, hk, hfv⟩ := smer f hf0
  have hle : ∀ z ∈ C, ⟪z - c, v⟫_ℝ ≤ 0 := by
    intro z hz
    have h1 : z ∈ closure (interior C) := by
      rw [hC.closure_interior_eq_closure_of_nonempty_interior hi]; exact subset_closure hz
    have h2 : closure (interior C) ⊆ {z | f z ≤ f c} :=
      closure_minimal (fun z hz => (hf z hz).le) (isClosed_le f.continuous continuous_const)
    have h3 := h2 h1
    change f z ≤ f c at h3
    rw [hfv, hfv] at h3
    rw [inner_sub_left]
    linarith [le_of_mul_le_mul_left h3 hk]
  have hw : ∀ p ∈ C ∩ ball c r, ∀ q ∈ C ∩ ball c r, ⟪q - c, u⟫_ℝ - ⟪p - c, u⟫_ℝ ≤ N := by
    intro p hp q hq
    refine hS u hb.v1 _ _ fun x hx => ?_
    obtain ⟨z, hz, hzx⟩ := mezi (u := u) hC hp hq hx.1.le hx.2.le
    have hzb := (hb.kruh hr z).mp hz.2
    rw [hzx] at hzb
    have hx2 : x ^ 2 < r ^ 2 := by nlinarith [sq_nonneg ⟪z - c, v⟫_ℝ]
    obtain ⟨s, hs0, hs⟩ := exists_between (Real.sqrt_pos.mpr (sub_pos.mpr hx2))
    have hs' := (Real.lt_sqrt hs0.le).mp hs
    obtain ⟨w, hw1, hw2⟩ := hb.bod c s x
    exact ⟨z, hz, w, ⟨(hb.kruh hr w).mpr (by rw [hw1, hw2]; linarith), fun h => by
      have := hle w h; rw [hw1] at this; linarith⟩, hzx, hw2⟩
  refine ⟨u, v, hb.symm, fun p hp q hq => ⟨hw p hp q hq, ?_⟩⟩
  have hq0 := hle q hq.1
  have hpr : -r < ⟪p - c, v⟫_ℝ := by
    have := (hb.kruh hr p).mp hp.2
    nlinarith [sq_nonneg ⟪p - c, u⟫_ℝ]
  have h1 : ⟪q - c, v⟫_ℝ - max ⟪p - c, v⟫_ℝ (-(r - N / 8)) ≤ N := by
    refine hS v hb.u1 _ _ fun y hy => ?_
    obtain ⟨z, hz, hzy⟩ := mezi (u := v) hC hp hq ((le_max_left _ _).trans hy.1.le) hy.2.le
    have hy1 : -(r - N / 8) < y := (le_max_right _ _).trans_lt hy.1
    have hy2 : y < 0 := hy.2.trans_le hq0
    obtain ⟨w, hw1, hw2⟩ := tetiva hb.symm hr hN0 hw (y := y) (by nlinarith)
    exact ⟨z, hz, w, hw1, hzy, hw2⟩
  rcases le_total ⟪p - c, v⟫_ℝ (-(r - N / 8)) with h | h
  · rw [max_eq_right h] at h1; linarith
  · rw [max_eq_left h] at h1; linarith
private theorem pripadB (hC : Convex ℝ C) (hcl : IsClosed C) (hr : 0 < r) (hN0 : 0 ≤ N) (hN : N ≤ r / 2)
    (hS : ∀ u : ℝ², ‖u‖ = 1 → Stin C c r N u) (hc : c ∈ C)
    (hx : ¬ ball c (r - N ^ 2 / (4 * r)) ⊆ C) : Mala C c r N := by
  obtain ⟨x, hxb, hxC⟩ := not_subset.mp hx
  obtain ⟨f, s, hf1, hf2⟩ := geometric_hahn_banach_closed_point hC hcl hxC
  have hf0 : f ≠ 0 := by rintro rfl; have := hf1 c hc; simp at this hf2; linarith
  obtain ⟨u, v, hb, k, hk, hfu⟩ := smer f hf0
  obtain ⟨a, ha⟩ : ∃ a, a = ⟪x - c, u⟫_ℝ := ⟨_, rfl⟩
  have hlt : ∀ z ∈ C, ⟪z - c, u⟫_ℝ < a := by
    intro z hz
    have := (hf1 z hz).trans hf2
    rw [hfu, hfu] at this
    rw [ha, inner_sub_left, inner_sub_left]
    linarith [lt_of_mul_lt_mul_left this hk.le]
  have ha0 : 0 < a := by have := hlt c hc; simpa using this
  have har : a < r - N ^ 2 / (4 * r) := by
    refine lt_of_le_of_lt ?_ (mem_ball.mp hxb)
    rw [ha, dist_eq_norm]
    have := real_inner_le_norm (x - c) u
    rwa [hb.u1, mul_one] at this
  have hab : a ^ 2 + N ^ 2 / 4 < r ^ 2 := by
    obtain ⟨w, hw⟩ : ∃ w, w = N ^ 2 / (4 * r) := ⟨_, rfl⟩
    have hw1 : 4 * r * w = N ^ 2 := by rw [hw]; field_simp
    rw [← hw] at har
    have hw0 : 0 ≤ w := by rw [hw]; positivity
    have hw2 : w ≤ r / 16 := by
      by_contra h; push Not at h; nlinarith
    nlinarith
  have venku : ∀ {y t : ℝ}, a ≤ y → y ^ 2 + t ^ 2 < r ^ 2 → ∃ q ∈ ball c r \ C, ⟪q - c, v⟫_ℝ = t := by
    intro y t hy h
    obtain ⟨q, h1, h2⟩ := hb.bod c y t
    exact ⟨q, ⟨(hb.kruh hr q).mpr (by rw [h1, h2]; exact h), fun h' => by
      have := hlt q h'; rw [h1] at this; linarith⟩, h2⟩
  have hH : ∀ y : ℝ, |y| < 9 / 10 * r → y ^ 2 + N ^ 2 / 4 < r ^ 2 := by
    intro y hy
    have h1 := abs_lt.mp hy
    nlinarith
  rcases le_total (a ^ 2) (r ^ 2 / 2) with h | h
  ·
    have w1 := uzka (u := v) hC hr hc (hS v hb.v1) (g := 7 / 10 * r) (by linarith) fun t ht _ =>
      venku le_rfl (by have := abs_lt.mp ht; nlinarith)
    have w2 := uzka (u := u) hC hr hc (hS u hb.u1) (g := 9 / 10 * r) (by linarith) fun t ht _ =>
      tetiva hb.symm hr hN0 w1 (hH t ht)
    exact ⟨u, v, hb, fun p hp q hq => ⟨w2 p hp q hq, (w1 p hp q hq).trans (by linarith)⟩⟩
  ·
    obtain ⟨s₀, hs0, hs⟩ : ∃ s₀ : ℝ, a ^ 2 + s₀ ^ 2 < r ^ 2 ∧ ¬ ∃ p ∈ C ∩ ball c r, ⟪p - c, v⟫_ℝ = s₀ := by
      by_contra hno
      push Not at hno
      obtain ⟨b, hb1, hb2⟩ := exists_between (Real.lt_sqrt_of_sq_lt (show (N / 2) ^ 2 < r ^ 2 - a ^ 2 by linarith))
      have hb3 := (Real.lt_sqrt (by linarith)).mp hb2
      have := hS v hb.v1 (-b) b fun t ht => by
        have ht2 : a ^ 2 + t ^ 2 < r ^ 2 := by nlinarith [ht.1, ht.2]
        obtain ⟨p, hp, hpt⟩ := hno t ht2
        obtain ⟨q, hq, hqt⟩ := venku le_rfl ht2
        exact ⟨p, hp, q, hq, hpt, hqt⟩
      linarith
    have w1 := uzka (u := u) hC hr hc (hS u hb.u1) (g := 7 / 10 * r) (by linarith) fun y hy _ => by
      obtain ⟨q, h1, h2⟩ := hb.bod c y s₀
      have hy' := abs_lt.mp hy
      have hqb : q ∈ ball c r := (hb.kruh hr q).mpr (by rw [h1, h2]; nlinarith)
      exact ⟨q, ⟨hqb, fun h' => hs ⟨q, ⟨h', hqb⟩, h2⟩⟩, h1⟩
    have w2 := uzka (u := v) hC hr hc (hS v hb.v1) (g := 9 / 10 * r) (by linarith) fun t ht _ =>
      tetiva hb hr hN0 w1 (hH t ht)
    exact ⟨u, v, hb, fun p hp q hq => ⟨w1 p hp q hq, (w2 p hp q hq).trans (by linarith)⟩⟩
private theorem d7 (hC : Convex ℝ C) (hcl : IsClosed C) (hi : (interior C).Nonempty) (hr : 0 < r)
    {ι : Type*} (S : Finset ι) (a b : ι → ℝ²) (hab : ∀ i ∈ S, dist (a i) (b i) ≤ 1)
    (hf : frontier C ∩ ball c r ⊆ ⋃ i ∈ S, segment ℝ (a i) (b i)) (hN : (S.card : ℝ) ≤ r / 2) :
    ball c (r - (S.card : ℝ) ^ 2 / (4 * r)) ⊆ C ∨ Mala C c r S.card := by
  have hS : ∀ u : ℝ², ‖u‖ = 1 → Stin C c r S.card u := fun u hu => stin S a b hab hf hu
  by_cases hc : c ∈ interior C
  · by_cases hx : ball c (r - (S.card : ℝ) ^ 2 / (4 * r)) ⊆ C
    · exact Or.inl hx
    · exact Or.inr (pripadB hC hcl hr (Nat.cast_nonneg _) hN hS (interior_subset hc) hx)
  · exact Or.inr (pripadA hC hi hr (Nat.cast_nonneg _) hN hS hc)
private theorem Mala.prumer (hN : 0 ≤ N) (h : Mala C c r N) {p q : ℝ²} (hp : p ∈ C ∩ ball c r)
    (hq : q ∈ C ∩ ball c r) : dist p q ≤ 151 / 100 * N := by
  obtain ⟨u, v, hb, h⟩ := h
  obtain ⟨a1, a2⟩ := h p hp q hq
  obtain ⟨b1, b2⟩ := h q hq p hp
  rw [dist_comm, dist_eq_norm]
  refine le_of_sq_le_sq ?_ (by positivity)
  have e : ∀ w, ⟪q - p, w⟫_ℝ = ⟪q - c, w⟫_ℝ - ⟪p - c, w⟫_ℝ := fun w => by
    rw [← inner_sub_left, sub_sub_sub_cancel_right]
  rw [hb.norma, e, e]
  have := sq_le_sq' (by linarith) a1
  have := sq_le_sq' (by linarith) a2
  nlinarith
private theorem Mala.body {n : ℕ} (hn : 1 ≤ n) (h : Mala C c r n) (A : Finset ℝ²)
    (hA : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hAC : ∀ p ∈ A, p ∈ C ∩ ball c r) :
    A.card ≤ 6 * n ^ 2 := by
  classical
  obtain ⟨u, v, hb, h⟩ := h
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨p₁, hp₁, m₁⟩ := A.exists_min_image (fun p => ⟪p - c, u⟫_ℝ) hne
  obtain ⟨p₂, hp₂, m₂⟩ := A.exists_min_image (fun p => ⟪p - c, v⟫_ℝ) hne
  let F : ℝ² → ℕ × ℕ := fun p => (⌊2 * (⟪p - c, u⟫_ℝ - ⟪p₁ - c, u⟫_ℝ)⌋₊, ⌊7 / 6 * (⟪p - c, v⟫_ℝ - ⟪p₂ - c, v⟫_ℝ)⌋₊)
  have hF : ∀ p ∈ A, F p ∈ Finset.range (2 * n + 1) ×ˢ Finset.range (⌊(21 / 16 * n : ℝ)⌋₊ + 1) := by
    intro p hp
    simp only [F, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
    refine ⟨Nat.floor_le_of_le ?_, Nat.floor_le_floor ?_⟩
    · push_cast; linarith [(h p₁ (hAC _ hp₁) p (hAC _ hp)).1]
    · linarith [(h p₂ (hAC _ hp₂) p (hAC _ hp)).2]
  have hinj : Set.InjOn F A := by
    intro p hp q hq hpq
    by_contra hne
    have h1 := hA p hp q hq hne
    simp only [F, Prod.mk.injEq] at hpq
    have fl : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ⌊x⌋₊ = ⌊y⌋₊ → |x - y| < 1 := by
      intro x y hx hy hxy
      have a1 := Nat.floor_le hx; have a2 := Nat.lt_floor_add_one x
      have b1 := Nat.floor_le hy; have b2 := Nat.lt_floor_add_one y
      rw [hxy] at a1 a2
      rw [abs_lt]; constructor <;> linarith
    have k1 := abs_lt.mp (fl _ _ (by linarith [m₁ p hp]) (by linarith [m₁ q hq]) hpq.1)
    have k2 := abs_lt.mp (fl _ _ (by linarith [m₂ p hp]) (by linarith [m₂ q hq]) hpq.2)
    have e : ∀ w, ⟪p - q, w⟫_ℝ = ⟪p - c, w⟫_ℝ - ⟪q - c, w⟫_ℝ := fun w => by
      rw [← inner_sub_left, sub_sub_sub_cancel_right]
    have h2 := hb.norma (p - q)
    rw [← dist_eq_norm, e, e] at h2
    nlinarith
  have hcard := Finset.card_le_card_of_injOn F hF hinj
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at hcard
  refine hcard.trans ?_
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · obtain rfl : n = 1 := by omega
    have : ⌊(21 / 16 * (1 : ℕ) : ℝ)⌋₊ = 1 := by rw [Nat.floor_eq_iff (by norm_num)]; norm_num
    rw [this]; norm_num
  · have : ((⌊(21 / 16 * n : ℝ)⌋₊ : ℕ) : ℝ) ≤ 21 / 16 * n := Nat.floor_le (by positivity)
    have h2' : (2 : ℝ) ≤ n := by exact_mod_cast h2
    have : (((2 * n + 1) * (⌊(21 / 16 * n : ℝ)⌋₊ + 1) : ℕ) : ℝ) ≤ ((6 * n ^ 2 : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast this
private theorem nula (hf : frontier C ∩ ball c r = ∅) : ball c r ⊆ C ∨ C ∩ ball c r = ∅ := by
  by_contra h
  push Not at h
  obtain ⟨h1, p, hp, hpb⟩ := h
  obtain ⟨q, hqb, hq⟩ := not_subset.mp h1
  obtain ⟨z, hz, hzf⟩ := hranice (convex_ball c r).isPreconnected ⟨p, hpb, hp⟩ ⟨q, hqb, hq⟩
  exact (hf ▸ (⟨hzf, hz⟩ : z ∈ frontier C ∩ ball c r) : z ∈ (∅ : Set ℝ²))
end D7
end
section
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha CombMap.sigma NonCrossing
  NonCrossing.toCombMap contactDarts
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Most
variable {C : Finset ℝ²} {hsep : Sep C} {O : Finset {z // z ∈ contactDarts C}}
private theorem Sit.a3h {A V I : Finset ℝ²} (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (hO : Vnejsi V h.sepC O) : A3h h.sepC O := fun d hd => (A3 h htri hO d hd).2
private def obal (hsep : Sep C) (e : {z // z ∈ contactDarts C}) : Set ℝ² :=
  convexHull ℝ {p | ∃ g, (CombMap.phi (mapa C hsep)).SameCycle e g ∧ g.1.1 = p}
private theorem norma_vek (d : {z // z ∈ contactDarts C}) : ‖vek d‖ = 1 := by
  rw [vek, ← dist_eq_norm, dist_comm]; exact (H1Planar.mem_contactDarts.mp d.2).2.2
variable (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
  (hO : O ∈ orbitsOf (CombMap.phi (mapa C hsep))) (h3 : A3h hsep O)
include htri hO h3
end Most
end
section
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha CombMap.sigma NonCrossing
  NonCrossing.toCombMap contactDarts dartArg det2 asComplex asComplex_norm GraphConnected
  CombMap.cornerIndex CombMap.faceTurn CombMap.cornerExcess CombMap.sum_cornerExcess
  NonCrossing.cornerExcess_eq_gap
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (rim_cycle_V)
namespace Most
variable {A V I C : Finset ℝ²} {hsep : Sep C} {O f : Finset {z // z ∈ contactDarts C}}
private def nor (d : {z // z ∈ contactDarts C}) : ℝ² := !₂[-(vek d 1), vek d 0]
private theorem inner_nor (d : {z // z ∈ contactDarts C}) (x : ℝ²) : ⟪x, nor d⟫_ℝ = det2 (vek d) x := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [nor, det2]; ring
private theorem norma_nor (d : {z // z ∈ contactDarts C}) : ‖nor d‖ = 1 := by
  have h := norma_vek d
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at h ⊢
  rw [← h]; simp [nor, add_comm]
private theorem Sit.cyklus (h : Sit A V I C) (hO : Vnejsi V h.sepC O) :
    ∃ (m : ℕ) (_ : NeZero m) (d : Fin m → {z // z ∈ contactDarts C}), Function.Injective d ∧
      (∀ i, (d (finRotate m i)).1.1 = (d i).1.2) ∧
      (∀ i, (d i).1.1 ≠ (d (finRotate m i)).1.2) ∧
      (∀ i, ∀ x ∈ C, x ≠ (d i).1.1 → x ≠ (d i).1.2 →
        0 < det2 ((d i).1.2 - (d i).1.1) (x - (d i).1.1)) ∧
      (∀ i, d i ∈ O) ∧
      ∀ i, ∀ x ∈ A, x ≠ (d i).1.1 → x ≠ (d i).1.2 → 0 < ⟪x - (d i).1.1, nor (d i)⟫_ℝ := by
  obtain ⟨h3, c, hper, hinj, himg, hstep⟩ := rim_cycle_V A V h.hV h.sep h.two_le h.ne h.deg
  have hmod : ∀ n, c (n % V.card) = c n := fun n => Function.Periodic.map_mod_nat hper n
  have hcV : ∀ n, c n ∈ V := fun n => by
    have := Finset.mem_image_of_mem c (Finset.mem_range.mpr (Nat.mod_lt n (show 0 < V.card by omega)))
    rwa [himg, hmod] at this
  have hVA : ∀ x ∈ V, x ∈ A := fun x hx => ((h.hV x).mp hx).1
  let d : Fin V.card → {z // z ∈ contactDarts C} := fun i =>
    ⟨(c i, c (i + 1)), (h.mem_darts _).mpr ⟨hVA _ (hcV _), hVA _ (hcV _), (hstep i).1⟩⟩
  have hrot : ∀ i : Fin V.card, ((finRotate V.card i : Fin V.card) : ℕ) = (i + 1) % V.card := by
    intro i
    obtain ⟨k, hk⟩ : ∃ k, V.card = k + 1 := ⟨V.card - 1, by omega⟩
    revert i; rw [hk]; intro i
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have hs : ∀ i, ∀ x ∈ C, x ≠ (d i).1.1 → x ≠ (d i).1.2 →
      0 < det2 ((d i).1.2 - (d i).1.1) (x - (d i).1.1) := fun i x hx h1 h2 =>
    (hstep i).2 x ((h.hC x).mp hx).1 h1 h2
  refine ⟨V.card, ⟨by omega⟩, d, fun i j e => ?_, fun i => ?_, fun i he => ?_, hs, fun i => ?_,
    fun i x hx h1 h2 => by rw [inner_nor]; exact (hstep i).2 x hx h1 h2⟩
  · exact Fin.ext (hinj _ i.2 _ j.2 (congrArg (fun z => z.1.1) e))
  · change c _ = c _; rw [hrot, hmod]
  · change c i = c (_ + 1) at he
    have hi := i.2
    rw [hrot, ← hmod (_ + 1), Nat.mod_add_mod] at he
    have := hinj _ hi _ (Nat.mod_lt _ (by omega)) he
    rcases lt_or_ge (i.1 + 1 + 1) V.card with hl | hl
    · rw [Nat.mod_eq_of_lt hl] at this; omega
    · rw [Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (by omega)] at this; omega
  · have : (d i).1.1 ∈ O.image fun d => d.1.1 := hO.2.1 ▸ hcV i
    obtain ⟨e, he, h1⟩ := Finset.mem_image.mp this
    by_cases h2 : e.1.2 = (d i).1.2
    · rwa [show d i = e from Subtype.ext (Prod.ext h1.symm h2.symm)]
    exfalso
    have me := H1Planar.mem_contactDarts.mp e.2
    have md := H1Planar.mem_contactDarts.mp (d i).2
    have ne : ∀ g : {z // z ∈ contactDarts C}, g.1.2 ≠ g.1.1 := fun g hg => by
      have := (H1Planar.mem_contactDarts.mp g.2).2.2
      rw [hg, dist_self] at this; norm_num at this
    have p1 := hs i e.1.2 me.2.1 (fun hh => ne e (hh.trans h1.symm)) h2
    have p2 := (hO.2.2 e he).2 (d i).1.2 md.2.1 (fun hh => ne (d i) (hh.trans h1))
      (Ne.symm h2)
    rw [h1, H1Planar.det2_skew] at p2
    linarith
private theorem Sit.obeh (h : Sit A V I C) (hO : Vnejsi V h.sepC O)
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hne : f ≠ O) :
    CombMap.faceTurn (mapa C h.sepC) f = -1 := by
  obtain ⟨m, _, d, -, h1, h2, h3, h4, -⟩ := h.cyklus hO
  have hc := h.card_C
  have hv := (rim_cycle_V A V h.hV h.sep h.two_le h.ne h.deg).1
  have := H1Planar.L3Two.turns_of_supporting_cycle (H1Planar.contactDarts_nonCrossing h.sepC)
    (by omega) h.connected d h1 h2 h3 0 f hf
  rw [this, if_neg]
  intro e
  obtain ⟨x, hx⟩ := (H1Planar.mem_orbitsOf_iff _).mp hO.1
  have hd := h4 0
  rw [← hx, H1Planar.mem_orbitOf_iff] at hd
  exact hne (e.trans (((H1Planar.orbitOf_eq_iff _).mpr hd).symm.trans hx))
private theorem castecne {T : ℕ → ℝ} {l : ℕ} (hT : Monotone T) (h0 : 0 ≤ T 0) (h1 : T l ≤ 2 * π)
    (hs : ∑ i ∈ Finset.range l, sin (T i) = 0) {j : ℕ} (hj : j ≤ l) :
    0 ≤ ∑ i ∈ Finset.range j, sin (T i) := by
  by_cases h : T j ≤ π
  · exact Finset.sum_nonneg fun i hi => sin_nonneg_of_nonneg_of_le_pi (h0.trans (hT (Nat.zero_le _)))
      ((hT (Finset.mem_range.mp hi).le).trans h)
  · rw [← Finset.sum_range_add_sum_Ico _ hj] at hs
    have : ∑ i ∈ Finset.Ico j l, sin (T i) ≤ 0 := Finset.sum_nonpos fun i hi => by
      obtain ⟨a, b⟩ := Finset.mem_Ico.mp hi
      have h2 := hT a
      have h3 := hT b.le
      have := sin_nonneg_of_nonneg_of_le_pi (x := T i - π) (by linarith) (by linarith)
      rw [sin_sub_pi] at this; linarith
    linarith
private theorem vek_arg (d : {z // z ∈ contactDarts C}) :
    vek d 0 = cos (dartArg d.1) ∧ vek d 1 = sin (dartArg d.1) := by
  have n : ‖asComplex (d.1.2 - d.1.1)‖ = 1 := (asComplex_norm _).trans (norma_vek d)
  have a := Complex.norm_mul_cos_arg (asComplex (d.1.2 - d.1.1))
  have b := Complex.norm_mul_sin_arg (asComplex (d.1.2 - d.1.1))
  rw [n, one_mul] at a b
  exact ⟨a.symm, b.symm⟩
private theorem det_vek (d e : {z // z ∈ contactDarts C}) :
    det2 (vek d) (vek e) = sin (dartArg e.1 - dartArg d.1) := by
  rw [det2, (vek_arg d).1, (vek_arg d).2, (vek_arg e).1, (vek_arg e).2, sin_sub]; ring
private theorem Sit.konvexni (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (hO : Vnejsi V h.sepC O) (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hne : f ≠ O)
    {d e : {z // z ∈ contactDarts C}} (hd : d ∈ f) (he : e ∈ f) :
    det2 (vek d) (e.1.1 - d.1.1) ≤ 0 := by
  classical
  have h3 := h.a3h htri hO
  have ht := h.obeh hO hf hne
  set M := mapa C h.sepC with hM
  obtain ⟨per, vse⟩ := H1Planar.L3Two.face_period hf hd
  let g : ℕ → {z // z ∈ contactDarts C} := fun i => (CombMap.phi M)^[i] d
  have gs : ∀ i, g (i + 1) = CombMap.phi M (g i) := fun i => Function.iterate_succ_apply' ..
  have gl : g f.card = d := by rw [← per]; exact Function.iterate_minimalPeriod
  have hfim : (Finset.range f.card).image g = f := by
    refine (Finset.eq_of_subset_of_card_le (fun b hb => ?_)
      (Finset.card_image_le.trans (Finset.card_range _).le)).symm
    obtain ⟨n, hn, rfl⟩ := vse b hb
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn)
  have hgi : Set.InjOn g (Finset.range f.card) :=
    Finset.card_image_iff.mp (by rw [hfim, Finset.card_range])
  have gf : ∀ i, g i ∈ f := by
    intro i
    obtain ⟨x, hx⟩ := (H1Planar.mem_orbitsOf_iff _).mp hf
    rw [← hx, H1Planar.mem_orbitOf_iff] at hd ⊢
    exact hd.trans ⟨i, by rw [zpow_natCast]; exact Equiv.Perm.iterate_eq_pow _ i ▸ rfl⟩
  have nO : ∀ i, g i ∉ O := by
    intro i hi
    obtain ⟨x, hx⟩ := (H1Planar.mem_orbitsOf_iff _).mp hf
    obtain ⟨y, hy⟩ := (H1Planar.mem_orbitsOf_iff _).mp hO.1
    have a := gf i
    rw [← hx, H1Planar.mem_orbitOf_iff] at a
    rw [← hy, H1Planar.mem_orbitOf_iff] at hi
    exact hne (hx.symm.trans (((H1Planar.orbitOf_eq_iff _).mpr (a.trans hi.symm)).trans hy))
  let X : ℕ → ℝ := fun i => CombMap.cornerExcess M (g i)
  let T : ℕ → ℝ := fun n => -∑ i ∈ Finset.range n, X i
  have hX : ∀ i, X i ≤ 0 := fun i => by
    have a := h3 (CombMap.alpha M (g i)) fun hh => nO i ((phi_mem hO.1 (g i)).mp hh)
    have b := NonCrossing.cornerExcess_eq_gap (H1Planar.contactDarts_nonCrossing h.sepC) (g i)
    change X i = uh h.sepC (CombMap.alpha M (g i)) - π at b
    linarith
  have hTm : Monotone T := monotone_nat_of_le_succ fun n => by
    simp only [T, Finset.sum_range_succ]; linarith [hX n]
  have hTl : T f.card = 2 * π := by
    have s := CombMap.sum_cornerExcess M hf
    rw [ht, ← hfim, Finset.sum_image hgi] at s
    simp only [T, X]; rw [s]; push_cast; ring
  have harg : ∀ i, ∃ n : ℤ, dartArg (g i).1 - dartArg d.1 = -T i + n * (2 * π) := by
    intro i
    induction i with
    | zero => exact ⟨0, by simp [g, T]⟩
    | succ i ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨n - CombMap.cornerIndex M (g i), ?_⟩
      have : X i = 2 * π * (CombMap.cornerIndex M (g i) : ℝ) +
        (dartArg (CombMap.phi M (g i)).1 - dartArg (g i).1) := rfl
      rw [← gs] at this
      simp only [T, Finset.sum_range_succ] at hn ⊢
      push_cast; linarith
  have hdet : ∀ i, det2 (vek d) (vek (g i)) = -sin (T i) := by
    intro i
    obtain ⟨n, hn⟩ := harg i
    rw [det_vek, hn, sin_add_int_mul_two_pi, sin_neg]
  have hsum : ∀ j, det2 (vek d) ((g j).1.1 - d.1.1) = -∑ i ∈ Finset.range j, sin (T i) := by
    intro j
    induction j with
    | zero => simp [g, det2]
    | succ j ih =>
      have p : (g (j + 1)).1.1 = (g j).1.2 := by rw [gs]; exact phi1 h.sepC (g j)
      rw [Finset.sum_range_succ, neg_add, ← ih, ← hdet, p]
      simp only [det2, vek, PiLp.sub_apply]; ring
  have h0 : ∑ i ∈ Finset.range f.card, sin (T i) = 0 := by
    have := hsum f.card
    rw [gl, sub_self] at this
    simp only [det2, PiLp.zero_apply, mul_zero, sub_zero] at this
    linarith
  obtain ⟨n, hn, rfl⟩ := vse e he
  have := castecne hTm (by simp [T]) hTl.le h0 hn.le
  have e' := hsum n
  change det2 (vek d) ((g n).1.1 - d.1.1) ≤ 0
  linarith
private theorem polorovina (a : ℝ²) (u : ℝ²) : Convex ℝ {x : ℝ² | ⟪x - a, u⟫_ℝ ≤ 0} := by
  have : {x : ℝ² | ⟪x - a, u⟫_ℝ ≤ 0} = {x : ℝ² | ⟪u, x⟫_ℝ ≤ ⟪u, a⟫_ℝ} := by
    ext x; simp [inner_sub_left, real_inner_comm]
  rw [this]
  exact convex_halfSpace_le (innerₛₗ ℝ u).isLinear _
private theorem Sit.nor_stena (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (hO : Vnejsi V h.sepC O) {d : {z // z ∈ contactDarts C}} (hd : d ∉ O) {x : ℝ²}
    (hx : x ∈ obal h.sepC d) : ⟪x - d.1.1, nor d⟫_ℝ ≤ 0 := by
  refine convexHull_min ?_ (polorovina _ _) hx
  rintro _ ⟨e, he, rfl⟩
  have hdf : d ∈ orbitOf (CombMap.phi (mapa C h.sepC)) d := (H1Planar.mem_orbitOf_iff _).mpr .rfl
  rw [mem_ofPred_eq, inner_nor]
  exact h.konvexni htri hO ((H1Planar.mem_orbitsOf_iff _).mpr ⟨d, rfl⟩)
    (fun e => hd (e ▸ hdf)) hdf ((H1Planar.mem_orbitOf_iff _).mpr he)
end Most
end
section
open Set Metric EuclideanGeometry Real Filter
open scoped InnerProductSpace Topology
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha CombMap.sigma NonCrossing
  NonCrossing.toCombMap contactDarts det2 asComplex asComplex_norm GraphConnected
  dartArgument edgeArgument CombMap.cornerExcess NonCrossing.mem_V
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (rim_cycle_V)
namespace Most
variable {A V I C : Finset ℝ²} {hsep : Sep C} {O f g : Finset {z // z ∈ contactDarts C}}
private def St (f : Finset {z // z ∈ contactDarts C}) : Set ℝ² := {x | ∀ d ∈ f, ⟪x - d.1.1, nor d⟫_ℝ < 0}
private noncomputable def W (x : ℝ²) (f : Finset {z // z ∈ contactDarts C}) : ℝ :=
  ∑ e ∈ f, dartArgument (asComplex x) e.1
private theorem st_open (f : Finset {z // z ∈ contactDarts C}) : IsOpen (St f) := by
  have : St f = ⋂ d ∈ f, {x | ⟪x - d.1.1, nor d⟫_ℝ < 0} := by ext; simp [St]
  rw [this]
  exact isOpen_biInter_finset fun d _ => isOpen_lt (by fun_prop) continuous_const
private theorem ostre {U : Set ℝ²} (hU : IsOpen U) {a n x : ℝ²} (hn : ‖n‖ = 1) (hx : x ∈ U)
    (h : ∀ y ∈ U, ⟪y - a, n⟫_ℝ ≤ 0) : ⟪x - a, n⟫_ℝ < 0 := by
  obtain ⟨ε, he, hb⟩ := Metric.isOpen_iff.mp hU x hx
  have := h (x + (ε / 2) • n) (hb (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hn, Real.norm_eq_abs,
      abs_of_pos (by linarith)]; linarith))
  rw [show x + (ε / 2) • n - a = x - a + (ε / 2) • n by abel, inner_add_left, inner_smul_left,
    real_inner_self_eq_norm_sq, hn] at this
  simp only [conj_trivial] at this
  linarith
private theorem orbita (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep))) {d : {z // z ∈ contactDarts C}}
    (hd : d ∈ f) : orbitOf (CombMap.phi (mapa C hsep)) d = f := by
  obtain ⟨x, rfl⟩ := (H1Planar.mem_orbitsOf_iff _).mp hf
  exact ((H1Planar.orbitOf_eq_iff _).mpr ((H1Planar.mem_orbitOf_iff _).mp hd)).symm
private theorem neprazdna (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep))) : ∃ d, d ∈ f := by
  obtain ⟨x, rfl⟩ := (H1Planar.mem_orbitsOf_iff _).mp hf
  exact ⟨x, (H1Planar.mem_orbitOf_iff _).mpr .rfl⟩
private theorem jina_stena (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep)))
    (hO : O ∈ orbitsOf (CombMap.phi (mapa C hsep))) (hne : f ≠ O) {d : {z // z ∈ contactDarts C}}
    (hd : d ∈ f) : d ∉ O := fun h => hne ((orbita hf hd).symm.trans (orbita hO h))
private theorem W_obal {d : {z // z ∈ contactDarts C}} {x : ℝ²}
    (h : W x (orbitOf (CombMap.phi (mapa C hsep)) d) ≠ 0) : x ∈ obal hsep d := by
  have lin : IsLinearMap ℝ asComplex :=
    ⟨fun a b => by apply Complex.ext <;> simp [asComplex],
      fun c a => by apply Complex.ext <;> simp [asComplex]⟩
  have inj : Function.Injective asComplex := fun a b e => by
    ext i; fin_cases i
    · exact congrArg Complex.re e
    · exact congrArg Complex.im e
  by_contra hx
  refine h (H1Planar.L3Two.sum_edgeArgument_eq_zero_of_not_mem_convexHull
    (CombMap.phi (mapa C hsep)) (fun a => asComplex a.1.1) (fun a => asComplex a.1.2)
    (fun a => congrArg asComplex (phi1 hsep a)) ((H1Planar.mem_orbitsOf_iff _).mpr ⟨d, rfl⟩)
    fun hh => hx ?_)
  have e : (fun a : {z // z ∈ contactDarts C} => asComplex a.1.1) ''
      (orbitOf (CombMap.phi (mapa C hsep)) d : Set _) =
      asComplex '' {p | ∃ g, (CombMap.phi (mapa C hsep)).SameCycle d g ∧ g.1.1 = p} := by
    ext z; constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨_, ⟨a, (H1Planar.mem_orbitOf_iff _).mp ha, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, (H1Planar.mem_orbitOf_iff _).mpr ha, rfl⟩
  rw [e, ← lin.image_convexHull] at hh
  obtain ⟨y, hy, hxy⟩ := hh
  exact inj hxy ▸ hy
private theorem W_neg (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep))) {x : ℝ²} (hx : x ∈ St f) :
    W x f < 0 := by
  refine Finset.sum_neg (fun e he => ?_) (neprazdna hf)
  have h := hx e he
  rw [inner_nor] at h
  change edgeArgument (asComplex e.1.1) (asComplex e.1.2) (asComplex x) < 0
  have hn : asComplex e.1.1 ≠ asComplex x := fun hh => by
    have h0 : x 0 = e.1.1 0 := (congrArg Complex.re hh).symm
    have h1 : x 1 = e.1.1 1 := (congrArg Complex.im hh).symm
    simp [det2, h0, h1] at h
  change Complex.arg _ < 0
  rw [Complex.arg_neg_iff, H1Planar.L3Two.dartRatio_im]
  refine div_neg_of_neg_of_pos ?_ (Complex.normSq_pos.mpr (sub_ne_zero.mpr hn))
  simpa [det2, vek, asComplex] using h
private theorem st_obal (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep))) {d : {z // z ∈ contactDarts C}}
    (hd : d ∈ f) : St f ⊆ obal hsep d := fun x hx =>
  W_obal (by rw [orbita hf hd]; exact (W_neg hf hx).ne)
variable (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
include htri
private theorem Sit.st_vnitrek (h : Sit A V I C) (hO : Vnejsi V h.sepC O)
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hfO : f ≠ O)
    {d : {z // z ∈ contactDarts C}} (hd : d ∈ f) : St f = interior (obal h.sepC d) := by
  refine (interior_maximal (st_obal hf hd) (st_open f)).antisymm fun x hx e he => ?_
  refine ostre isOpen_interior (norma_nor e) hx fun y hy =>
    h.nor_stena htri hO (jina_stena hf hO.1 hfO he) ?_
  have hde : (CombMap.phi (mapa C h.sepC)).SameCycle d e := by
    rwa [← orbita hf hd, H1Planar.mem_orbitOf_iff] at he
  refine convexHull_mono ?_ (interior_subset hy)
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g, hde.symm.trans hg, rfl⟩
end Most
end
section
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi contactDarts
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Kostra
open Most
open scoped Classical
private theorem telo_obal {C : Finset ℝ²} {hsep : Sep C} {f : Finset {z // z ∈ contactDarts C}}
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep))) {d : {z // z ∈ contactDarts C}} (hd : d ∈ f) :
    telo f = obal hsep d := by
  unfold telo obal
  congr 1
  ext p
  simp only [Finset.coe_image, mem_image, Finset.mem_coe, mem_ofPred_eq]
  refine exists_congr fun e => and_congr_left fun _ => ?_
  rw [← Most.orbita hf hd]; exact H1Planar.mem_orbitOf_iff _
private theorem hranice_hvezdy {A V I C : Finset ℝ²} {h : Sit A V I C} {O : Finset {z // z ∈ contactDarts C}}
    (hv : Vst A V I C h O) {f : Finset {z // z ∈ contactDarts C}} (hf : f ∈ hvezdy h.sepC O) :
    frontier (telo f) ⊆ ⋃ d ∈ f, segment ℝ d.1.1 d.1.2 ∧ (interior (telo f)).Nonempty := by
  obtain ⟨h1, h5⟩ := Finset.mem_filter.mp hf
  obtain ⟨hne, ho⟩ := Finset.mem_erase.mp h1
  obtain ⟨d, hd⟩ := neprazdna ho
  have hT := telo_obal ho hd
  have hcv : Convex ℝ (telo f) := convex_convexHull ℝ _
  have hcl : IsClosed (telo f) := (Finset.finite_toSet _).isClosed_convexHull ℝ
  have hin : ∀ e ∈ f, e.1.1 ∈ telo f := fun e he =>
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ he))
  have hin2 : ∀ e ∈ f, e.1.2 ∈ telo f := fun e he => by
    have h2 : CombMap.phi (mapa C h.sepC) e ∈ f := by
      rw [← Most.orbita ho he]
      exact (H1Planar.mem_orbitOf_iff _).mpr (Equiv.Perm.sameCycle_apply_right.mpr .rfl)
    rw [← phi1 h.sepC e]; exact hin _ h2
  have hint : (interior (telo f)).Nonempty := by
    rw [hcv.interior_nonempty_iff_affineSpan_eq_top]
    by_contra hS
    have hS' : (affineSpan ℝ (telo f)).direction ≠ ⊤ := fun e => hS
      ((AffineSubspace.direction_eq_top_iff_of_nonempty
        ⟨_, subset_affineSpan ℝ _ (hin d hd)⟩).mp e)
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp (mt Submodule.orthogonal_eq_bot_iff.mp hS')
    have hv0 : ∀ e ∈ f, ⟪e.1.2 - e.1.1, w⟫_ℝ = 0 := fun e he =>
      (Submodule.mem_orthogonal _ _).mp hw _ (AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ _ (hin2 e he)) (subset_affineSpan ℝ _ (hin e he)))
    have hu : ‖(!₂[-(w 1), w 0] : ℝ²)‖ = ‖w‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [add_comm]
    have hw1 : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    obtain ⟨e, he⟩ := (A6_hvezda h hv.tri hv.vne ho hne h5).gap (‖w‖⁻¹ • !₂[-(w 1), w 0])
      (by rw [norm_smul, hu, norm_inv, norm_norm, inv_mul_cancel₀ hw1.ne'])
    have h0 := hv0 e.1 e.2
    rw [PiLp.inner_apply, Fin.sum_univ_two] at h0
    rw [inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two] at he
    simp at h0 he
    have : (e.1.1.2 1 - e.1.1.1 1) * w 1 + (e.1.1.2 0 - e.1.1.1 0) * w 0 = 0 := by linarith
    have := mul_eq_zero_of_right ‖w‖⁻¹ this
    linarith
  refine ⟨fun x hx => ?_, hint⟩
  by_contra hxs
  have hcs : IsClosed (⋃ e ∈ f, segment ℝ e.1.1 e.1.2) :=
    isClosed_biUnion_finset fun e _ => by rw [← closure_openSegment]; exact isClosed_closure
  obtain ⟨ε, he, hb⟩ := Metric.isOpen_iff.mp hcs.isOpen_compl x hxs
  have hW : ∀ y ∈ ball x ε, W y f = W x f := fun y hy =>
    H1Planar.L3Two.geometric_dartArgument_eq_of_isPreconnected (mapa C h.sepC) ho
      (convex_ball x ε).isPreconnected
      (fun p hp a ha hpa => hb hp (mem_iUnion₂.mpr ⟨a, ha, hpa⟩)) hy (mem_ball_self he)
  have hxi : x ∈ closure (interior (telo f)) := by
    rw [hcv.closure_interior_eq_closure_of_nonempty_interior hint]; exact frontier_subset_closure hx
  obtain ⟨y, hy, hyi⟩ := mem_closure_iff.mp hxi _ isOpen_ball (mem_ball_self he)
  have hxo : x ∈ closure (telo f)ᶜ := by
    rw [← frontier_compl] at hx; exact frontier_subset_closure hx
  obtain ⟨z, hz, hzo⟩ := mem_closure_iff.mp hxo _ isOpen_ball (mem_ball_self he)
  rw [hT, ← h.st_vnitrek hv.tri hv.vne ho hne hd] at hyi
  have hyn := W_neg ho hyi
  refine hzo ?_
  rw [hT]
  refine W_obal ?_
  rw [Most.orbita ho hd, hW z hz, ← hW y hy]
  exact hyn.ne
private theorem orbita {C : Finset ℝ²} {hsep : Sep C} {f : Finset {z // z ∈ contactDarts C}}
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep))) {d : {z // z ∈ contactDarts C}} (hd : d ∈ f) :
    orbitOf (CombMap.phi (mapa C hsep)) d = f := by
  obtain ⟨x, rfl⟩ := (H1Planar.mem_orbitsOf_iff _).mp hf
  exact (H1Planar.orbitOf_eq_iff _).mpr ((H1Planar.mem_orbitOf_iff _).mp hd).symm
private theorem strana_konec {C : Finset ℝ²} {hsep : Sep C} {O f : Finset {z // z ∈ contactDarts C}}
    (hO : O ∈ orbitsOf (CombMap.phi (mapa C hsep))) (hf : f ∈ hvezdy hsep O)
    {d : {z // z ∈ contactDarts C}} (hd : d ∈ f) : Konec hsep O d ∧ d ∉ O := by
  obtain ⟨h1, h5⟩ := Finset.mem_filter.mp hf
  obtain ⟨hne, ho⟩ := Finset.mem_erase.mp h1
  have e := orbita ho hd
  refine ⟨fun hk => ?_, fun hdO => hne (e.symm.trans (orbita hO hdO))⟩
  have := hk.2
  rw [e] at this; omega
private theorem D7_plati : D7 := by
  intro β₁ κ hb0 hb1 hk0 hk1 A V I C h O hv D c hp
  have hD : 0 < D := lt_of_lt_of_le two_pos h.two_le
  obtain ⟨r, hr⟩ : ∃ r, r = (1 / 2 - β₁) * D := ⟨_, rfl⟩
  have hr49 : 49 / 100 * D ≤ r := by rw [hr]; nlinarith
  have hr0 : 0 < r := by linarith
  have hκD : κ * D ≤ r / 2 := by nlinarith
  rw [← hr] at hp ⊢
  let S : Finset {z // z ∈ contactDarts C} → Finset {z // z ∈ contactDarts C} := fun f =>
    f.filter fun d => ∃ z ∈ segment ℝ d.1.1 d.1.2, dist z c < r
  have hsum : ∑ f ∈ hvezdy h.sepC O, (S f).card ≤ protne h.sepC O c r := by
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card fun d hd => ?_
      obtain ⟨f, hf, hdf⟩ := Finset.mem_biUnion.mp hd
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hdf
      obtain ⟨k1, k2⟩ := strana_konec hv.vne.1 hf h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k1, k2, h2⟩
    · intro f hf g hg hfg
      refine Finset.disjoint_left.mpr fun d h1 h2 => hfg ?_
      have a := orbita (Finset.mem_erase.mp (Finset.mem_filter.mp hf).1).2 (Finset.mem_filter.mp h1).1
      have b := orbita (Finset.mem_erase.mp (Finset.mem_filter.mp hg).1).2 (Finset.mem_filter.mp h2).1
      exact a.symm.trans b
  have hsumr : (∑ f ∈ hvezdy h.sepC O, ((S f).card : ℝ)) ≤ κ * D := by
    refine le_trans ?_ hp; exact_mod_cast hsum
  have hone : ∀ f ∈ hvezdy h.sepC O, ((S f).card : ℝ) ≤ κ * D := fun f hf =>
    (Finset.single_le_sum (f := fun f => ((S f).card : ℝ)) (fun _ _ => Nat.cast_nonneg _) hf).trans hsumr
  have hfr : ∀ f ∈ hvezdy h.sepC O, frontier (telo f) ∩ ball c r ⊆ ⋃ d ∈ S f, segment ℝ d.1.1 d.1.2 := by
    rintro f hf z ⟨hz, hzb⟩
    obtain ⟨d, hd, hzd⟩ := mem_iUnion₂.mp ((hranice_hvezdy hv hf).1 hz)
    exact mem_iUnion₂.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, z, hzd, hzb⟩, hzd⟩
  by_cases hV : ∃ f ∈ hvezdy h.sepC O, ball c ((1 / 2 - β₁ - 52 / 100 * κ ^ 2) * D) ⊆ telo f
  · exact Or.inl hV
  right
  push Not at hV
  have hM : ∀ f ∈ hvezdy h.sepC O, _root_.D7.Mala (telo f) c r (S f).card := by
    intro f hf
    rcases _root_.D7.d7 (convex_convexHull ℝ _) ((Finset.finite_toSet _).isClosed_convexHull ℝ)
      (hranice_hvezdy hv hf).2 hr0 (S f) (fun d => d.1.1) (fun d => d.1.2)
      (fun d _ => (H1Planar.mem_contactDarts.mp d.2).2.2.le) (hfr f hf) ((hone f hf).trans hκD) with h1 | h1
    · refine absurd ((ball_subset_ball ?_).trans h1) (hV f hf)
      have hn := hone f hf
      have h2 : ((S f).card : ℝ) ^ 2 / (4 * r) ≤ 52 / 100 * κ ^ 2 * D := by
        rw [div_le_iff₀ (by positivity)]
        have : ((S f).card : ℝ) ^ 2 ≤ (κ * D) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2
        have k2 : 0 ≤ κ ^ 2 * D := by positivity
        nlinarith
      rw [show (1 / 2 - β₁ - 52 / 100 * κ ^ 2) * D = r - 52 / 100 * κ ^ 2 * D by rw [hr]; ring]
      linarith
    · exact h1
  have h0 : ∀ f ∈ hvezdy h.sepC O, (S f).card = 0 → telo f ∩ ball c r = ∅ := by
    intro f hf hS
    have e : frontier (telo f) ∩ ball c r = ∅ := by
      have := hfr f hf
      rw [Finset.card_eq_zero.mp hS] at this
      simpa using this
    refine (_root_.D7.nula e).resolve_left fun h1 => hV f hf ((ball_subset_ball ?_).trans h1)
    rw [hr]
    refine mul_le_mul_of_nonneg_right ?_ hD.le
    nlinarith [sq_nonneg κ]
  constructor
  · have h1 : (A.filter fun x => dist x c < r ∧ ∃ f ∈ hvezdy h.sepC O, x ∈ telo f) ⊆
        (hvezdy h.sepC O).biUnion fun f => A.filter fun x => x ∈ telo f ∩ ball c r := by
      intro x hx
      obtain ⟨hxA, hxr, f, hf, hxf⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_filter.mpr ⟨hxA, hxf, hxr⟩⟩
    have h2 : ∀ f ∈ hvezdy h.sepC O, (A.filter fun x => x ∈ telo f ∩ ball c r).card ≤ 6 * (S f).card ^ 2 := by
      intro f hf
      rcases Nat.eq_zero_or_pos (S f).card with hS | hS
      · refine (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x _ hx => ?_)).le.trans (Nat.zero_le _)
        rw [h0 f hf hS] at hx; exact hx
      · exact (hM f hf).body hS _ (fun p hp q hq => h.sep p (Finset.mem_filter.mp hp).1 q
          (Finset.mem_filter.mp hq).1) fun p hp => (Finset.mem_filter.mp hp).2
    have h3 := (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum h2))
    have h4 : (((A.filter fun x => dist x c < r ∧ ∃ f ∈ hvezdy h.sepC O, x ∈ telo f).card : ℕ) : ℝ) ≤
        6 * ∑ f ∈ hvezdy h.sepC O, ((S f).card : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; exact_mod_cast h3
    have h5 := Finset.sum_sq_le_sq_sum_of_nonneg (s := hvezdy h.sepC O) (f := fun f => ((S f).card : ℝ))
      fun _ _ => Nat.cast_nonneg _
    have h6 := pow_le_pow_left₀ (Finset.sum_nonneg fun f (_ : f ∈ hvezdy h.sepC O) =>
      (Nat.cast_nonneg (S f).card : (0 : ℝ) ≤ _)) hsumr 2
    nlinarith
  · intro f hf x hx y hy hxr hyr
    refine ((hM f hf).prumer (Nat.cast_nonneg _) ⟨hx, hxr⟩ ⟨hy, hyr⟩).trans ?_
    linarith [hone f hf]
private theorem plus_z_casti' (h3 : D3) (h4 : D4) (h5 : D5) (h6 : D6) (h7c : C7) :
    Prihrada.TrussBoundPlus := plus_z_casti h3 h4 h5 h6 h7c D7_plati
end Kostra
end
section
namespace Rafek
open Real MeasureTheory intervalIntegral Set
open scoped NNReal
private theorem int_anti {g : ℝ → ℝ} (hg : ∀ a b, IntervalIntegrable g volume a b) (h : ∀ x, g (x + π) = -g x) :
    ∫ x in (0:ℝ)..2 * π, g x = 0 := by
  have h1 : ∫ x in π..2 * π, g x = ∫ x in (0:ℝ)..π, g (x + π) := by
    rw [integral_comp_add_right (fun x => g x) π]; congr 1 <;> ring
  rw [← integral_add_adjacent_intervals (hg 0 π) (hg π _), h1]
  simp only [h, intervalIntegral.integral_neg]; ring
private theorem coeff_eq (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 (2 * π)) (n : ℤ) :
    ‖fourierCoeffOn two_pi_pos (fun x => (f x : ℂ)) n‖ ^ 2 =
      (2 * π)⁻¹ ^ 2 * ((∫ x in (0:ℝ)..2 * π, cos (n * x) * f x) ^ 2 +
        (∫ x in (0:ℝ)..2 * π, sin (n * x) * f x) ^ 2) := by
  have hc : IntervalIntegrable (fun x => cos (n * x) * f x) volume 0 (2 * π) :=
    hf.continuousOn_mul (by fun_prop)
  have hs : IntervalIntegrable (fun x => sin (n * x) * f x) volume 0 (2 * π) :=
    hf.continuousOn_mul (by fun_prop)
  have e : ∫ x in (0:ℝ)..2 * π, fourier (-n) (x : AddCircle (2 * π - 0)) • (f x : ℂ) =
      ((∫ x in (0:ℝ)..2 * π, cos (n * x) * f x : ℝ) : ℂ) -
        ((∫ x in (0:ℝ)..2 * π, sin (n * x) * f x : ℝ) : ℂ) * Complex.I := by
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal,
      ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub
        (show IntervalIntegrable (fun x => ((cos (n * x) * f x : ℝ) : ℂ)) volume 0 (2 * π) from
          ⟨hc.1.ofReal, hc.2.ofReal⟩)
        ((show IntervalIntegrable (fun x => ((sin (n * x) * f x : ℝ) : ℂ)) volume 0 (2 * π) from
          ⟨hs.1.ofReal, hs.2.ofReal⟩).mul_const _)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    have : fourier (-n) (x : AddCircle (2 * π - 0)) =
        Complex.exp (((-(n * x) : ℝ) : ℂ) * Complex.I) := by
      rw [fourier_coe_apply]; congr 1; push_cast; field_simp; ring
    simp only [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg, sin_neg,
      smul_eq_mul]
    push_cast; ring
  rw [fourierCoeffOn_eq_integral, e, norm_smul, mul_pow, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp [abs_of_pos pi_pos]; ring
private theorem parseval (f : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (Ioc 0 (2 * π)))) :
    HasSum (fun n : ℤ => (2 * π)⁻¹ ^ 2 * ((∫ x in (0:ℝ)..2 * π, cos (n * x) * f x) ^ 2 +
        (∫ x in (0:ℝ)..2 * π, sin (n * x) * f x) ^ 2))
      ((2 * π)⁻¹ * ∫ x in (0:ℝ)..2 * π, f x ^ 2) := by
  have hi : IntervalIntegrable f volume 0 (2 * π) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).2 (hf.integrable (by norm_num))
  have := hasSum_sq_fourierCoeffOn two_pi_pos (f := fun x => (f x : ℂ)) hf.ofReal
  simp only [coeff_eq f hi] at this
  simpa using this
variable {o : ℝ → ℝ} {K : ℝ≥0}
private theorem deriv_bdd (h : LipschitzWith K o) (x : ℝ) : ‖deriv o x‖ ≤ K :=
  norm_deriv_le_of_lipschitz h
private theorem deriv_memLp (h : LipschitzWith K o) (a b : ℝ) :
    MemLp (deriv o) 2 (volume.restrict (Ioc a b)) :=
  MemLp.of_bound (measurable_deriv o).aestronglyMeasurable K (.of_forall (deriv_bdd h))
private theorem parts (h : LipschitzWith K o) (hp : o (2 * π) = o 0) (n : ℤ) :
    ∫ x in (0:ℝ)..2 * π, cos (n * x) * deriv o x = n * ∫ x in (0:ℝ)..2 * π, sin (n * x) * o x ∧
    ∫ x in (0:ℝ)..2 * π, sin (n * x) * deriv o x = -(n * ∫ x in (0:ℝ)..2 * π, cos (n * x) * o x) := by
  have ho := (h.lipschitzOnWith (s := uIcc 0 (2 * π))).absolutelyContinuousOnInterval
  have hc : LipschitzWith (Real.nnabs n) (fun x : ℝ => cos (n * x)) := by
    refine lipschitzWith_of_nnnorm_deriv_le (by fun_prop) fun x => ?_
    have : deriv (fun x : ℝ => cos (n * x)) x = -sin (n * x) * n := by
      simpa using ((hasDerivAt_id x).const_mul (n:ℝ)).cos.deriv
    rw [this, ← NNReal.coe_le_coe]
    simpa [abs_mul] using mul_le_mul_of_nonneg_right (abs_sin_le_one (n * x)) (abs_nonneg (n:ℝ))
  have hs : LipschitzWith (Real.nnabs n) (fun x : ℝ => sin (n * x)) := by
    refine lipschitzWith_of_nnnorm_deriv_le (by fun_prop) fun x => ?_
    have : deriv (fun x : ℝ => sin (n * x)) x = cos (n * x) * n := by
      simpa using ((hasDerivAt_id x).const_mul (n:ℝ)).sin.deriv
    rw [this, ← NNReal.coe_le_coe]
    simpa [abs_mul] using mul_le_mul_of_nonneg_right (abs_cos_le_one (n * x)) (abs_nonneg (n:ℝ))
  have e1 : cos (n * (2 * π)) = 1 := cos_int_mul_two_pi n
  have e2 : sin (n * (2 * π)) = 0 := by
    have := sin_int_mul_pi (n * 2); push_cast at this; rwa [mul_assoc] at this
  constructor
  · rw [(hc.lipschitzOnWith.absolutelyContinuousOnInterval).integral_mul_deriv_eq_deriv_mul ho]
    have : ∀ x : ℝ, deriv (fun x : ℝ => cos (n * x)) x * o x = -n * (sin (n * x) * o x) := fun x => by
      rw [show deriv (fun x : ℝ => cos (n * x)) x = -sin (n * x) * n by
        simpa using ((hasDerivAt_id x).const_mul (n:ℝ)).cos.deriv]; ring
    simp only [this, intervalIntegral.integral_const_mul, e1, hp]; simp
  · rw [(hs.lipschitzOnWith.absolutelyContinuousOnInterval).integral_mul_deriv_eq_deriv_mul ho]
    have : ∀ x : ℝ, deriv (fun x : ℝ => sin (n * x)) x * o x = n * (cos (n * x) * o x) := fun x => by
      rw [show deriv (fun x : ℝ => sin (n * x)) x = cos (n * x) * n by
        simpa using ((hasDerivAt_id x).const_mul (n:ℝ)).sin.deriv]; ring
    simp only [this, intervalIntegral.integral_const_mul, e2, hp]; simp
private theorem wirtinger9 (h : LipschitzWith K o) (ha : ∀ x, o (x + π) = -o x)
    (hc : ∫ x in (0:ℝ)..2 * π, cos x * o x = 0) (hs : ∫ x in (0:ℝ)..2 * π, sin x * o x = 0) :
    9 * ∫ x in (0:ℝ)..2 * π, o x ^ 2 ≤ ∫ x in (0:ℝ)..2 * π, deriv o x ^ 2 := by
  have hp : o (2 * π) = o 0 := by
    have h1 := ha 0; have h2 := ha π
    rw [zero_add] at h1; rw [two_mul, h2, h1, neg_neg]
  have ho : MemLp o 2 (volume.restrict (Ioc 0 (2 * π))) :=
    (memLp_two_iff_integrable_sq h.continuous.aestronglyMeasurable).2
      ((h.continuous.pow 2).integrableOn_Ioc)
  have P := (parseval o ho).mul_left 9
  have Q := parseval (deriv o) (deriv_memLp h 0 (2 * π))
  have := hasSum_le (fun n : ℤ => ?_) P Q
  · have hpi := two_pi_pos
    have e : 9 * ((2 * π)⁻¹ * ∫ x in (0:ℝ)..2 * π, o x ^ 2) =
      (2 * π)⁻¹ * (9 * ∫ x in (0:ℝ)..2 * π, o x ^ 2) := by ring
    rw [e] at this
    exact le_of_mul_le_mul_left this (inv_pos.2 hpi)
  · rw [(parts h hp n).1, (parts h hp n).2]
    set A := ∫ x in (0:ℝ)..2 * π, cos (n * x) * o x with hA
    set B := ∫ x in (0:ℝ)..2 * π, sin (n * x) * o x with hB
    have key : 9 * (A ^ 2 + B ^ 2) ≤ (n:ℝ) ^ 2 * (A ^ 2 + B ^ 2) := by
      by_cases hn : 9 ≤ n ^ 2
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
      · have hn' : -2 ≤ n ∧ n ≤ 2 := ⟨by nlinarith, by nlinarith⟩
        have : A = 0 ∧ B = 0 := by
          by_cases he : Even n
          · obtain ⟨k, rfl⟩ := he
            have cc := h.continuous
            constructor
            · refine int_anti (fun a b => Continuous.intervalIntegrable (by fun_prop) a b) fun x => ?_
              rw [ha, show ((k + k : ℤ):ℝ) * (x + π) = ((k + k : ℤ):ℝ) * x + k * (2 * π) by
                push_cast; ring, cos_add_int_mul_two_pi]; ring
            · refine int_anti (fun a b => Continuous.intervalIntegrable (by fun_prop) a b) fun x => ?_
              rw [ha, show ((k + k : ℤ):ℝ) * (x + π) = ((k + k : ℤ):ℝ) * x + k * (2 * π) by
                push_cast; ring, sin_add_int_mul_two_pi]; ring
          · have : n = 1 ∨ n = -1 := by
              rw [Int.not_even_iff_odd] at he; obtain ⟨k, rfl⟩ := he; omega
            rcases this with rfl | rfl
            · simp [hA, hB, hc, hs]
            · simp [hA, hB, hc, hs]
        rw [this.1, this.2]; simp
    have : (0:ℝ) ≤ (2 * π)⁻¹ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left key this]
end Rafek
end
section
namespace Rafek
open Real MeasureTheory intervalIntegral Set
open scoped NNReal
variable {h : ℝ → ℝ} {K : ℝ≥0}
private noncomputable def sud (h : ℝ → ℝ) (x : ℝ) : ℝ := (h x + h (x + π)) / 2
private noncomputable def lic (h : ℝ → ℝ) (x : ℝ) : ℝ := (h x - h (x + π)) / 2
private theorem lip_abs (hL : LipschitzWith K h) (x y : ℝ) : |h x - h y| ≤ K * |x - y| := by
  simpa [Real.dist_eq] using hL.dist_le_mul x y
private theorem sud_lip (hL : LipschitzWith K h) : LipschitzWith K (sud h) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h1 := lip_abs hL x y
  have h2 := lip_abs hL (x + π) (y + π)
  rw [add_sub_add_right_eq_sub] at h2
  rw [Real.dist_eq, Real.dist_eq]; unfold sud
  rw [abs_le] at *; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
private theorem lic_lip (hL : LipschitzWith K h) : LipschitzWith K (lic h) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h1 := lip_abs hL x y
  have h2 := lip_abs hL (x + π) (y + π)
  rw [add_sub_add_right_eq_sub] at h2
  rw [Real.dist_eq, Real.dist_eq]; unfold lic
  rw [abs_le] at *; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
private theorem sud_per (hp : ∀ x, h (x + 2 * π) = h x) (x : ℝ) : sud h (x + π) = sud h x := by
  unfold sud; rw [show x + π + π = x + 2 * π by ring, hp]; ring
private theorem lic_anti (hp : ∀ x, h (x + 2 * π) = h x) (x : ℝ) : lic h (x + π) = -lic h x := by
  unfold lic; rw [show x + π + π = x + 2 * π by ring, hp]; ring
private theorem dmul_int {f g : ℝ → ℝ} {L M : ℝ≥0} (hf : LipschitzWith L f) (hg : LipschitzWith M g)
    (a b : ℝ) : IntervalIntegrable (fun x => deriv f x * deriv g x) volume a b :=
  ⟨(deriv_memLp hf a b).integrable_mul (deriv_memLp hg a b),
    (deriv_memLp hf b a).integrable_mul (deriv_memLp hg b a)⟩
private theorem dsq_int {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (a b : ℝ) :
    IntervalIntegrable (fun x => deriv f x ^ 2) volume a b := by
  simpa only [pow_two] using dmul_int hf hf a b
private theorem sq_int {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable (fun x => f x ^ 2) volume a b := (hf.pow 2).intervalIntegrable a b
private theorem split_sq (hL : LipschitzWith K h) (hp : ∀ x, h (x + 2 * π) = h x) :
    ∫ x in (0:ℝ)..2 * π, h x ^ 2 =
      (∫ x in (0:ℝ)..2 * π, sud h x ^ 2) + ∫ x in (0:ℝ)..2 * π, lic h x ^ 2 := by
  have cs := (sud_lip hL).continuous
  have cq := (lic_lip hL).continuous
  have h0 : ∫ x in (0:ℝ)..2 * π, 2 * (sud h x * lic h x) = 0 :=
    int_anti (fun a b => Continuous.intervalIntegrable (by fun_prop) a b) fun x => by
      rw [sud_per hp, lic_anti hp]; ring
  have key : ∫ x in (0:ℝ)..2 * π, h x ^ 2 =
      ∫ x in (0:ℝ)..2 * π, (sud h x ^ 2 + lic h x ^ 2) + 2 * (sud h x * lic h x) :=
    integral_congr fun x _ => by simp only [sud, lic]; ring
  rw [key, integral_add ((sq_int cs _ _).add (sq_int cq _ _))
    (Continuous.intervalIntegrable (by fun_prop) _ _), h0, add_zero,
    integral_add (sq_int cs _ _) (sq_int cq _ _)]
private theorem deriv_split (hL : LipschitzWith K h) :
    ∀ᵐ x, deriv h x = deriv (sud h) x + deriv (lic h) x := by
  filter_upwards [(sud_lip hL).ae_differentiableAt, (lic_lip hL).ae_differentiableAt] with x h1 h2
  rw [← deriv_add h1 h2]; congr 1; ext y; simp only [Pi.add_apply, sud, lic]; ring
private theorem split_dsq (hL : LipschitzWith K h) (hp : ∀ x, h (x + 2 * π) = h x) :
    ∫ x in (0:ℝ)..2 * π, deriv h x ^ 2 =
      (∫ x in (0:ℝ)..2 * π, deriv (sud h) x ^ 2) + ∫ x in (0:ℝ)..2 * π, deriv (lic h) x ^ 2 := by
  have ls := sud_lip hL
  have lq := lic_lip hL
  have i := fun a b => (dmul_int ls lq a b).const_mul 2
  have h0 : ∫ x in (0:ℝ)..2 * π, 2 * (deriv (sud h) x * deriv (lic h) x) = 0 :=
    int_anti i fun x => by
      have e1 : deriv (sud h) (x + π) = deriv (sud h) x := by
        rw [← deriv_comp_add_const]; congr 1; ext y; exact sud_per hp y
      have e2 : deriv (lic h) (x + π) = -deriv (lic h) x := by
        rw [← deriv_comp_add_const, ← deriv.fun_neg]; congr 1; ext y; exact lic_anti hp y
      rw [e1, e2]; ring
  have key : ∫ x in (0:ℝ)..2 * π, deriv h x ^ 2 =
      ∫ x in (0:ℝ)..2 * π, (deriv (sud h) x ^ 2 + deriv (lic h) x ^ 2) +
        2 * (deriv (sud h) x * deriv (lic h) x) := by
    refine integral_congr_ae ?_
    filter_upwards [deriv_split hL] with x hx _
    rw [hx]; ring
  rw [key, integral_add ((dsq_int ls _ _).add (dsq_int lq _ _)) (i _ _), h0, add_zero,
    integral_add (dsq_int ls _ _) (dsq_int lq _ _)]
private noncomputable def har (a b x : ℝ) : ℝ := a * cos x + b * sin x
private theorem har_deriv (a b x : ℝ) : HasDerivAt (har a b) (har b (-a) x) x := by
  have := ((hasDerivAt_cos x).const_mul a).add ((hasDerivAt_sin x).const_mul b)
  have e : har b (-a) x = a * -sin x + b * cos x := by unfold har; ring
  rw [e]; exact this
private theorem har_lip (a b : ℝ) : LipschitzWith (Real.nnabs a + Real.nnabs b) (har a b) := by
  refine lipschitzWith_of_nnnorm_deriv_le (fun x => (har_deriv a b x).differentiableAt) fun x => ?_
  rw [(har_deriv a b x).deriv, ← NNReal.coe_le_coe]
  have h1 := abs_add_le (b * cos x) (-a * sin x)
  have h2 := mul_le_mul_of_nonneg_left (abs_cos_le_one x) (abs_nonneg b)
  have h3 := mul_le_mul_of_nonneg_left (abs_sin_le_one x) (abs_nonneg a)
  rw [abs_mul, abs_mul, abs_neg] at h1
  simp only [coe_nnnorm, Real.norm_eq_abs, NNReal.coe_add, Real.coe_nnabs, har]
  linarith
private theorem shift_inv {f : ℝ → ℝ} (hf : LipschitzWith K f) (hp : ∀ x, f (x + 2 * π) = f x) (a b : ℝ) :
    (∫ x in (0:ℝ)..2 * π, deriv (fun y => f y - har a b y) x ^ 2) -
      ∫ x in (0:ℝ)..2 * π, (f x - har a b x) ^ 2 =
    (∫ x in (0:ℝ)..2 * π, deriv f x ^ 2) - ∫ x in (0:ℝ)..2 * π, f x ^ 2 := by
  have lh := har_lip a b
  have lo : LipschitzWith (K + (Real.nnabs a + Real.nnabs b)) (fun y => f y - har a b y) :=
    hf.sub lh
  have lG : AbsolutelyContinuousOnInterval (fun x => (har a b x - 2 * f x) * har b (-a) x) 0 (2 * π) := by
    refine AbsolutelyContinuousOnInterval.fun_mul ?_
      ((har_lip b (-a)).lipschitzOnWith.absolutelyContinuousOnInterval)
    have := (lh.sub (hf.add hf)).lipschitzOnWith (s := uIcc 0 (2 * π))
    simpa only [two_mul] using this.absolutelyContinuousOnInterval
  have hG := lG.integral_deriv_eq_sub
  have h2 : f (2 * π) = f 0 := by simpa using hp 0
  have hz : ∫ x in (0:ℝ)..2 * π, deriv (fun x => (har a b x - 2 * f x) * har b (-a) x) x = 0 := by
    rw [hG, h2]; simp [har]
  have key : (∫ x in (0:ℝ)..2 * π, deriv (fun y => f y - har a b y) x ^ 2 - (f x - har a b x) ^ 2) =
      ∫ x in (0:ℝ)..2 * π, (deriv f x ^ 2 - f x ^ 2) +
        deriv (fun x => (har a b x - 2 * f x) * har b (-a) x) x := by
    refine integral_congr_ae ?_
    filter_upwards [hf.ae_differentiableAt] with x hx _
    have d1 := hx.hasDerivAt.sub (har_deriv a b x)
    have d2 := ((har_deriv a b x).sub (hx.hasDerivAt.const_mul 2)).mul (har_deriv b (-a) x)
    have e1 : deriv (fun y => f y - har a b y) x = deriv f x - har b (-a) x := d1.deriv
    have e2 : deriv (fun x => (har a b x - 2 * f x) * har b (-a) x) x =
      (har b (-a) x - 2 * deriv f x) * har b (-a) x + (har a b x - 2 * f x) * har (-a) (-b) x := d2.deriv
    rw [e1, e2]; unfold har; ring
  have co := lo.continuous
  rw [← integral_sub (dsq_int lo _ _) (sq_int co _ _), key,
    integral_add ((dsq_int hf _ _).sub (sq_int hf.continuous _ _)) lG.intervalIntegrable_deriv, hz,
    integral_sub (dsq_int hf _ _) (sq_int hf.continuous _ _), add_zero]
private theorem centre {f : ℝ → ℝ} (hf : Continuous f) : ∃ a b : ℝ,
    (∫ x in (0:ℝ)..2 * π, cos x * (f x - har a b x) = 0) ∧
    ∫ x in (0:ℝ)..2 * π, sin x * (f x - har a b x) = 0 := by
  refine ⟨π⁻¹ * ∫ x in (0:ℝ)..2 * π, cos x * f x, π⁻¹ * ∫ x in (0:ℝ)..2 * π, sin x * f x, ?_, ?_⟩ <;>
  set a := π⁻¹ * ∫ x in (0:ℝ)..2 * π, cos x * f x with ha <;>
  set b := π⁻¹ * ∫ x in (0:ℝ)..2 * π, sin x * f x with hb
  · have e : ∀ x, cos x * (f x - har a b x) = cos x * f x - (a * cos x ^ 2 + b * (sin x * cos x)) :=
      fun x => by unfold har; ring
    simp only [e]
    rw [integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cos_sq,
      integral_sin_mul_cos₁]
    simp [ha]; field_simp; ring
  · have e : ∀ x, sin x * (f x - har a b x) = sin x * f x - (a * (sin x * cos x) + b * sin x ^ 2) :=
      fun x => by unfold har; ring
    simp only [e]
    rw [integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_sin_sq,
      integral_sin_mul_cos₁]
    simp [hb]; field_simp; ring
private theorem c6 (hL : LipschitzWith K h) (hp : ∀ x, h (x + 2 * π) = h x) (D : ℝ)
    (hw : ∀ x, |h x + h (x + π)| ≤ D) (E : ℝ)
    (hE : E = π * D ^ 2 / 2 - ((∫ x in (0:ℝ)..2 * π, h x ^ 2) - ∫ x in (0:ℝ)..2 * π, deriv h x ^ 2)) :
    ∃ a b : ℝ, 9 * (∫ x in (0:ℝ)..2 * π, (lic h x - har a b x) ^ 2) ≤
        ∫ x in (0:ℝ)..2 * π, deriv (fun y => lic h y - har a b y) x ^ 2 ∧
      ∫ x in (0:ℝ)..2 * π, deriv (fun y => lic h y - har a b y) x ^ 2 ≤ 9 / 8 * E ∧
      ∫ x in (0:ℝ)..2 * π, deriv (sud h) x ^ 2 ≤ E := by
  have ls := sud_lip hL
  have lq := lic_lip hL
  obtain ⟨a, b, hc, hs⟩ := centre lq.continuous
  have lo : LipschitzWith (K + (Real.nnabs a + Real.nnabs b)) (fun y => lic h y - har a b y) :=
    lq.sub (har_lip a b)
  have W := wirtinger9 lo (fun x => by
    rw [lic_anti hp]; unfold har; rw [cos_add_pi, sin_add_pi]; ring) hc hs
  have S := shift_inv lq (fun x => by
    rw [show x + 2 * π = x + π + π by ring, lic_anti hp, lic_anti hp, neg_neg]) a b
  have h1 := split_sq hL hp
  have h2 := split_dsq hL hp
  have hsb : ∫ x in (0:ℝ)..2 * π, sud h x ^ 2 ≤ π * D ^ 2 / 2 := by
    have := integral_mono_on two_pi_pos.le (sq_int ls.continuous 0 (2 * π))
      (intervalIntegrable_const (c := (D / 2) ^ 2)) (fun x _ => by
        have := hw x
        refine sq_le_sq' ?_ ?_ <;> unfold sud <;> linarith [(abs_le.1 this).1, (abs_le.1 this).2])
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have hs0 : 0 ≤ ∫ x in (0:ℝ)..2 * π, deriv (sud h) x ^ 2 :=
    integral_nonneg two_pi_pos.le fun x _ => sq_nonneg _
  have ho0 : 0 ≤ ∫ x in (0:ℝ)..2 * π, (lic h x - har a b x) ^ 2 :=
    integral_nonneg two_pi_pos.le fun x _ => sq_nonneg _
  exact ⟨a, b, W, by linarith, by linarith⟩
end Rafek
end
section
namespace Rafek
open Real MeasureTheory intervalIntegral Set
open scoped NNReal
private structure Ngon (n : ℕ) (θ a b : ℕ → ℝ) (h : ℝ → ℝ) : Prop where
  mono : ∀ j < n, θ j ≤ θ (j + 1)
  turn : θ n = θ 0 + 2 * π
  stepa : ∀ j < n, a (j + 1) = a j - sin (θ (j + 1))
  stepb : ∀ j < n, b (j + 1) = b j + cos (θ (j + 1))
  closea : a n = a 0
  closeb : b n = b 0
  supp : ∀ j < n, ∀ x ∈ Icc (θ j) (θ (j + 1)), h x = har (a j) (b j) x
variable {h χ : ℝ → ℝ} {K L : ℝ≥0} {n : ℕ} {θ a b : ℕ → ℝ}
private theorem cmul_int (hL : LipschitzWith K h) (hχ : LipschitzWith L χ) (u v : ℝ) :
    IntervalIntegrable (fun x => h x * χ x) volume u v :=
  (hL.continuous.mul hχ.continuous).intervalIntegrable u v
private theorem weak_int (hL : LipschitzWith K h) (hχ : LipschitzWith L χ) (u v : ℝ) :
    IntervalIntegrable (fun x => h x * χ x - deriv h x * deriv χ x) volume u v :=
  (cmul_int hL hχ u v).sub (dmul_int hL hχ u v)
private theorem har_parts (hχ : LipschitzWith L χ) (a b u v : ℝ) :
    ∫ x in u..v, (har a b x * χ x - har b (-a) x * deriv χ x) =
      har b (-a) u * χ u - har b (-a) v * χ v := by
  have h1 := ((har_lip b (-a)).lipschitzOnWith (s := uIcc u v)).absolutelyContinuousOnInterval
  have h2 := (hχ.lipschitzOnWith (s := uIcc u v)).absolutelyContinuousOnInterval
  have h3 := h1.integral_deriv_mul_eq_sub h2
  have e : ∀ x, deriv (har b (-a)) x = -har a b x := fun x => by
    rw [(har_deriv b (-a) x).deriv]; unfold har; ring
  simp only [e] at h3
  rw [← neg_sub, ← h3, ← intervalIntegral.integral_neg]
  exact integral_congr fun x _ => by ring
private theorem piece (P : Ngon n θ a b h) (hχ : LipschitzWith L χ) {j : ℕ} (hj : j < n) :
    ∫ x in θ j..θ (j + 1), (h x * χ x - deriv h x * deriv χ x) =
      har (b j) (-a j) (θ j) * χ (θ j) -
        har (b (j + 1)) (-a (j + 1)) (θ (j + 1)) * χ (θ (j + 1)) + χ (θ (j + 1)) := by
  have e : ∫ x in θ j..θ (j + 1), (h x * χ x - deriv h x * deriv χ x) =
      ∫ x in θ j..θ (j + 1), (har (a j) (b j) x * χ x - har (b j) (-a j) x * deriv χ x) := by
    refine integral_congr_ae ?_
    have : ∀ᵐ x : ℝ, x ≠ θ (j + 1) := by simp [ae_iff]
    filter_upwards [this] with x hx hm
    rw [uIoc_of_le (P.mono j hj)] at hm
    have ho : x ∈ Ioo (θ j) (θ (j + 1)) := ⟨hm.1, lt_of_le_of_ne hm.2 hx⟩
    have hd : deriv h x = har (b j) (-a j) x := by
      rw [← (har_deriv (a j) (b j) x).deriv]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ho] with y hy
      exact P.supp j hj y (Ioo_subset_Icc_self hy)
    rw [P.supp j hj x (Ioo_subset_Icc_self ho), hd]
  rw [e, har_parts hχ, P.stepa j hj, P.stepb j hj]
  unfold har
  have := sin_sq_add_cos_sq (θ (j + 1))
  linear_combination (χ (θ (j + 1))) * this
private theorem sum_eq (P : Ngon n θ a b h) (hL : LipschitzWith K h) (hp : ∀ x, h (x + 2 * π) = h x)
    (hχ : LipschitzWith L χ) (hq : ∀ x, χ (x + 2 * π) = χ x) :
    ∑ j ∈ Finset.range n, χ (θ (j + 1)) =
      ∫ x in (0:ℝ)..2 * π, (h x * χ x - deriv h x * deriv χ x) := by
  have per : Function.Periodic (fun x => h x * χ x - deriv h x * deriv χ x) (2 * π) := fun x => by
    have e1 : deriv h (x + 2 * π) = deriv h x := by
      rw [← deriv_comp_add_const]; congr 1; ext y; exact hp y
    have e2 : deriv χ (x + 2 * π) = deriv χ x := by
      rw [← deriv_comp_add_const]; congr 1; ext y; exact hq y
    simp only [hp, hq, e1, e2]
  have w := per.intervalIntegral_add_eq 0 (θ 0)
  rw [zero_add] at w
  rw [w, ← P.turn, ← sum_integral_adjacent_intervals fun j _ => weak_int hL hχ _ _,
    Finset.sum_congr rfl fun j hj => piece P hχ (Finset.mem_range.1 hj), Finset.sum_add_distrib,
    Finset.sum_range_sub' (fun j => har (b j) (-a j) (θ j) * χ (θ j)), P.turn, P.closea, P.closeb, hq]
  simp [har]
private theorem perim (P : Ngon n θ a b h) (hL : LipschitzWith K h) (hp : ∀ x, h (x + 2 * π) = h x) :
    ∫ x in (0:ℝ)..2 * π, h x = n := by
  have := sum_eq P hL hp (χ := fun _ => 1) (LipschitzWith.const' 1 : LipschitzWith 0 _) fun _ => rfl
  simpa using this.symm
private theorem quad {f g : ℝ → ℝ} (hf : IntervalIntegrable (fun x => f x ^ 2) volume 0 (2 * π))
    (hg : IntervalIntegrable (fun x => g x ^ 2) volume 0 (2 * π))
    (hfg : IntervalIntegrable (fun x => f x * g x) volume 0 (2 * π)) (c : ℝ) :
    0 ≤ c ^ 2 * (∫ x in (0:ℝ)..2 * π, f x ^ 2) + 2 * c * (∫ x in (0:ℝ)..2 * π, f x * g x) +
      ∫ x in (0:ℝ)..2 * π, g x ^ 2 := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← integral_add (hf.const_mul _) (hfg.const_mul _),
    ← integral_add ((hf.const_mul _).add (hfg.const_mul _)) hg]
  refine integral_nonneg two_pi_pos.le fun x _ => ?_
  nlinarith [sq_nonneg (c * f x + g x)]
private theorem c7 (P : Ngon n θ a b h) (hL : LipschitzWith K h) (hp : ∀ x, h (x + 2 * π) = h x) (D : ℝ)
    (hw : ∀ x, |h x + h (x + π)| ≤ D) (E : ℝ)
    (hE : E = π * D ^ 2 / 2 - ((∫ x in (0:ℝ)..2 * π, h x ^ 2) - ∫ x in (0:ℝ)..2 * π, deriv h x ^ 2))
    (hχ : LipschitzWith L χ) (hq : ∀ x, χ (x + 2 * π) = χ x) (h0 : ∀ x, 0 ≤ χ x) (h1 : ∀ x, χ x ≤ 1)
    (X : ℝ) (hX : ∫ x in (0:ℝ)..2 * π, deriv χ x ^ 2 ≤ X) :
    ∑ j ∈ Finset.range n, χ (θ (j + 1)) ≤
        D / 2 * (∫ x in (0:ℝ)..2 * π, χ x) + √(9 / 4 * E * (2 * X + 2 * π)) ∧
    D / 2 * (∫ x in (0:ℝ)..2 * π, χ x) - (π * D - n) - √(9 / 4 * E * (2 * X + 2 * π)) ≤
      ∑ j ∈ Finset.range n, χ (θ (j + 1)) := by
  obtain ⟨u, v, c1, c2, c3⟩ := c6 hL hp D hw E hE
  have ls := sud_lip hL
  have lq := lic_lip hL
  have lo : LipschitzWith (K + (Real.nnabs u + Real.nnabs v)) (fun y => lic h y - har u v y) :=
    lq.sub (har_lip u v)
  set o : ℝ → ℝ := fun y => lic h y - har u v y with ho
  have cs := ls.continuous
  have cχ := hχ.continuous
  have co := lo.continuous
  have I1 := cmul_int ls hχ 0 (2 * π)
  have I2 := dmul_int ls hχ 0 (2 * π)
  have I3 := cmul_int lo hχ 0 (2 * π)
  have I4 := dmul_int lo hχ 0 (2 * π)
  have T : ∫ x in (0:ℝ)..2 * π, (har u v x * χ x - har v (-u) x * deriv χ x) = 0 := by
    rw [har_parts hχ]
    have : χ (2 * π) = χ 0 := by simpa using hq 0
    rw [this]; simp [har]
  have IT : IntervalIntegrable (fun x => har u v x * χ x - har v (-u) x * deriv χ x) volume 0 (2 * π) := by
    have := weak_int (har_lip u v) hχ 0 (2 * π)
    simpa only [(har_deriv u v _).deriv] using this
  have S : ∑ j ∈ Finset.range n, χ (θ (j + 1)) = (∫ x in (0:ℝ)..2 * π, sud h x * χ x) +
      ((∫ x in (0:ℝ)..2 * π, o x * χ x) - (∫ x in (0:ℝ)..2 * π, deriv (sud h) x * deriv χ x) -
        ∫ x in (0:ℝ)..2 * π, deriv o x * deriv χ x) := by
    have e : ∫ x in (0:ℝ)..2 * π, (h x * χ x - deriv h x * deriv χ x) =
        ∫ x in (0:ℝ)..2 * π, ((sud h x * χ x - deriv (sud h) x * deriv χ x) +
          (o x * χ x - deriv o x * deriv χ x)) + (har u v x * χ x - har v (-u) x * deriv χ x) := by
      refine integral_congr_ae ?_
      filter_upwards [deriv_split hL, lq.ae_differentiableAt] with x hx hd _
      have d : deriv o x = deriv (lic h) x - har v (-u) x := (hd.hasDerivAt.sub (har_deriv u v x)).deriv
      have hh : h x = sud h x + lic h x := by unfold sud lic; ring
      rw [hx, d, hh]; simp only [ho]; ring
    rw [sum_eq P hL hp hχ hq, e, integral_add ((I1.sub I2).add (I3.sub I4)) IT, T, add_zero,
      integral_add (I1.sub I2) (I3.sub I4), integral_sub I1 I2, integral_sub I3 I4]
    ring
  set R := (∫ x in (0:ℝ)..2 * π, o x * χ x) - (∫ x in (0:ℝ)..2 * π, deriv (sud h) x * deriv χ x) -
        ∫ x in (0:ℝ)..2 * π, deriv o x * deriv χ x with hR
  have hχ2 : ∫ x in (0:ℝ)..2 * π, χ x ^ 2 ≤ 2 * π := by
    have := integral_mono_on two_pi_pos.le (sq_int cχ 0 (2 * π))
      (g := fun _ => (1:ℝ))
      (continuous_const.intervalIntegrable (μ := volume) 0 (2 * π)) (fun x _ => pow_le_one₀ (h0 x) (h1 x))
    simpa using this
  have hEn : 0 ≤ E := (integral_nonneg two_pi_pos.le fun x _ => sq_nonneg _).trans c3
  have hXn : 0 ≤ X := (integral_nonneg two_pi_pos.le fun x _ => sq_nonneg _).trans hX
  have hR2 : |R| ≤ √(9 / 4 * E * (2 * X + 2 * π)) := by
    refine abs_le_sqrt ?_
    have Q : ∀ c : ℝ, 0 ≤ (9 / 4 * E) * (c * c) + (-2 * R) * c + (2 * X + 2 * π) := fun c => by
      have q1 := quad (dsq_int ls 0 (2 * π)) (dsq_int hχ 0 (2 * π)) I2 c
      have q2 := quad (dsq_int lo 0 (2 * π)) (dsq_int hχ 0 (2 * π)) I4 c
      have q3 := quad (sq_int co 0 (2 * π)) (sq_int cχ 0 (2 * π)) I3 (-c)
      have m := mul_le_mul_of_nonneg_left
        (show (∫ x in (0:ℝ)..2 * π, deriv (sud h) x ^ 2) + (∫ x in (0:ℝ)..2 * π, deriv o x ^ 2) +
          (∫ x in (0:ℝ)..2 * π, o x ^ 2) ≤ 9 / 4 * E by linarith) (sq_nonneg c)
      rw [hR]
      nlinarith
    have := discrim_le_zero Q
    unfold discrim at this
    linarith
  have cd : ∀ x, sud h x ≤ D / 2 := fun x => by unfold sud; linarith [(abs_le.1 (hw x)).2]
  have M1 : ∫ x in (0:ℝ)..2 * π, sud h x * χ x ≤ D / 2 * ∫ x in (0:ℝ)..2 * π, χ x := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_mono_on two_pi_pos.le I1 (Continuous.intervalIntegrable (by fun_prop) _ _)
      fun x _ => mul_le_mul_of_nonneg_right (cd x) (h0 x)
  have M2 : D / 2 * (∫ x in (0:ℝ)..2 * π, χ x) - (π * D - n) ≤
      ∫ x in (0:ℝ)..2 * π, sud h x * χ x := by
    have hs : ∫ x in (0:ℝ)..2 * π, sud h x = n := by
      rw [← perim P hL hp]
      have z := int_anti (fun a b => lq.continuous.intervalIntegrable a b) (lic_anti hp)
      have e : ∫ x in (0:ℝ)..2 * π, h x = ∫ x in (0:ℝ)..2 * π, sud h x + lic h x :=
        integral_congr fun x _ => by simp only [sud, lic]; ring
      rw [e, integral_add (cs.intervalIntegrable _ _) (lq.continuous.intervalIntegrable _ _), z, add_zero]
    have := integral_mono_on two_pi_pos.le
      (f := fun x => D / 2 * χ x - sud h x * χ x) (g := fun x => D / 2 - sud h x)
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 (2 * π))
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 (2 * π))
      fun x _ => by nlinarith [mul_nonneg (sub_nonneg.2 (cd x)) (sub_nonneg.2 (h1 x))]
    rw [integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) I1,
      integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (cs.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, hs, smul_eq_mul] at this
    linarith
  rw [S]
  have := abs_le.1 hR2
  constructor <;> linarith [this.1, this.2]
end Rafek
end
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (rim_cycle_V side diam_ge_two inner_coord dist_sq)
namespace LemmaS
private def kriz (x y r : ℝ²) : ℝ := (y 0 - x 0) * (r 1 - x 1) - (y 1 - x 1) * (r 0 - x 0)
private theorem v_trojuhelniku (S : Set ℝ²) (a b c p : ℝ²) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (h1 : 0 ≤ kriz a b p) (h2 : 0 < kriz b c p) (h3 : 0 ≤ kriz c a p) :
    p ∈ convexHull ℝ S := by
  set s := kriz b c p + kriz c a p + kriz a b p with hs
  have hs0 : 0 < s := by linarith
  have hp : p = (kriz b c p / s) • a + (kriz c a p / s) • b + (kriz a b p / s) • c := by
    have e : ∀ i : Fin 2, s * p i = kriz b c p * a i + kriz c a p * b i + kriz a b p * c i := by
      intro i; rw [hs]; unfold kriz; fin_cases i <;> simp <;> ring
    ext i
    have := e i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    linarith
  rw [hp]
  have hC := convex_convexHull ℝ S
  have key := hC.sum_mem (t := Finset.univ) (w := ![kriz b c p / s, kriz c a p / s, kriz a b p / s])
    (z := ![a, b, c]) (by intro i _; fin_cases i <;> simp <;> positivity)
    (by simp [Fin.sum_univ_three]; field_simp; linarith)
    (by intro i _; fin_cases i <;> simp <;> exact subset_convexHull ℝ S ‹_›)
  simpa [Fin.sum_univ_three] using key
private theorem v_obalu (S : Set ℝ²) (m : ℕ) (hm : 3 ≤ m) (c : ℕ → ℝ²) (hS : ∀ i, c i ∈ S)
    (hper : c m = c 0) (p : ℝ²) (h : ∀ i, 0 < kriz (c i) (c (i + 1)) p) :
    p ∈ convexHull ℝ S := by
  have hex : ∃ j, 1 ≤ j ∧ kriz (c 0) (c (j + 1)) p ≤ 0 := by
    refine ⟨m - 2, by omega, ?_⟩
    have h1 := h (m - 1)
    rw [show m - 1 + 1 = m by omega, hper] at h1
    rw [show m - 2 + 1 = m - 1 by omega]
    unfold kriz at *; linarith
  classical
  obtain ⟨hj1, hj⟩ := Nat.find_spec hex
  have hmin := fun k => Nat.find_min hex (m := k)
  set j := Nat.find hex
  have hj0 : 0 < kriz (c 0) (c j) p := by
    rcases Nat.lt_or_ge 1 j with h1 | h1
    · have := hmin (j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at this
      by_contra h'
      exact this ⟨by omega, not_lt.mp h'⟩
    · rw [show j = 0 + 1 by omega]; exact h 0
  refine v_trojuhelniku S (c 0) (c j) (c (j + 1)) p (hS _) (hS _) (hS _) hj0.le (h j) ?_
  unfold kriz at *; linarith
private theorem krajni (A : Finset ℝ²) (v q : ℝ²) (hD : 0 < diam (A : Set ℝ²)) (hq : q ∈ A)
    (hvq : dist v q = diam (A : Set ℝ²)) : v ∉ convexHull ℝ ((A : Set ℝ²) \ {v}) := by
  have hsub : (A : Set ℝ²) \ {v} ⊆ closedBall q (diam (A : Set ℝ²)) \ {v} := fun x hx =>
    ⟨mem_closedBall.mpr (dist_le_diam_of_mem A.finite_toSet.isBounded hx.1 hq), hx.2⟩
  have hconv : Convex ℝ (closedBall q (diam (A : Set ℝ²)) \ {v}) := by
    intro x hx y hy a b ha hb hab
    refine ⟨convex_closedBall q _ hx.1 hy.1 ha hb hab, fun he => ?_⟩
    rw [mem_singleton_iff] at he
    rcases eq_or_ne x y with rfl | hxy
    · rw [← add_smul, hab, one_smul] at he; exact hx.2 he
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab; subst hab; simp at he; exact hy.2 he
    rcases hb.eq_or_lt with rfl | hb
    · rw [add_zero] at hab; subst hab; simp at he; exact hx.2 he
    have := strictConvex_closedBall ℝ q (diam (A : Set ℝ²)) hx.1 hy.1 hxy ha hb hab
    rw [he, interior_closedBall q hD.ne', mem_ball, hvq] at this
    exact lt_irrefl _ this
  exact fun h => (convexHull_min hsub hconv h).2 rfl
private theorem polorovina (A : Finset ℝ²) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hD : 2 ≤ diam (A : Set ℝ²)) (a b : ℝ²) (ha : a ∈ A) (hb : b ∈ A) (hab : dist a b = 1)
    (ha' : ∃ q ∈ A, dist a q = diam (A : Set ℝ²)) (hb' : ∃ q ∈ A, dist b q = diam (A : Set ℝ²)) :
    ∃ w : ℝ², ‖w‖ = 1 ∧ ⟪b - a, w⟫_ℝ = 0 ∧ ∀ r ∈ A, r ≠ a → r ≠ b → 0 < ⟪r - a, w⟫_ℝ := by
  have he : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 = 1 := by
    have h := dist_sq b a
    rw [dist_comm, hab] at h; linarith
  let n : ℝ² := !₂[-(b 1 - a 1), b 0 - a 0]
  have hn : ‖n‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [n, Fin.sum_univ_two]; linarith
  have h0 : ⟪b - a, n⟫_ℝ = 0 := by rw [inner_coord]; simp [n]; ring
  have hk : ∀ r : ℝ², ⟪r - a, n⟫_ℝ = kriz a b r := by
    intro r; rw [inner_coord]; simp [n, kriz]; ring
  have hs := side A hsep hD a b ha hb hab ha' hb'
  by_cases hall : ∀ r ∈ A, r ≠ a → r ≠ b → 0 < kriz a b r
  · exact ⟨n, hn, h0, fun r hr h1 h2 => by rw [hk]; exact hall r hr h1 h2⟩
  · push Not at hall
    obtain ⟨z, hz, za, zb, hz0⟩ := hall
    refine ⟨-n, by rw [norm_neg, hn], by rw [inner_neg_right, h0, neg_zero], fun r hr h1 h2 => ?_⟩
    have := hs z r hz hr za zb h1 h2
    rw [inner_neg_right, hk]
    unfold kriz at *
    nlinarith
private theorem na_primce (A : Finset ℝ²) (a b w : ℝ²) (h0 : ⟪b - a, w⟫_ℝ = 0)
    (h : ∀ r ∈ A, r ≠ a → r ≠ b → 0 < ⟪r - a, w⟫_ℝ) (r : ℝ²) (hr : r ∈ A)
    (hl : r ∈ line[ℝ, a, b]) : r = a ∨ r = b := by
  by_contra hne
  push Not at hne
  have := h r hr hne.1 hne.2
  obtain ⟨t, rfl⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).mp hl
  rw [AffineMap.lineMap_apply] at this
  simp [inner_smul_left, h0] at this
private theorem lemmaS (A : Finset ℝ²) (hcard : 65 ≤ A.card) :
    let D := diam (A : Set ℝ²)
    let V := A.filter (∃ q ∈ A, dist · q=D)
    (∀ p∈A, ∀ q∈A, p≠q→1 ≤ dist p q)→
    (∀ v∈V, 2 ≤ (V.filter (dist v ·=1)).card)→
    (∀ v∈V, (V.filter (dist v ·=1)).card = 2) ∧
    (∀ a∈V, ∀ b∈V, dist a b=1→
      (∃ w : ℝ², ‖w‖ = 1 ∧ ⟪b-a,w⟫_ℝ=0 ∧ ∀ r∈A, r ≠ a → r ≠ b → 0 < ⟪r-a,w⟫_ℝ) ∧
      ∀ r∈A, r ∈ line[ℝ, a, b]→ r = a ∨ r = b) ∧
    (A : Set ℝ²) ⊆ convexHull ℝ (V : Set ℝ²) ∧
    ConvexIndependent ℝ (Subtype.val : ↥(V : Set ℝ²) → ℝ²) ∧
    3 ≤ V.card ∧ ∃ c : ℕ → ℝ², (∀ i, c (i + V.card) = c i) ∧
      (∀ i < V.card, ∀ j < V.card, c i = c j → i = j) ∧
      (∀ x, x ∈ V ↔ ∃ i < V.card, c i = x) ∧
      ∀ i, dist (c i) (c (i + 1)) = 1 ∧ ∀ r ∈ A, r ≠ c i → r ≠ c (i + 1) →
        0 < kriz (c i) (c (i + 1)) r := by
  intro D V hsep hdeg
  have hD : 2 ≤ diam (A : Set ℝ²) := diam_ge_two A hcard hsep
  have hV : ∀ x, x ∈ V ↔ x ∈ A ∧ ∃ q ∈ A, dist x q = diam (A : Set ℝ²) := fun x =>
    Finset.mem_filter
  have hne : V.Nonempty := by
    have hA : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨z, hz, hmax⟩ := (A ×ˢ A).exists_max_image (fun z => dist z.1 z.2) (hA.product hA)
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hz
    refine ⟨z.1, (hV _).mpr ⟨h1, z.2, h2, le_antisymm
      (dist_le_diam_of_mem A.finite_toSet.isBounded h1 h2) ?_⟩⟩
    exact diam_le_of_forall_dist_le dist_nonneg fun x hx y hy =>
      hmax (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)
  obtain ⟨h3, c, hper, hinj, himg, hc⟩ := rim_cycle_V A V hV hsep hD hne
    (fun v hv => by convert hdeg v hv)
  have hmem : ∀ x, x ∈ V ↔ ∃ i < V.card, c i = x := by
    intro x; conv_lhs => rw [← himg]
    simp
  have hcV : ∀ i, c i ∈ V := by
    intro i
    have hp : ∀ k, c (i % V.card + k * V.card) = c (i % V.card) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.succ_mul, ← add_assoc, hper, ih]
    have := hp (i / V.card)
    rw [Nat.mod_add_div'] at this
    rw [this]
    exact (hmem _).mpr ⟨_, Nat.mod_lt _ (by omega), rfl⟩
  refine ⟨?_, ?_, ?_, ?_, h3, c, hper, hinj, hmem, hc⟩
  · intro v hv
    refine le_antisymm ?_ (hdeg v hv)
    obtain ⟨i, hi, rfl⟩ := (hmem v).mp hv
    obtain ⟨k, hk⟩ : ∃ k, c (k + 1) = c i := ⟨i + V.card - 1, by
      rw [show i + V.card - 1 + 1 = i + V.card by omega, hper]⟩
    rw [← hk]
    refine (Finset.card_le_card (t := {c k, c (k + 2)}) fun u hu => ?_).trans Finset.card_le_two
    obtain ⟨huV, hu1⟩ := Finset.mem_filter.mp hu
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hno
    push Not at hno
    have hA := fun x hx => ((hV x).mp hx).1
    have hne1 : ∀ x y : ℝ², dist x y = 1 → x ≠ y := by
      rintro x _ h rfl; simp at h
    have huv := (hne1 _ _ hu1).symm
    have d1 := (hc k).1
    have d2 := (hc (k + 1)).1
    have p1 := (hc k).2 u (hA u huV) hno.1 huv
    have p2 := (hc (k + 1)).2 u (hA u huV) huv hno.2
    have hs := side A hsep hD (c (k + 1)) u (hA _ (hcV _)) (hA u huV) hu1
      ((hV _).mp (hcV _)).2 ((hV u).mp huV).2 (c k) (c (k + 2)) (hA _ (hcV _)) (hA _ (hcV _))
      (hne1 _ _ d1) hno.1.symm (hne1 _ _ d2).symm hno.2.symm
    rw [show k + 1 + 1 = k + 2 by ring] at p2
    nlinarith
  · intro a ha b hb hab
    obtain ⟨ha1, ha2⟩ := (hV a).mp ha
    obtain ⟨hb1, hb2⟩ := (hV b).mp hb
    obtain ⟨w, hw, h0, h⟩ := polorovina A hsep hD a b ha1 hb1 hab ha2 hb2
    exact ⟨⟨w, hw, h0, h⟩, na_primce A a b w h0 h⟩
  · intro p hp
    by_cases hpV : p ∈ V
    · exact subset_convexHull ℝ _ hpV
    · refine v_obalu _ V.card h3 c hcV (by simpa using hper 0) p fun i => (hc i).2 p hp ?_ ?_
      · rintro rfl; exact hpV (hcV _)
      · rintro rfl; exact hpV (hcV _)
  · rw [convexIndependent_set_iff_notMem_convexHull_sdiff]
    intro v hv h
    obtain ⟨_, q, hq, hvq⟩ := (hV v).mp hv
    exact krajni A v q (by linarith) hq hvq
      (convexHull_mono (sdiff_subset_sdiff_left fun x hx => ((hV x).mp hx).1) h)
end LemmaS
end
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (inner_coord dist_sq)
open LemmaS (kriz)
namespace Sirka
private noncomputable def pr (θ : ℝ) (p : ℝ²) : ℝ := p 0 * cos θ + p 1 * sin θ
private theorem pr_eq_inner (θ : ℝ) (p : ℝ²) : pr θ p = ⟪p, !₂[cos θ, sin θ]⟫_ℝ := by
  rw [inner_coord]; simp [pr]
private noncomputable def sirka (A : Finset ℝ²) (hA : A.Nonempty) (θ : ℝ) : ℝ := A.sup' hA (pr θ) - A.inf' hA (pr θ)
private theorem bez_krizeni (a b x y : ℝ²) (u0 u1 t : ℝ)
    (h1 : 0 < kriz a b x) (h2 : 0 ≤ kriz a b y) (h3 : 0 < kriz x y a) (h4 : 0 ≤ kriz x y b)
    (ha : a 0 * u0 + a 1 * u1 < t) (hb : t < b 0 * u0 + b 1 * u1)
    (hx : x 0 * u0 + x 1 * u1 < t) (hy : t < y 0 * u0 + y 1 * u1) : False := by
  have key : (y 0 * u0 + y 1 * u1 - t) * kriz a b x + (t - (x 0 * u0 + x 1 * u1)) * kriz a b y
      + (b 0 * u0 + b 1 * u1 - t) * kriz x y a + (t - (a 0 * u0 + a 1 * u1)) * kriz x y b = 0 := by
    unfold kriz; ring
  have := mul_pos (sub_pos.mpr hy) h1
  have := mul_nonneg (sub_pos.mpr hx).le h2
  have := mul_pos (sub_pos.mpr hb) h3
  have := mul_nonneg (sub_pos.mpr ha).le h4
  linarith
private theorem var_le (f : ℕ → ℝ) (m : ℕ) (mn mx : ℝ) (hb : ∀ i, mn ≤ f i ∧ f i ≤ mx)
    (hd : ∀ i < m, ∀ j < m, i ≠ j → ∀ t, f i < t → t < f (i + 1) → f j < t → t < f (j + 1) →
      False) :
    ∑ i ∈ Finset.range m, max (f (i + 1) - f i) 0 ≤ mx - mn := by
  have hmm : 0 ≤ mx - mn := sub_nonneg.mpr ((hb 0).1.trans (hb 0).2)
  have h1 : volume (⋃ i ∈ Finset.range m, Ioo (f i) (f (i + 1)))
      = ∑ i ∈ Finset.range m, volume (Ioo (f i) (f (i + 1))) :=
    measure_biUnion_finset (fun i hi j hj hij => Set.disjoint_left.mpr fun t h1 h2 =>
      hd i (Finset.mem_range.mp (Finset.mem_coe.mp hi)) j (Finset.mem_range.mp (Finset.mem_coe.mp hj))
        hij t h1.1 h1.2 h2.1 h2.2)
      (fun _ _ => measurableSet_Ioo)
  have h2 : volume (⋃ i ∈ Finset.range m, Ioo (f i) (f (i + 1))) ≤ volume (Icc mn mx) :=
    measure_mono (Set.iUnion₂_subset fun i _ x hx =>
      ⟨(hb i).1.trans hx.1.le, hx.2.le.trans (hb (i + 1)).2⟩)
  have h3 : ∀ x : ℝ, ENNReal.ofReal x = ENNReal.ofReal (max x 0) := fun x => by
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    · rw [max_eq_left h]
  have h4 : ∑ i ∈ Finset.range m, volume (Ioo (f i) (f (i + 1)))
      = ENNReal.ofReal (∑ i ∈ Finset.range m, max (f (i + 1) - f i) 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => le_max_right _ _)]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.volume_Ioo, h3]
  rw [h1, h4, Real.volume_Icc] at h2
  exact (ENNReal.ofReal_le_ofReal_iff hmm).mp h2
private theorem var_abs_le (f : ℕ → ℝ) (m : ℕ) (mn mx : ℝ) (hb : ∀ i, mn ≤ f i ∧ f i ≤ mx)
    (hu : ∀ i < m, ∀ j < m, i ≠ j → ∀ t, f i < t → t < f (i + 1) → f j < t → t < f (j + 1) →
      False)
    (hdn : ∀ i < m, ∀ j < m, i ≠ j → ∀ t, f (i + 1) < t → t < f i → f (j + 1) < t → t < f j →
      False) :
    ∑ i ∈ Finset.range m, |f (i + 1) - f i| ≤ 2 * (mx - mn) := by
  have h1 := var_le f m mn mx hb hu
  have h2 : ∑ i ∈ Finset.range m, max (-f (i + 1) - -f i) 0 ≤ -mn - -mx :=
    var_le (fun i => -f i) m (-mx) (-mn)
      (fun i => ⟨neg_le_neg (hb i).2, neg_le_neg (hb i).1⟩)
      (fun i hi j hj hij t a b c d => hdn i hi j hj hij (-t) (by linarith) (by linarith)
        (by linarith) (by linarith))
  have h3 : ∀ x y : ℝ, |x - y| = max (x - y) 0 + max (-x - -y) 0 := fun x y => by
    rcases le_total (x - y) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
  calc ∑ i ∈ Finset.range m, |f (i + 1) - f i|
      = ∑ i ∈ Finset.range m, max (f (i + 1) - f i) 0
        + ∑ i ∈ Finset.range m, max (-f (i + 1) - -f i) 0 := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => h3 _ _
    _ ≤ 2 * (mx - mn) := by linarith
private theorem var_abs_ge (f : ℕ → ℝ) (m a b : ℕ) (hper : f m = f 0) (hab : a ≤ b) (hbm : b ≤ m) :
    2 * |f b - f a| ≤ ∑ i ∈ Finset.range m, |f (i + 1) - f i| := by
  have t : ∀ n, ∑ i ∈ Finset.range n, (f (i + 1) - f i) = f n - f 0 := Finset.sum_range_sub f
  have s1 : ∑ i ∈ Finset.Ico a b, |f (i + 1) - f i| = ∑ i ∈ Finset.range b, |f (i + 1) - f i|
      - ∑ i ∈ Finset.range a, |f (i + 1) - f i| := Finset.sum_Ico_eq_sub _ hab
  have s2 : ∑ i ∈ Finset.Ico b m, |f (i + 1) - f i| = ∑ i ∈ Finset.range m, |f (i + 1) - f i|
      - ∑ i ∈ Finset.range b, |f (i + 1) - f i| := Finset.sum_Ico_eq_sub _ hbm
  have t1 : ∑ i ∈ Finset.Ico a b, (f (i + 1) - f i) = f b - f a := by
    rw [Finset.sum_Ico_eq_sub _ hab, t, t]; ring
  have t2 : ∑ i ∈ Finset.Ico b m, (f (i + 1) - f i) = f 0 - f b := by
    rw [Finset.sum_Ico_eq_sub _ hbm, t, t, hper]; ring
  have a0 : |∑ i ∈ Finset.range a, (f (i + 1) - f i)| ≤ ∑ i ∈ Finset.range a, |f (i + 1) - f i| :=
    Finset.abs_sum_le_sum_abs _ _
  have a1 : |∑ i ∈ Finset.Ico a b, (f (i + 1) - f i)| ≤ ∑ i ∈ Finset.Ico a b, |f (i + 1) - f i| :=
    Finset.abs_sum_le_sum_abs _ _
  have a2 : |∑ i ∈ Finset.Ico b m, (f (i + 1) - f i)| ≤ ∑ i ∈ Finset.Ico b m, |f (i + 1) - f i| :=
    Finset.abs_sum_le_sum_abs _ _
  rw [t] at a0
  rw [t1] at a1
  rw [t2] at a2
  have e : |f b - f a| ≤ |f a - f 0| + |f 0 - f b| := by
    rw [abs_sub_comm (f b) (f a)]
    calc |f a - f b| = |(f a - f 0) + (f 0 - f b)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  linarith
private theorem int_abs_cos : ∫ θ in (0:ℝ)..π, |cos θ| = 2 := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun θ => |cos θ|) volume a b := fun a b =>
    (continuous_abs.comp continuous_cos).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (π / 2)) (hi (π / 2) π)]
  have h1 : ∫ θ in (0:ℝ)..π / 2, |cos θ| = ∫ θ in (0:ℝ)..π / 2, cos θ :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le (by positivity)] at hx
      exact abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, pi_pos], hx.2⟩)
  have h2 : ∫ θ in π / 2..π, |cos θ| = ∫ θ in π / 2..π, -cos θ :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le (by linarith [pi_pos])] at hx
      exact abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le hx.1 (by linarith [hx.2, pi_pos]))
  rw [h1, h2, intervalIntegral.integral_neg, integral_cos, integral_cos]
  simp; norm_num
private theorem int_abs_lin (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    ∫ θ in (0:ℝ)..π, |a * cos θ + b * sin θ| = 2 := by
  obtain ⟨φ, hφ⟩ := (Complex.norm_eq_one_iff ⟨a, b⟩).mp (by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    show √(a ^ 2 + b ^ 2) = 1
    rw [h, Real.sqrt_one])
  have ha : a = cos φ := by
    have := congrArg Complex.re hφ
    rw [Complex.exp_ofReal_mul_I_re] at this; exact this.symm
  have hb : b = sin φ := by
    have := congrArg Complex.im hφ
    rw [Complex.exp_ofReal_mul_I_im] at this; exact this.symm
  have e : ∀ θ, |a * cos θ + b * sin θ| = (fun x => |cos x|) (θ - φ) := fun θ => by
    rw [ha, hb]; show _ = |cos (θ - φ)|; rw [cos_sub]; congr 1; ring
  have hp : Function.Periodic (fun x => |cos x|) π := fun x => by simp [cos_add_pi]
  simp_rw [e]
  rw [intervalIntegral.integral_comp_sub_right (fun x => |cos x|) φ]
  have := hp.intervalIntegral_add_eq (0 - φ) 0
  rw [show (0:ℝ) - φ + π = π - φ by ring, zero_add] at this
  rw [this]; exact int_abs_cos
private theorem int_strana (a b : ℝ²) (h : dist a b = 1) : ∫ θ in (0:ℝ)..π, |pr θ b - pr θ a| = 2 := by
  have h2 := dist_sq a b
  rw [h] at h2
  have e : ∀ θ, |pr θ b - pr θ a| = |(b 0 - a 0) * cos θ + (b 1 - a 1) * sin θ| := fun θ => by
    unfold pr; congr 1; ring
  simp_rw [e]
  exact int_abs_lin _ _ (by nlinarith)
private theorem sirka_le (A : Finset ℝ²) (hA : A.Nonempty) (θ : ℝ) :
    sirka A hA θ ≤ diam (A : Set ℝ²) := by
  obtain ⟨p, hp, h1⟩ := Finset.exists_mem_eq_sup' hA (pr θ)
  obtain ⟨q, hq, h2⟩ := Finset.exists_mem_eq_inf' hA (pr θ)
  unfold sirka
  rw [h1, h2]
  refine le_trans ?_ (dist_le_diam_of_mem A.finite_toSet.isBounded hp hq)
  have h3 := dist_sq p q
  have key : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 - (pr θ p - pr θ q) ^ 2
      = ((p 0 - q 0) * sin θ - (p 1 - q 1) * cos θ) ^ 2 := by
    unfold pr
    linear_combination (-((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2)) * sin_sq_add_cos_sq θ
  by_contra hlt
  push Not at hlt
  nlinarith [dist_nonneg (x := p) (y := q),
    sq_nonneg ((p 0 - q 0) * sin θ - (p 1 - q 1) * cos θ)]
private theorem sirka_spojita (A : Finset ℝ²) (hA : A.Nonempty) : Continuous (sirka A hA) := by
  unfold sirka
  exact (Continuous.finset_sup'_apply hA fun p _ => by unfold pr; fun_prop).sub
    (Continuous.finset_inf'_apply hA fun p _ => by unfold pr; fun_prop)
private theorem c_mem (A V : Finset ℝ²) (m : ℕ) (hm : 0 < m) (c : ℕ → ℝ²) (hper : ∀ i, c (i + m) = c i)
    (hV : ∀ x, x ∈ V ↔ ∃ i < m, c i = x) (hVA : V ⊆ A) (i : ℕ) : c i ∈ A := by
  have hp : ∀ k, c (i % m + k * m) = c (i % m) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← add_assoc, hper, ih]
  have := hp (i / m)
  rw [Nat.mod_add_div'] at this
  rw [this]
  exact hVA ((hV _).mpr ⟨_, Nat.mod_lt _ hm, rfl⟩)
private theorem kriz_nonneg (A : Finset ℝ²) (a b r : ℝ²) (hr : r ∈ A)
    (h : ∀ r ∈ A, r ≠ a → r ≠ b → 0 < kriz a b r) : 0 ≤ kriz a b r := by
  by_cases h1 : r = a
  · rw [h1]; unfold kriz; nlinarith
  by_cases h2 : r = b
  · rw [h2]; unfold kriz; nlinarith
  exact (h r hr h1 h2).le
private theorem dve_sirky (A V : Finset ℝ²) (hA : A.Nonempty) (m : ℕ) (hm : 0 < m) (c : ℕ → ℝ²)
    (hper : ∀ i, c (i + m) = c i) (hinj : ∀ i < m, ∀ j < m, c i = c j → i = j)
    (hV : ∀ x, x ∈ V ↔ ∃ i < m, c i = x) (hVA : V ⊆ A)
    (hull : (A : Set ℝ²) ⊆ convexHull ℝ (V : Set ℝ²))
    (hc : ∀ i, ∀ r ∈ A, r ≠ c i → r ≠ c (i + 1) → 0 < kriz (c i) (c (i + 1)) r) (θ : ℝ) :
    ∑ i ∈ Finset.range m, |pr θ (c (i + 1)) - pr θ (c i)| = 2 * sirka A hA θ := by
  have hcA := c_mem A V m hm c hper hV hVA
  set f : ℕ → ℝ := fun i => pr θ (c i) with hf
  have hkn : ∀ i j, 0 ≤ kriz (c i) (c (i + 1)) (c j) := fun i j =>
    kriz_nonneg A _ _ _ (hcA j) (hc i)
  refine le_antisymm ?_ ?_
  ·
    refine var_abs_le f m _ _ (fun i => ⟨Finset.inf'_le (pr θ) (hcA i), Finset.le_sup' (pr θ) (hcA i)⟩) ?_ ?_
    · intro i hi j hj hij t a1 a2 b1 b2
      refine bez_krizeni (c i) (c (i + 1)) (c j) (c (j + 1)) (cos θ) (sin θ) t
        (hc i _ (hcA j) (fun h => hij (hinj j hj i hi h).symm) fun h => ?_) (hkn i (j + 1))
        (hc j _ (hcA i) (fun h => hij (hinj i hi j hj h)) fun h => ?_) (hkn j (i + 1))
        a1 a2 b1 b2
      · simp only [hf] at a2 b1; rw [h] at b1; linarith
      · simp only [hf] at a1 b2; rw [h] at a1; linarith
    · intro i hi j hj hij t a1 a2 b1 b2
      simp only [hf, pr] at a1 a2 b1 b2
      refine bez_krizeni (c i) (c (i + 1)) (c j) (c (j + 1)) (-cos θ) (-sin θ) (-t)
        (hc i _ (hcA j) (fun h => hij (hinj j hj i hi h).symm) fun h => ?_) (hkn i (j + 1))
        (hc j _ (hcA i) (fun h => hij (hinj i hi j hj h)) fun h => ?_) (hkn j (i + 1))
        (by linarith) (by linarith) (by linarith) (by linarith)
      · rw [h] at b2; linarith
      · rw [h] at a2; linarith
  ·
    have hne : (Finset.range m).Nonempty := Finset.nonempty_range_iff.mpr hm.ne'
    obtain ⟨ia, hia, hia'⟩ := Finset.exists_mem_eq_sup' hne f
    obtain ⟨ib, hib, hib'⟩ := Finset.exists_mem_eq_inf' hne f
    have hlin : IsLinearMap ℝ (pr θ) :=
      ⟨fun x y => by simp [pr]; ring, fun k x => by simp [pr]; ring⟩
    have hsup : A.sup' hA (pr θ) ≤ f ia := Finset.sup'_le _ _ fun p hp => by
      have hs : (V : Set ℝ²) ⊆ {x | pr θ x ≤ f ia} := fun x hx => by
        obtain ⟨i, hi, rfl⟩ := (hV x).mp hx
        rw [← hia']; exact Finset.le_sup' f (Finset.mem_range.mpr hi)
      exact convexHull_min hs (convex_halfSpace_le hlin _) (hull hp)
    have hinf : f ib ≤ A.inf' hA (pr θ) := Finset.le_inf' _ _ fun p hp => by
      have hs : (V : Set ℝ²) ⊆ {x | f ib ≤ pr θ x} := fun x hx => by
        obtain ⟨i, hi, rfl⟩ := (hV x).mp hx
        rw [← hib']; exact Finset.inf'_le f (Finset.mem_range.mpr hi)
      exact convexHull_min hs (convex_halfSpace_ge hlin _) (hull hp)
    have hper0 : f m = f 0 := by
      have := hper 0
      rw [zero_add] at this
      simp only [hf, this]
    have hia2 := (Finset.mem_range.mp hia).le
    have hib2 := (Finset.mem_range.mp hib).le
    have hv : 2 * |f ia - f ib| ≤ ∑ i ∈ Finset.range m, |f (i + 1) - f i| := by
      rcases le_total ia ib with h | h
      · rw [abs_sub_comm]; exact var_abs_ge f m ia ib hper0 h hib2
      · exact var_abs_ge f m ib ia hper0 h hia2
    have := le_abs_self (f ia - f ib)
    unfold sirka
    linarith
private theorem int_sirka (A V : Finset ℝ²) (hA : A.Nonempty) (m : ℕ) (hm : 0 < m) (c : ℕ → ℝ²)
    (hper : ∀ i, c (i + m) = c i) (hinj : ∀ i < m, ∀ j < m, c i = c j → i = j)
    (hV : ∀ x, x ∈ V ↔ ∃ i < m, c i = x) (hVA : V ⊆ A)
    (hull : (A : Set ℝ²) ⊆ convexHull ℝ (V : Set ℝ²))
    (hc : ∀ i, ∀ r ∈ A, r ≠ c i → r ≠ c (i + 1) → 0 < kriz (c i) (c (i + 1)) r)
    (hd : ∀ i, dist (c i) (c (i + 1)) = 1) :
    ∫ θ in (0:ℝ)..π, sirka A hA θ = m := by
  have e : ∀ θ, sirka A hA θ
      = (1 / 2) * ∑ i ∈ Finset.range m, |pr θ (c (i + 1)) - pr θ (c i)| := fun θ => by
    rw [dve_sirky A V hA m hm c hper hinj hV hVA hull hc θ]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · simp_rw [int_strana _ _ (hd _)]
    simp
    ring
  · intro i _
    exact Continuous.intervalIntegrable (by unfold pr; fun_prop) _ _
private theorem sirka_schodek (A : Finset ℝ²) (hcard : 65 ≤ A.card) (hA : A.Nonempty) :
    let D := diam (A : Set ℝ²)
    let V := A.filter (∃ q ∈ A, dist · q=D)
    (∀ p∈A, ∀ q∈A, p≠q→1 ≤ dist p q)→
    (∀ v∈V, 2 ≤ (V.filter (dist v ·=1)).card)→
    (∀ θ, sirka A hA θ ≤ D) ∧ ∫ θ in (0:ℝ)..π, sirka A hA θ = V.card ∧
      (π * D - 1 < V.card → ∫ θ in (0:ℝ)..π, (D - sirka A hA θ) < 1) := by
  intro D V hsep hdeg
  obtain ⟨-, -, hull, -, h3, c, hper, hinj, hmem, hc⟩ := LemmaS.lemmaS A hcard hsep hdeg
  have hint := int_sirka A V hA V.card (lt_of_lt_of_le (by norm_num) h3) c hper hinj hmem (Finset.filter_subset _ _)
    hull (fun i => (hc i).2) (fun i => (hc i).1)
  refine ⟨sirka_le A hA, hint, fun h => ?_⟩
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    ((sirka_spojita A hA).intervalIntegrable _ _), hint, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  linarith
end Sirka
end
section
namespace Rafek
open Real EuclideanGeometry Set
open scoped NNReal
open LemmaS (kriz)
open Sirka (pr)
private noncomputable def oper (A : Finset ℝ²) (hA : A.Nonempty) (x : ℝ) : ℝ := A.sup' hA (pr x)
private structure Obvod (A : Finset ℝ²) (m : ℕ) (c : ℕ → ℝ²) : Prop where
  three : 3 ≤ m
  mem : ∀ i, c i ∈ A
  per : ∀ i, c (i + m) = c i
  inj : ∀ i < m, ∀ j < m, c i = c j → i = j
  unit : ∀ i, dist (c i) (c (i + 1)) = 1
  left : ∀ i, ∀ r ∈ A, r ≠ c i → r ≠ c (i + 1) → 0 < kriz (c i) (c (i + 1)) r
variable {A : Finset ℝ²} {m : ℕ} {c : ℕ → ℝ²}
private theorem Obvod.inj' (O : Obvod A m c) (i : ℕ) (k : ℕ) (h0 : 0 < k) (hk : k < m) :
    c (i + k) ≠ c i := by
  have hm := O.three
  have red : ∀ i, c i = c (i % m) := fun i => by
    have hp : ∀ q, c (i % m + q * m) = c (i % m) := by
      intro q
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.succ_mul, ← add_assoc, O.per, ih]
    have := hp (i / m)
    rwa [Nat.mod_add_div'] at this
  intro h
  rw [red (i + k), red i] at h
  have := O.inj _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) h
  have h2 : (i + k) ≡ (i + 0) [MOD m] := by simpa [Nat.ModEq] using this
  have h3 := Nat.ModEq.add_left_cancel' i h2
  rw [Nat.ModEq, Nat.mod_eq_of_lt hk, Nat.zero_mod] at h3
  omega
private theorem Obvod.left' (O : Obvod A m c) (i : ℕ) {r : ℝ²} (hr : r ∈ A) :
    0 ≤ kriz (c i) (c (i + 1)) r := by
  by_cases h1 : r = c i
  · rw [h1]; unfold kriz; ring_nf; exact le_rfl
  by_cases h2 : r = c (i + 1)
  · rw [h2]; unfold kriz; ring_nf; exact le_rfl
  exact (O.left i r hr h1 h2).le
private theorem Obvod.sq (O : Obvod A m c) (i : ℕ) :
    (c (i + 1) 0 - c i 0) ^ 2 + (c (i + 1) 1 - c i 1) ^ 2 = 1 := by
  have h := OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.dist_sq
    (c (i + 1)) (c i)
  rw [dist_comm, O.unit i] at h; linarith
private noncomputable def zlom (c : ℕ → ℝ²) (i : ℕ) : ℝ :=
  arccos ((c (i + 1) 0 - c i 0) * (c (i + 2) 0 - c (i + 1) 0) +
    (c (i + 1) 1 - c i 1) * (c (i + 2) 1 - c (i + 1) 1))
private noncomputable def fi (c : ℕ → ℝ²) : ℕ → ℝ
  | 0 => Complex.arg ⟨c 1 1 - c 0 1, -(c 1 0 - c 0 0)⟩
  | j + 1 => fi c j + zlom c j
private theorem zlom_spec (O : Obvod A m c) (i : ℕ) : 0 < zlom c i ∧ zlom c i < π ∧
    cos (zlom c i) = (c (i + 1) 0 - c i 0) * (c (i + 2) 0 - c (i + 1) 0) +
      (c (i + 1) 1 - c i 1) * (c (i + 2) 1 - c (i + 1) 1) ∧
    sin (zlom c i) = (c (i + 1) 0 - c i 0) * (c (i + 2) 1 - c (i + 1) 1) -
      (c (i + 1) 1 - c i 1) * (c (i + 2) 0 - c (i + 1) 0) := by
  have hm := O.three
  have e1 := O.sq i
  have e2 := O.sq (i + 1)
  have hk := O.left i (c (i + 2)) (O.mem _) (O.inj' i 2 (by omega) (by omega))
    (O.inj' (i + 1) 1 (by omega) (by omega))
  rw [show i + 1 + 1 = i + 2 by ring] at e2
  unfold kriz at hk
  set p := c (i + 1) 0 - c i 0
  set q := c (i + 1) 1 - c i 1
  set r := c (i + 2) 0 - c (i + 1) 0 with hr
  set s := c (i + 2) 1 - c (i + 1) 1 with hs
  have hX : 0 < p * s - q * r := by
    have : p * s - q * r = p * (c (i + 2) 1 - c i 1) - q * (c (i + 2) 0 - c i 0) := by
      simp only [p, q, r, s]; ring
    linarith
  have hid : (p * r + q * s) ^ 2 + (p * s - q * r) ^ 2 = 1 := by
    linear_combination (r ^ 2 + s ^ 2) * e1 + e2
  have hlt : (p * r + q * s) ^ 2 < 1 := by nlinarith
  obtain ⟨l1, l2⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hlt)
  have hz : zlom c i = arccos (p * r + q * s) := rfl
  refine ⟨by rw [hz]; exact arccos_pos.2 l2, ?_, by rw [hz, cos_arccos l1.le l2.le], ?_⟩
  · rw [hz]
    refine lt_of_le_of_ne (arccos_le_pi _) fun h => ?_
    rw [arccos_eq_pi] at h; linarith
  · rw [hz, sin_arccos, show 1 - (p * r + q * s) ^ 2 = (p * s - q * r) ^ 2 by linarith,
      sqrt_sq hX.le]
private theorem fi_spec (O : Obvod A m c) (j : ℕ) :
    cos (fi c j) = c (j + 1) 1 - c j 1 ∧ sin (fi c j) = -(c (j + 1) 0 - c j 0) := by
  induction j with
  | zero =>
    have e := O.sq 0
    have hn : ‖(⟨c 1 1 - c 0 1, -(c 1 0 - c 0 0)⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, sqrt_eq_one]
      simp only [zero_add] at e ⊢; linarith
    have h1 := Complex.norm_mul_cos_arg ⟨c 1 1 - c 0 1, -(c 1 0 - c 0 0)⟩
    have h2 := Complex.norm_mul_sin_arg ⟨c 1 1 - c 0 1, -(c 1 0 - c 0 0)⟩
    rw [hn, one_mul] at h1 h2
    exact ⟨h1, h2⟩
  | succ j ih =>
    obtain ⟨-, -, h1, h2⟩ := zlom_spec O j
    have e := O.sq j
    constructor
    · rw [fi, cos_add, ih.1, ih.2, h1, h2]
      linear_combination (c (j + 2) 1 - c (j + 1) 1) * e
    · rw [fi, sin_add, ih.1, ih.2, h1, h2]
      linear_combination -(c (j + 2) 0 - c (j + 1) 0) * e
private theorem pr_fi (O : Obvod A m c) (j : ℕ) (r : ℝ²) :
    pr (fi c j) r = pr (fi c j) (c j) - kriz (c j) (c (j + 1)) r := by
  unfold pr kriz; rw [(fi_spec O j).1, (fi_spec O j).2]; ring
private theorem pr_fi' (O : Obvod A m c) (j : ℕ) : pr (fi c j) (c (j + 1)) = pr (fi c j) (c j) := by
  unfold pr; rw [(fi_spec O j).1, (fi_spec O j).2]; ring
private theorem pr_mix (α β x : ℝ) (p : ℝ²) :
    sin (β - α) * pr x p = sin (β - x) * pr α p + sin (x - α) * pr β p := by
  unfold pr; simp only [sin_sub]; ring
private theorem vrchol (O : Obvod A m c) (j : ℕ) {x : ℝ} (h1 : fi c j ≤ x) (h2 : x ≤ fi c (j + 1))
    {r : ℝ²} (hr : r ∈ A) : pr x r ≤ pr x (c (j + 1)) := by
  obtain ⟨z0, z1, -, -⟩ := zlom_spec O j
  have e : fi c (j + 1) - fi c j = zlom c j := by rw [fi]; ring
  have k1 := O.left' j hr
  have k2 := O.left' (j + 1) hr
  have a1 := pr_fi O j r
  have a2 := pr_fi O (j + 1) r
  have a3 := pr_fi' O j
  have s0 : 0 < sin (fi c (j + 1) - fi c j) := by rw [e]; exact sin_pos_of_pos_of_lt_pi z0 z1
  have s1 : 0 ≤ sin (fi c (j + 1) - x) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have s2 : 0 ≤ sin (x - fi c j) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  refine le_of_mul_le_mul_left ?_ s0
  rw [pr_mix _ _ x r, pr_mix _ _ x (c (j + 1))]
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) s1)
    (mul_le_mul_of_nonneg_left (by linarith) s2)
private theorem vrchol_jediny (O : Obvod A m c) (j : ℕ) {x : ℝ} (h1 : fi c j < x) (h2 : x < fi c (j + 1))
    {r : ℝ²} (hr : r ∈ A) (he : pr x (c (j + 1)) ≤ pr x r) : r = c (j + 1) := by
  have hm := O.three
  obtain ⟨z0, z1, -, -⟩ := zlom_spec O j
  have e : fi c (j + 1) - fi c j = zlom c j := by rw [fi]; ring
  have k1 := O.left' j hr
  have k2 := O.left' (j + 1) hr
  have a1 := pr_fi O j r
  have a2 := pr_fi O (j + 1) r
  have a3 := pr_fi' O j
  have s0 : 0 < sin (fi c (j + 1) - fi c j) := by rw [e]; exact sin_pos_of_pos_of_lt_pi z0 z1
  have s1 : 0 < sin (fi c (j + 1) - x) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s2 : 0 < sin (x - fi c j) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hh := mul_le_mul_of_nonneg_left he s0.le
  rw [pr_mix _ _ x r, pr_mix _ _ x (c (j + 1)), a1, a2, a3] at hh
  by_contra hne
  by_cases h3 : r = c j
  · have := O.left (j + 1) r hr hne (by rw [h3]; exact (O.inj' j 2 (by omega) (by omega)).symm)
    nlinarith [mul_nonneg s1.le k1, mul_pos s2 this]
  · have := O.left j r hr h3 hne
    nlinarith [mul_nonneg s2.le k2, mul_pos s1 this]
private theorem pr_add_two_pi (x : ℝ) (p : ℝ²) : pr (x + 2 * π) p = pr x p := by
  unfold pr; rw [cos_add_two_pi, sin_add_two_pi]
private theorem fi_lt (O : Obvod A m c) (j : ℕ) : fi c j < fi c (j + 1) := by
  rw [fi]; linarith [(zlom_spec O j).1]
private theorem fi_mono (O : Obvod A m c) : StrictMono (fi c) := strictMono_nat_of_lt_succ (fi_lt O)
private theorem otocka (O : Obvod A m c) : fi c m = fi c 0 + 2 * π := by
  have hm := O.three
  have hp := pi_pos
  have p0 : c m = c 0 := by simpa using O.per 0
  have p1 : c (m + 1) = c 1 := by rw [add_comm]; exact O.per 1
  have hang : ((fi c m : ℝ) : Real.Angle) = ((fi c 0 : ℝ) : Real.Angle) :=
    Real.Angle.cos_sin_inj (by rw [(fi_spec O m).1, (fi_spec O 0).1, p0, p1])
      (by rw [(fi_spec O m).2, (fi_spec O 0).2, p0, p1])
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  have hpos := fi_mono O (show 0 < m by omega)
  have k1 : 1 ≤ k := by
    by_contra h
    have : (k:ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
    nlinarith
  have k2 : k ≤ 1 := by
    by_contra h
    have hk2 : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    obtain ⟨z0, z1, -, -⟩ := zlom_spec O 0
    have f1 : fi c 1 = fi c 0 + zlom c 0 := rfl
    set x := fi c 0 + zlom c 0 / 2 with hx
    have hex : ∃ j, x + 2 * π < fi c (j + 1) := ⟨m - 1, by
      rw [Nat.sub_add_cancel (by omega)]; nlinarith⟩
    classical
    set j := Nat.find hex with hj
    have j1 : x + 2 * π < fi c (j + 1) := Nat.find_spec hex
    have jm : j ≤ m - 1 := Nat.find_min' hex (by
      rw [Nat.sub_add_cancel (by omega)]; nlinarith)
    have j0 : 1 ≤ j := by
      by_contra h0
      have : j = 0 := by omega
      rw [this, zero_add, f1] at j1; linarith
    have j2 : fi c j ≤ x + 2 * π := by
      have := Nat.find_min hex (show j - 1 < Nat.find hex by omega)
      rw [Nat.sub_add_cancel j0] at this; exact not_lt.1 this
    have v := vrchol O j j2 j1.le (O.mem 1)
    rw [pr_add_two_pi, pr_add_two_pi] at v
    have := vrchol_jediny O 0 (x := x) (by linarith) (by rw [zero_add, f1]; linarith)
      (O.mem (j + 1)) (by simpa using v)
    rw [zero_add] at this
    have hne := O.inj' 1 j (by omega) (by omega)
    rw [add_comm] at hne
    exact hne this
  have : k = 1 := by omega
  rw [this] at hk; push_cast at hk; linarith
variable (hA : A.Nonempty)
private theorem ngon (O : Obvod A m c) :
    Ngon m (fi c) (fun j => c (j + 1) 0) (fun j => c (j + 1) 1) (oper A hA) where
  mono j _ := (fi_lt O j).le
  turn := otocka O
  stepa j _ := by simp only [(fi_spec O (j + 1)).2]; ring
  stepb j _ := by simp only [(fi_spec O (j + 1)).1]; ring
  closea := by simp only [show m + 1 = 0 + 1 + m by ring, O.per]
  closeb := by simp only [show m + 1 = 0 + 1 + m by ring, O.per]
  supp j _ x hx := by
    show oper A hA x = pr x (c (j + 1))
    exact le_antisymm (Finset.sup'_le hA _ fun r hr => vrchol O j hx.1 hx.2 hr)
      (Finset.le_sup' (pr x) (O.mem _))
private theorem oper_per (x : ℝ) : oper A hA (x + 2 * π) = oper A hA x := by
  unfold oper; congr 1; ext p; exact pr_add_two_pi x p
private theorem pr_le_norm (x : ℝ) (p : ℝ²) : |pr x p| ≤ ‖p‖ := by
  rw [Sirka.pr_eq_inner]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [EuclideanSpace.norm_eq !₂[cos x, sin x]]; simp
private theorem pr_diff (p : ℝ²) (x y : ℝ) : |pr x p - pr y p| ≤ ‖p‖ * |x - y| := by
  have hd : ∀ z, HasDerivAt (fun x => pr x p) (har (p 1) (-p 0) z) z := fun z => har_deriv _ _ z
  have hb : ∀ z ∈ univ, ‖deriv (fun x => pr x p) z‖ ≤ ‖p‖ := fun z _ => by
    rw [(hd z).deriv, Real.norm_eq_abs]
    have := pr_le_norm (z + π / 2) p
    rwa [show pr (z + π / 2) p = har (p 1) (-p 0) z by
      unfold pr har; rw [cos_add_pi_div_two, sin_add_pi_div_two]; ring] at this
  have := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ => (hd z).differentiableAt) hb
    (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using this
private theorem oper_lip : ∃ K : ℝ≥0, LipschitzWith K (oper A hA) := by
  refine ⟨A.sup' hA (fun p => ‖p‖₊), LipschitzWith.of_le_add_mul _ fun x y => ?_⟩
  refine Finset.sup'_le hA _ fun p hp => ?_
  have h1 := (abs_le.1 (pr_diff p x y)).2
  have h2 : pr y p ≤ oper A hA y := Finset.le_sup' (pr y) hp
  have h3 : ‖p‖ ≤ ((A.sup' hA (fun p => ‖p‖₊) : ℝ≥0) : ℝ) := by
    exact_mod_cast Finset.le_sup' (fun p : ℝ² => ‖p‖₊) hp
  rw [Real.dist_eq]
  nlinarith [abs_nonneg (x - y)]
private theorem oper_sirka (x : ℝ) : oper A hA x + oper A hA (x + π) = Sirka.sirka A hA x := by
  have e : ∀ p, pr (x + π) p = -pr x p := fun p => by
    unfold pr; rw [cos_add_pi, sin_add_pi]; ring
  have : oper A hA (x + π) = -A.inf' hA (pr x) := by
    refine le_antisymm (Finset.sup'_le hA _ fun p hp => ?_) ?_
    · rw [e]; exact neg_le_neg (Finset.inf'_le _ hp)
    · obtain ⟨p, hp, h⟩ := Finset.exists_mem_eq_inf' hA (pr x)
      rw [h, ← e]; exact Finset.le_sup' (pr (x + π)) hp
  rw [this]; rfl
private theorem oper_width (x : ℝ) : |oper A hA x + oper A hA (x + π)| ≤ Metric.diam (A : Set ℝ²) := by
  rw [oper_sirka, abs_of_nonneg]
  · exact Sirka.sirka_le A hA x
  · obtain ⟨p, hp⟩ := hA
    exact sub_nonneg.2 ((Finset.inf'_le _ hp).trans (Finset.le_sup' (pr x) hp))
end Rafek
end
section
namespace Rafek
open Real EuclideanGeometry Set MeasureTheory
open scoped NNReal ENNReal
open LemmaS (kriz)
open Sirka (pr)
private theorem t0_meas : MeasurableSet {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1} :=
  ((isClosed_le (f := fun _ : ℝ × ℝ => (0:ℝ)) (g := fun q => q.1) (by fun_prop) (by fun_prop)).inter
    ((isClosed_le (f := fun _ : ℝ × ℝ => (0:ℝ)) (g := fun q => q.2) (by fun_prop) (by fun_prop)).inter
    (isClosed_le (f := fun q : ℝ × ℝ => q.1 + q.2) (g := fun _ => (1:ℝ)) (by fun_prop)
      (by fun_prop)))).measurableSet
private theorem t0_vol : volume {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1} ≤ ENNReal.ofReal (1 / 2) := by
  have hm : MeasurableSet {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1} :=
    t0_meas
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  have hb : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}) ≤
      (Icc (0:ℝ) 1).indicator (fun x => ENNReal.ofReal (1 - x)) x := fun x => by
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · rw [indicator_of_mem hx]
      refine (measure_mono (t := Icc 0 (1 - x)) fun y hy => ?_).trans (by simp)
      exact ⟨hy.2.1, by have := hy.2.2; simp only at this; linarith⟩
    · rw [indicator_of_notMem hx]
      refine (measure_mono_null (t := ∅) (fun y hy => hx ?_) measure_empty).le
      have h1 := hy.1; have h2 := hy.2.1; have h3 := hy.2.2
      simp only at h1 h2 h3
      exact ⟨h1, by linarith⟩
  refine (lintegral_mono hb).trans ?_
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal
    (f := fun x : ℝ => 1 - x) (Continuous.integrableOn_Icc (by fun_prop))
    ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun x hx => sub_nonneg.2 hx.2)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [intervalIntegral.integral_sub (by simp) (by simp)]; norm_num
private theorem tri_vol (a b c : ℝ²) (h : 0 < kriz a b c) :
    volume {q : ℝ² | 0 ≤ kriz a b q ∧ 0 ≤ kriz b c q ∧ 0 ≤ kriz c a q} ≤
      ENNReal.ofReal (kriz a b c / 2) := by
  set M : Matrix (Fin 2) (Fin 2) ℝ := !![b 0 - a 0, c 0 - a 0; b 1 - a 1, c 1 - a 1] with hM
  set L : ℝ² →ₗ[ℝ] ℝ² := Matrix.toLin (PiLp.basisFun 2 ℝ (Fin 2)) (PiLp.basisFun 2 ℝ (Fin 2)) M with hL
  have hdet : LinearMap.det L = kriz a b c := by
    rw [hL, LinearMap.det_toLin, hM, Matrix.det_fin_two_of]; unfold kriz; ring
  have hLa : ∀ (x : ℝ²) (i : Fin 2), L x i = M i 0 * x 0 + M i 1 * x 1 := fun x i => by
    rw [hL, Matrix.toLin_apply]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i <;> simp
  let φ : ℝ² → ℝ × ℝ := fun p => MeasurableEquiv.finTwoArrow (WithLp.ofLp p)
  have hφ : MeasurePreserving φ volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  set T : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1} with hT
  have hTm : MeasurableSet T :=
    t0_meas
  have hsub : {q : ℝ² | 0 ≤ kriz a b q ∧ 0 ≤ kriz b c q ∧ 0 ≤ kriz c a q} ⊆
      (fun q => q + -a) ⁻¹' (L '' (φ ⁻¹' T)) := by
    rintro q ⟨h1, h2, h3⟩
    refine ⟨!₂[kriz c a q / kriz a b c, kriz a b q / kriz a b c], ?_, ?_⟩
    · show φ _ ∈ T
      have : φ !₂[kriz c a q / kriz a b c, kriz a b q / kriz a b c] =
          (kriz c a q / kriz a b c, kriz a b q / kriz a b c) := by
        simp [φ, MeasurableEquiv.finTwoArrow]
      rw [this]
      refine ⟨div_nonneg h3 h.le, div_nonneg h1 h.le, ?_⟩
      show kriz c a q / kriz a b c + kriz a b q / kriz a b c ≤ 1
      rw [← add_div, div_le_one h]
      unfold kriz at *; linarith
    · ext i
      rw [hLa]
      have e : kriz a b c ≠ 0 := h.ne'
      fin_cases i <;> simp [hM] <;> field_simp <;> unfold kriz <;> ring
  refine (measure_mono hsub).trans ?_
  rw [measure_preimage_add_right, Measure.addHaar_image_linearMap, hdet, abs_of_pos h,
    hφ.measure_preimage hTm.nullMeasurableSet]
  refine (mul_le_mul_right t0_vol _).trans ?_
  rw [← ENNReal.ofReal_mul h.le]
  exact ENNReal.ofReal_le_ofReal (by linarith)
variable {A : Finset ℝ²} {m : ℕ} {c : ℕ → ℝ²}
private theorem obal_vlevo (O : Obvod A m c) {q : ℝ²} (hq : q ∈ convexHull ℝ (A : Set ℝ²)) (i : ℕ) :
    0 ≤ kriz (c i) (c (i + 1)) q := by
  have hc : Convex ℝ {q : ℝ² | 0 ≤ kriz (c i) (c (i + 1)) q} := by
    intro x hx y hy a b ha hb hab
    show 0 ≤ kriz _ _ _
    have e : kriz (c i) (c (i + 1)) (a • x + b • y) =
        a * kriz (c i) (c (i + 1)) x + b * kriz (c i) (c (i + 1)) y := by
      have : a = 1 - b := by linarith
      subst this
      unfold kriz; simp; ring
    rw [e]; exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  exact convexHull_min (fun r hr => O.left' i hr) hc hq
private theorem vejir (O : Obvod A m c) {q : ℝ²} (hq : q ∈ convexHull ℝ (A : Set ℝ²)) :
    ∃ j < m, 0 < kriz (c 0) (c (j + 1)) (c (j + 2)) ∧ 0 ≤ kriz (c 0) (c (j + 1)) q ∧
      0 ≤ kriz (c (j + 1)) (c (j + 2)) q ∧ 0 ≤ kriz (c (j + 2)) (c 0) q := by
  have hm := O.three
  have H := obal_vlevo O hq
  have hex : ∃ j, kriz (c 0) (c (j + 2)) q ≤ 0 := by
    refine ⟨m - 3, ?_⟩
    have h1 := H (m - 1)
    have p0 : c m = c 0 := by simpa using O.per 0
    rw [show m - 1 + 1 = m by omega, p0] at h1
    rw [show m - 3 + 2 = m - 1 by omega]
    unfold kriz at *; linarith
  classical
  set j := Nat.find hex with hj
  have h2 : kriz (c 0) (c (j + 2)) q ≤ 0 := Nat.find_spec hex
  have hjm : j ≤ m - 3 := Nat.find_min' hex (by
    have h1 := H (m - 1)
    have p0 : c m = c 0 := by simpa using O.per 0
    rw [show m - 1 + 1 = m by omega, p0] at h1
    rw [show m - 3 + 2 = m - 1 by omega]
    unfold kriz at *; linarith)
  have h1 : 0 ≤ kriz (c 0) (c (j + 1)) q := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0]; exact H 0
    · have := Nat.find_min hex (show j - 1 < Nat.find hex by omega)
      rw [show j - 1 + 2 = j + 1 by omega] at this
      exact (not_le.1 this).le
  have h3 := O.left (j + 1) (c 0) (O.mem 0)
    (by have := O.inj' 0 (j + 1) (by omega) (by omega); rw [zero_add] at this; exact this.symm)
    (by have := O.inj' 0 (j + 2) (by omega) (by omega); rw [zero_add] at this; exact this.symm)
  refine ⟨j, by omega, ?_, h1, H (j + 1), ?_⟩
  · rw [show j + 1 + 1 = j + 2 by ring] at h3; unfold kriz at *; linarith
  · unfold kriz at *; linarith
variable (hA : A.Nonempty)
private theorem soucet (O : Obvod A m c) :
    ∑ j ∈ Finset.range m, kriz (c (j + 1)) (c (j + 2)) (c 0) =
      ∫ x in (0:ℝ)..2 * π, (oper A hA x * oper A hA x - deriv (oper A hA) x * deriv (oper A hA) x) := by
  obtain ⟨K, hK⟩ := oper_lip hA
  have P := ngon hA O
  rw [← sum_eq P hK (oper_per hA) hK (oper_per hA)]
  have e : ∀ j, kriz (c (j + 1)) (c (j + 2)) (c 0) =
      oper A hA (fi c (j + 1)) - pr (fi c (j + 1)) (c 0) := fun j => by
    have h1 := pr_fi O (j + 1) (c 0)
    have h2 : oper A hA (fi c (j + 1)) = pr (fi c (j + 1)) (c (j + 1)) :=
      le_antisymm (Finset.sup'_le hA _ fun r hr => vrchol O j (fi_lt O j).le le_rfl hr)
        (Finset.le_sup' (pr (fi c (j + 1))) (O.mem _))
    rw [h2, h1]; ring
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib]
  have z : ∑ j ∈ Finset.range m, pr (fi c (j + 1)) (c 0) = 0 := by
    have t := Finset.sum_range_sub (fun j => c 0 0 * c (j + 1) 1 - c 0 1 * c (j + 1) 0) m
    simp only [show m + 1 = 0 + 1 + m by ring, O.per, sub_self] at t
    rw [← t]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold pr; rw [(fi_spec O (j + 1)).1, (fi_spec O (j + 1)).2]; ring
  rw [z, sub_zero]
private theorem obsah (O : Obvod A m c) :
    2 * (volume (convexHull ℝ (A : Set ℝ²))).toReal ≤
      (∫ x in (0:ℝ)..2 * π, oper A hA x ^ 2) - ∫ x in (0:ℝ)..2 * π, deriv (oper A hA) x ^ 2 := by
  obtain ⟨K, hK⟩ := oper_lip hA
  have hn : ∀ j, 0 ≤ kriz (c (j + 1)) (c (j + 2)) (c 0) / 2 := fun j =>
    div_nonneg (O.left' (j + 1) (O.mem 0)) (by norm_num)
  have hle : volume (convexHull ℝ (A : Set ℝ²)) ≤
      ∑ j ∈ Finset.range m, ENNReal.ofReal (kriz (c (j + 1)) (c (j + 2)) (c 0) / 2) := by
    classical
    set F : ℕ → Set ℝ² := fun j => if 0 < kriz (c 0) (c (j + 1)) (c (j + 2)) then
      {q | 0 ≤ kriz (c 0) (c (j + 1)) q ∧ 0 ≤ kriz (c (j + 1)) (c (j + 2)) q ∧
        0 ≤ kriz (c (j + 2)) (c 0) q} else ∅ with hF
    have hsub : convexHull ℝ (A : Set ℝ²) ⊆ ⋃ j ∈ Finset.range m, F j := fun q hq => by
      obtain ⟨j, hj, h0, h1⟩ := vejir O hq
      refine mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, ?_⟩
      simp only [hF, if_pos h0]; exact h1
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun j _ => ?_))
    by_cases h0 : 0 < kriz (c 0) (c (j + 1)) (c (j + 2))
    · simp only [hF, if_pos h0]
      refine (tri_vol _ _ _ h0).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      unfold kriz; ring
    · simp only [hF, if_neg h0, measure_empty, zero_le]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hn j] at hle
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ => hn j), ← Finset.sum_div, soucet hA O,
    intervalIntegral.integral_sub (cmul_int hK hK _ _) (dmul_int hK hK _ _)] at this
  simp only [pow_two]; linarith
end Rafek
end
section
namespace Rafek
open Real MeasureTheory intervalIntegral Set
open scoped NNReal
variable {h f : ℝ → ℝ} {K : ℝ≥0} {n : ℕ} {θ a b : ℕ → ℝ}
private theorem osc (hf : LipschitzWith K f) (hp : ∀ x, f (x + 2 * π) = f x) (G : ℝ)
    (hG : ∫ x in (0:ℝ)..2 * π, deriv f x ^ 2 ≤ G) (x y : ℝ) (h1 : x ≤ y) (h2 : y ≤ x + π) :
    |f y - f x| ≤ √(π * G) := by
  have hpi := pi_pos
  have per : Function.Periodic (fun x => deriv f x ^ 2) (2 * π) := fun x => by
    have : deriv f (x + 2 * π) = deriv f x := by
      rw [← deriv_comp_add_const]; congr 1; ext y; exact hp y
    simp only [this]
  have hW : ∫ t in x..y, deriv f t ^ 2 ≤ G := by
    have w := per.intervalIntegral_add_eq 0 x
    rw [zero_add] at w
    have s := integral_add_adjacent_intervals (dsq_int hf x y) (dsq_int hf y (x + 2 * π))
    have p : 0 ≤ ∫ t in y..x + 2 * π, deriv f t ^ 2 :=
      integral_nonneg (by linarith) fun t _ => sq_nonneg _
    linarith
  have hd := (hf.lipschitzOnWith (s := uIcc x y)).absolutelyContinuousOnInterval
  have hI := hd.integral_deriv_eq_sub
  have i1 := hd.intervalIntegrable_deriv
  refine abs_le_sqrt ?_
  have Q : ∀ c : ℝ, 0 ≤ (∫ t in x..y, deriv f t ^ 2) * (c * c) + (2 * (f y - f x)) * c + (y - x) :=
    fun c => by
    have e : (∫ t in x..y, deriv f t ^ 2) * (c * c) + (2 * (f y - f x)) * c + (y - x) =
        ∫ t in x..y, ((c * c) * deriv f t ^ 2 + (2 * c) * deriv f t) + 1 := by
      rw [integral_add (((dsq_int hf x y).const_mul _).add (i1.const_mul _))
          (continuous_const.intervalIntegrable _ _),
        integral_add ((dsq_int hf x y).const_mul _) (i1.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hI]
      simp; ring
    rw [e]
    exact integral_nonneg h1 fun t _ => by nlinarith [sq_nonneg (c * deriv f t + 1)]
  have := discrim_le_zero Q
  unfold discrim at this
  have hn : 0 ≤ ∫ t in x..y, deriv f t ^ 2 := integral_nonneg h1 fun t _ => sq_nonneg _
  nlinarith [mul_le_mul (show y - x ≤ π by linarith) hW hn hpi.le]
private theorem c7_sup (P : Ngon n θ a b h) (hL : LipschitzWith K h) (hp : ∀ x, h (x + 2 * π) = h x) (D : ℝ)
    (hw : ∀ x, |h x + h (x + π)| ≤ D) (E : ℝ)
    (hE : E = π * D ^ 2 / 2 - ((∫ x in (0:ℝ)..2 * π, h x ^ 2) - ∫ x in (0:ℝ)..2 * π, deriv h x ^ 2)) :
    ∃ u v : ℝ, ∀ x, h x - har u v x ≤ D / 2 + √(π * (9 / 8 * E)) / 2 ∧
      D / 2 - √(π * (9 / 8 * E)) / 2 - √(π * E) - (π * D - n) / (2 * π) ≤ h x - har u v x := by
  have hpi := pi_pos
  obtain ⟨u, v, c1, c2, c3⟩ := c6 hL hp D hw E hE
  refine ⟨u, v, fun x => ?_⟩
  have ls := sud_lip hL
  have lq := lic_lip hL
  have lo : LipschitzWith (K + (Real.nnabs u + Real.nnabs v)) (fun y => lic h y - har u v y) :=
    lq.sub (har_lip u v)
  have anti : ∀ x, lic h (x + π) - har u v (x + π) = -(lic h x - har u v x) := fun x => by
    rw [lic_anti hp]; unfold har; rw [cos_add_pi, sin_add_pi]; ring
  have o1 := osc lo (fun x => by
    rw [show x + 2 * π = x + π + π by ring, anti, anti, neg_neg]) _ c2 x (x + π) (by linarith) le_rfl
  rw [anti, abs_le] at o1
  have s1 : sud h x ≤ D / 2 := by unfold sud; linarith [(abs_le.1 (hw x)).2]
  have s2 : D / 2 - √(π * E) - (π * D - n) / (2 * π) ≤ sud h x := by
    have hs : ∫ x in (0:ℝ)..2 * π, sud h x = n := by
      rw [← perim P hL hp]
      have z := int_anti (fun a b => lq.continuous.intervalIntegrable a b) (lic_anti hp)
      have e : ∫ x in (0:ℝ)..2 * π, h x = ∫ x in (0:ℝ)..2 * π, sud h x + lic h x :=
        integral_congr fun x _ => by simp only [sud, lic]; ring
      rw [e, integral_add (ls.continuous.intervalIntegrable _ _)
        (lq.continuous.intervalIntegrable _ _), z, add_zero]
    have ps : Function.Periodic (sud h) π := sud_per hp
    have hs' : ∫ t in x..x + π, sud h t = n / 2 := by
      have w1 := ps.intervalIntegral_add_eq 0 x
      have w2 := ps.intervalIntegral_add_eq 0 π
      have w3 := integral_add_adjacent_intervals (ls.continuous.intervalIntegrable (μ := volume) 0 π)
        (ls.continuous.intervalIntegrable π (2 * π))
      rw [zero_add] at w1 w2
      rw [← two_mul] at w2
      linarith
    have m := integral_mono_on (show x ≤ x + π by linarith)
      (ls.continuous.intervalIntegrable (μ := volume) x (x + π))
      (continuous_const.intervalIntegrable (μ := volume) x (x + π)) (g := fun _ => sud h x + √(π * E))
      fun t ht => by
        have := osc ls (fun x => by rw [show x + 2 * π = x + π + π by ring, sud_per hp, sud_per hp]) _ c3
          x t ht.1 ht.2
        linarith [(abs_le.1 this).2]
    rw [hs', intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at m
    have e : (π * D - n) / (2 * π) = D / 2 - n / 2 / π := by field_simp
    have : n / 2 / π ≤ sud h x + √(π * E) := (div_le_iff₀ hpi).2 (by linarith)
    rw [e]; linarith
  have hh : h x = sud h x + lic h x := by unfold sud lic; ring
  constructor <;> linarith [o1.1, o1.2]
end Rafek
end
section
namespace Rafek
open Real MeasureTheory intervalIntegral Set
open scoped NNReal
private noncomputable def prof (r δ y : ℝ) : ℝ := max 0 (min 1 ((r - y) / δ))
private noncomputable def dst (c x : ℝ) : ℝ := ‖((x - c : ℝ) : AddCircle (2 * π))‖
private theorem prof_nonneg (r δ y : ℝ) : 0 ≤ prof r δ y := le_max_left _ _
private theorem prof_le_one (r δ y : ℝ) : prof r δ y ≤ 1 := max_le zero_le_one (min_le_left _ _)
private theorem prof_one {r δ y : ℝ} (hδ : 0 < δ) (h : y ≤ r - δ) : prof r δ y = 1 := by
  have : 1 ≤ (r - y) / δ := (one_le_div hδ).2 (by linarith)
  simp [prof, this]
private theorem prof_zero {r δ y : ℝ} (hδ : 0 < δ) (h : r ≤ y) : prof r δ y = 0 := by
  have : (r - y) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  unfold prof; exact max_eq_left ((min_le_right _ _).trans this)
private theorem prof_mid {r δ y : ℝ} (hδ : 0 < δ) (h1 : r - δ ≤ y) (h2 : y ≤ r) : prof r δ y = (r - y) / δ := by
  have a : (r - y) / δ ≤ 1 := (div_le_one hδ).2 (by linarith)
  have b : 0 ≤ (r - y) / δ := div_nonneg (by linarith) hδ.le
  simp [prof, a, b]
private theorem prof_abs {r δ : ℝ} (hδ : 0 < δ) (x y : ℝ) : |prof r δ x - prof r δ y| ≤ δ⁻¹ * |x - y| := by
  unfold prof
  have h1 := abs_max_sub_max_le_abs (min 1 ((r - x) / δ)) (min 1 ((r - y) / δ)) 0
  have h2 := abs_min_sub_min_le_max 1 ((r - x) / δ) 1 ((r - y) / δ)
  rw [max_comm 0, max_comm 0]
  refine h1.trans (h2.trans ?_)
  rw [show (r - x) / δ - (r - y) / δ = -(δ⁻¹ * (x - y)) by field_simp; ring, abs_neg, abs_mul,
    abs_of_pos (inv_pos.2 hδ)]
  simp only [sub_self, abs_zero]
  exact max_le (by positivity) le_rfl
private theorem prof_lip {r δ : ℝ} (hδ : 0 < δ) : LipschitzWith (Real.toNNReal δ⁻¹) (prof r δ) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_pos.2 hδ).le]; exact prof_abs hδ x y
private theorem prof_anti {r δ : ℝ} (hδ : 0 < δ) : Antitone (prof r δ) := fun x y h => by
  unfold prof
  exact max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) hδ.le))
private theorem dst_abs (c x y : ℝ) : |dst c x - dst c y| ≤ |x - y| := by
  unfold dst
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← AddCircle.coe_sub, sub_sub_sub_cancel_right]
  exact QuotientAddGroup.norm_mk_le_norm
private theorem dst_per (c x : ℝ) : dst c (x + 2 * π) = dst c x := by
  unfold dst; rw [show x + 2 * π - c = x - c + 2 * π by ring, AddCircle.coe_add_period]
private theorem dst_eq (c y : ℝ) (h : |y| ≤ π) : dst c (y + c) = |y| := by
  unfold dst
  rw [add_sub_cancel_right]
  refine (AddCircle.norm_coe_eq_abs_iff _ two_pi_pos.ne').2 ?_
  rw [abs_of_pos two_pi_pos]; linarith
private noncomputable def lich (c r δ x : ℝ) : ℝ := prof r δ (dst c x)
private theorem lich_lip (c : ℝ) {r δ : ℝ} (hδ : 0 < δ) : LipschitzWith (Real.toNNReal δ⁻¹) (lich c r δ) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_pos.2 hδ).le]
    exact (prof_abs hδ _ _).trans (mul_le_mul_of_nonneg_left (dst_abs c x y) (inv_pos.2 hδ).le)
private theorem lich_per (c r δ x : ℝ) : lich c r δ (x + 2 * π) = lich c r δ x := by
  unfold lich; rw [dst_per]
private theorem even_window (g : ℝ → ℝ) (hg : ∀ u v, IntervalIntegrable g volume u v)
    (p : Function.Periodic g (2 * π)) (c : ℝ) (G : ℝ → ℝ)
    (h1 : ∀ y ∈ Ioo 0 π, g (y + c) = G y) (h2 : ∀ y ∈ Ioo 0 π, g (-y + c) = G y) :
    ∫ x in (0:ℝ)..2 * π, g x = 2 * ∫ y in (0:ℝ)..π, G y := by
  have hpi := pi_pos
  have w := p.intervalIntegral_add_eq 0 (c - π)
  rw [zero_add, show c - π + 2 * π = π + c by ring, show c - π = -π + c by ring] at w
  have ae : ∀ᵐ x : ℝ, x ≠ π := by simp [ae_iff]
  have a1 : ∫ x in c..π + c, g x = ∫ y in (0:ℝ)..π, G y := by
    have := integral_comp_add_right (a := 0) (b := π) g c
    rw [zero_add] at this
    rw [← this]
    refine integral_congr_ae ?_
    filter_upwards [ae] with y hy hm
    rw [uIoc_of_le hpi.le] at hm
    exact h1 y ⟨hm.1, lt_of_le_of_ne hm.2 hy⟩
  have a2 : ∫ x in -π + c..c, g x = ∫ y in (0:ℝ)..π, G y := by
    have e1 := integral_comp_add_right (a := -π) (b := 0) g c
    have e2 := intervalIntegral.integral_comp_neg (a := 0) (b := π) (fun y => g (y + c))
    rw [zero_add] at e1
    rw [neg_zero] at e2
    rw [← e1, ← e2]
    refine integral_congr_ae ?_
    filter_upwards [ae] with y hy hm
    rw [uIoc_of_le hpi.le] at hm
    exact h2 y ⟨hm.1, lt_of_le_of_ne hm.2 hy⟩
  rw [w, ← integral_add_adjacent_intervals (hg (-π + c) c) (hg c (π + c)), a1, a2]; ring
private theorem lich_int (c : ℝ) {r δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ r) (h2 : r ≤ π) :
    ∫ x in (0:ℝ)..2 * π, lich c r δ x = 2 * r - δ := by
  have hL := lich_lip c (r := r) hδ
  rw [even_window _ (fun u v => hL.continuous.intervalIntegrable u v) (lich_per c r δ) c (prof r δ)
    (fun y hy => by unfold lich; rw [dst_eq _ _ (by rw [abs_of_pos hy.1]; exact hy.2.le), abs_of_pos hy.1])
    (fun y hy => by
      unfold lich; rw [dst_eq _ _ (by rw [abs_neg, abs_of_pos hy.1]; exact hy.2.le), abs_neg, abs_of_pos hy.1])]
  have ci := fun u v => (prof_lip (r := r) hδ).continuous.intervalIntegrable (μ := volume) u v
  have p1 : ∫ y in (0:ℝ)..r - δ, prof r δ y = r - δ := by
    rw [integral_congr (g := fun _ => (1:ℝ)) fun y hy => by
      rw [uIcc_of_le (by linarith)] at hy; exact prof_one hδ hy.2]; simp
  have p2 : ∫ y in (r - δ)..r, prof r δ y = δ / 2 := by
    rw [integral_congr (g := fun y => (r - y) / δ) fun y hy => by
      rw [uIcc_of_le (by linarith)] at hy; exact prof_mid hδ hy.1 hy.2]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (by simp) (by simp)]
    simp; field_simp; ring
  have p3 : ∫ y in r..π, prof r δ y = 0 := by
    rw [integral_congr (g := fun _ => (0:ℝ)) fun y hy => by
      rw [uIcc_of_le h2] at hy; exact prof_zero hδ hy.1]; simp
  rw [← integral_add_adjacent_intervals (ci 0 r) (ci r π),
    ← integral_add_adjacent_intervals (ci 0 (r - δ)) (ci (r - δ) r), p1, p2, p3]
  ring
private theorem lich_dsq (c : ℝ) {r δ : ℝ} (hδ : 0 < δ) :
    ∫ x in (0:ℝ)..2 * π, deriv (lich c r δ) x ^ 2 ≤ 2 / δ := by
  have hpi := pi_pos
  have hL := lich_lip c (r := r) hδ
  have hP := prof_lip (r := r) hδ
  have near : ∀ y ∈ Ioo 0 π, ∀ᶠ z in nhds y, z ∈ Ioo 0 π := fun y hy => isOpen_Ioo.mem_nhds hy
  rw [even_window _ (dsq_int hL) (fun x => by
      have : deriv (lich c r δ) (x + 2 * π) = deriv (lich c r δ) x := by
        rw [← deriv_comp_add_const]; congr 1; ext y; exact lich_per c r δ y
      simp only [this]) c (fun y => deriv (prof r δ) y ^ 2) (fun y hy => ?_) (fun y hy => ?_)]
  · have ac := (hP.lipschitzOnWith (s := uIcc 0 π)).absolutelyContinuousOnInterval
    have m : ∫ y in (0:ℝ)..π, deriv (prof r δ) y ^ 2 ≤ ∫ y in (0:ℝ)..π, -δ⁻¹ * deriv (prof r δ) y := by
      refine integral_mono_on hpi.le (dsq_int hP _ _) (ac.intervalIntegrable_deriv.const_mul _) fun y _ => ?_
      have d1 : deriv (prof r δ) y ≤ 0 := (prof_anti hδ).deriv_nonpos
      have d2 := deriv_bdd hP y
      rw [Real.coe_toNNReal _ (inv_pos.2 hδ).le, Real.norm_eq_abs] at d2
      nlinarith [(abs_le.1 d2).1]
    rw [intervalIntegral.integral_const_mul, ac.integral_deriv_eq_sub] at m
    have t1 := prof_le_one r δ 0
    have t2 := prof_nonneg r δ π
    have : -δ⁻¹ * (prof r δ π - prof r δ 0) ≤ δ⁻¹ := by nlinarith [inv_pos.2 hδ]
    rw [div_eq_mul_inv]; linarith
  · have : deriv (lich c r δ) (y + c) = deriv (prof r δ) y := by
      rw [← deriv_comp_add_const]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [near y hy] with z hz
      unfold lich; rw [dst_eq _ _ (by rw [abs_of_pos hz.1]; exact hz.2.le), abs_of_pos hz.1]
    simp only [this]
  · have : deriv (lich c r δ) (-y + c) = -deriv (prof r δ) y := by
      rw [← deriv_comp_add_const]
      have e : (fun x => lich c r δ (x + c)) =ᶠ[nhds (-y)] fun x => prof r δ (-x) := by
        have : Ioo (-π) 0 ∈ nhds (-y) := isOpen_Ioo.mem_nhds ⟨by linarith [hy.2], by linarith [hy.1]⟩
        filter_upwards [this] with z hz
        unfold lich
        rw [dst_eq _ _ (by rw [abs_of_neg hz.2]; linarith [hz.1]), abs_of_neg hz.2]
      rw [e.deriv_eq, deriv_comp_neg, neg_neg]
    simp only [this]; ring
variable {h : ℝ → ℝ} {K : ℝ≥0} {n : ℕ} {θ a b : ℕ → ℝ}
private noncomputable def pocet (n : ℕ) (θ : ℕ → ℝ) (c l : ℝ) : ℕ :=
  ((Finset.range n).filter fun j => dst c (θ (j + 1)) ≤ l).card
private theorem c7_pocet (P : Ngon n θ a b h) (hL : LipschitzWith K h) (hp : ∀ x, h (x + 2 * π) = h x) (D : ℝ)
    (hw : ∀ x, |h x + h (x + π)| ≤ D) (E : ℝ)
    (hE : E = π * D ^ 2 / 2 - ((∫ x in (0:ℝ)..2 * π, h x ^ 2) - ∫ x in (0:ℝ)..2 * π, deriv h x ^ 2))
    (c l δ : ℝ) (hl : 0 ≤ l) (hδ : 0 < δ) :
    (l + δ ≤ π → (pocet n θ c l : ℝ) ≤ D * l + D * δ / 2 + √(9 / 4 * E * (4 / δ + 2 * π))) ∧
    (δ ≤ l → l ≤ π →
      D * l - D * δ / 2 - (π * D - n) - √(9 / 4 * E * (4 / δ + 2 * π)) ≤ (pocet n θ c l : ℝ)) := by
  have cnt : (pocet n θ c l : ℝ) = ∑ j ∈ Finset.range n, if dst c (θ (j + 1)) ≤ l then (1:ℝ) else 0 := by
    unfold pocet; rw [Finset.sum_boole]
  have gen := fun r => c7 P hL hp D hw E hE (lich_lip c (r := r) hδ) (lich_per c r δ)
    (fun x => prof_nonneg _ _ _) (fun x => prof_le_one _ _ _) (2 / δ) (lich_dsq c hδ)
  have e4 : 2 * (2 / δ) = 4 / δ := by ring
  simp only [e4] at gen
  constructor
  · intro h1
    have g := (gen (l + δ)).1
    rw [lich_int c hδ (by linarith) h1] at g
    have : (pocet n θ c l : ℝ) ≤ ∑ j ∈ Finset.range n, lich c (l + δ) δ (θ (j + 1)) := by
      rw [cnt]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with hj
      · exact (prof_one hδ (by linarith)).ge
      · exact prof_nonneg _ _ _
    linarith
  · intro h1 h2
    have g := (gen l).2
    rw [lich_int c hδ h1 h2] at g
    have : ∑ j ∈ Finset.range n, lich c l δ (θ (j + 1)) ≤ (pocet n θ c l : ℝ) := by
      rw [cnt]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with hj
      · exact prof_le_one _ _ _
      · exact (prof_zero hδ (not_le.1 hj).le).le
    linarith
end Rafek
end
section
namespace Rafek
open Real Set MeasureTheory InnerProductGeometry
open scoped NNReal InnerProductSpace EuclideanGeometry
open LemmaS (kriz)
open Sirka (pr)
section abstraktni
variable {h : ℝ → ℝ} {K : ℝ≥0} {n : ℕ} {θ a b : ℕ → ℝ}
private theorem n_le (P : Ngon n θ a b h) (hL : LipschitzWith K h) (hp : ∀ x, h (x + 2 * π) = h x) (D : ℝ)
    (hw : ∀ x, |h x + h (x + π)| ≤ D) : (n:ℝ) ≤ π * D := by
  have lq := lic_lip hL
  have ls := sud_lip hL
  have z := int_anti (fun a b => lq.continuous.intervalIntegrable a b) (lic_anti hp)
  have e : ∫ x in (0:ℝ)..2 * π, h x = ∫ x in (0:ℝ)..2 * π, sud h x + lic h x :=
    intervalIntegral.integral_congr fun x _ => by simp only [sud, lic]; ring
  rw [← perim P hL hp, e, intervalIntegral.integral_add (ls.continuous.intervalIntegrable _ _)
    (lq.continuous.intervalIntegrable _ _), z, add_zero]
  have := intervalIntegral.integral_mono_on two_pi_pos.le
    (ls.continuous.intervalIntegrable (μ := volume) 0 (2 * π)) (g := fun _ => D / 2)
    (continuous_const.intervalIntegrable (μ := volume) 0 (2 * π))
    (fun x _ => by unfold sud; linarith [(abs_le.1 (hw x)).2])
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith
private theorem pocet_le (n : ℕ) (θ : ℕ → ℝ) (c l : ℝ) : pocet n θ c l ≤ n := by
  unfold pocet; exact (Finset.card_filter_le _ _).trans (by simp)
private theorem pocet_unif (P : Ngon n θ a b h) (hL : LipschitzWith K h) (hp : ∀ x, h (x + 2 * π) = h x)
    (D : ℝ) (hD : 0 ≤ D) (hw : ∀ x, |h x + h (x + π)| ≤ D) (E : ℝ)
    (hE : π * D ^ 2 / 2 - ((∫ x in (0:ℝ)..2 * π, h x ^ 2) - ∫ x in (0:ℝ)..2 * π, deriv h x ^ 2) ≤ E)
    (c l δ : ℝ) (hl : 0 ≤ l) (hl' : l ≤ π) (hδ : 0 < δ) :
    |(pocet n θ c l : ℝ) - D * l| ≤ D * δ + (π * D - n) + √(9 / 4 * E * (4 / δ + 2 * π)) := by
  have hpi := pi_pos
  have hn := n_le P hL hp D hw
  have mono : √(9 / 4 * (π * D ^ 2 / 2 - ((∫ x in (0:ℝ)..2 * π, h x ^ 2) -
      ∫ x in (0:ℝ)..2 * π, deriv h x ^ 2)) * (4 / δ + 2 * π)) ≤ √(9 / 4 * E * (4 / δ + 2 * π)) :=
    sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  obtain ⟨u, d⟩ := c7_pocet P hL hp D hw _ rfl c l δ hl hδ
  have s0 := sqrt_nonneg (9 / 4 * E * (4 / δ + 2 * π))
  have dd := mul_nonneg hD hδ.le
  rw [abs_le]
  constructor
  · by_cases h1 : δ ≤ l
    · linarith [d h1 hl']
    · have : D * l ≤ D * δ := mul_le_mul_of_nonneg_left (not_le.1 h1).le hD
      have : (0:ℝ) ≤ pocet n θ c l := Nat.cast_nonneg _
      linarith
  · by_cases h1 : l + δ ≤ π
    · linarith [u h1]
    · have h2 : D * π ≤ D * (l + δ) := mul_le_mul_of_nonneg_left (not_le.1 h1).le hD
      have : (pocet n θ c l : ℝ) ≤ n := by exact_mod_cast pocet_le n θ c l
      linarith
end abstraktni
private noncomputable def sm (x : ℝ) : ℝ² := !₂[cos x, sin x]
private theorem sm_norm (x : ℝ) : ‖sm x‖ = 1 := by
  rw [sm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
private theorem pr_sm (x : ℝ) (p : ℝ²) : pr x p = ⟪p, sm x⟫_ℝ := Sirka.pr_eq_inner x p
private theorem dst_angle (φ x : ℝ) : dst φ x = angle (sm x) (sm φ) := by
  have hp := pi_pos
  set k := round ((2 * π)⁻¹ * (x - φ)) with hk
  set y := x - φ - k * (2 * π) with hy
  have hd : dst φ x = |y| := by unfold dst; rw [AddCircle.norm_eq]
  have hle : |y| ≤ π := by
    have r := abs_sub_round ((2 * π)⁻¹ * (x - φ))
    have e : y = ((2 * π)⁻¹ * (x - φ) - k) * (2 * π) := by rw [hy]; field_simp
    rw [e, abs_mul, abs_of_pos two_pi_pos]
    calc _ ≤ 1 / 2 * (2 * π) := mul_le_mul_of_nonneg_right r two_pi_pos.le
      _ = π := by ring
  have hc : ⟪sm x, sm φ⟫_ℝ = cos |y| := by
    rw [cos_abs, hy, cos_sub_int_mul_two_pi, cos_sub, ← pr_sm]; simp [pr, sm]
  rw [hd, angle, sm_norm, sm_norm, hc, mul_one, div_one, arccos_cos (abs_nonneg _) hle]
variable {A : Finset ℝ²} {m : ℕ} {c : ℕ → ℝ²} (hA : A.Nonempty)
private theorem pr_sub (x : ℝ) (p z : ℝ²) : pr x (p - z) = pr x p - pr x z := by
  unfold pr; simp; ring
private theorem vrchol_mez (O : Obvod A m c) (z : ℝ²) (R r : ℝ) (hR : 0 < R)
    (h1 : ∀ x, oper A hA x - pr x z ≤ R) (h2 : ∀ x, r ≤ oper A hA x - pr x z) (j : ℕ) :
    r ≤ pr (fi c (j + 1)) (c (j + 1) - z) ∧ ‖c (j + 1) - z‖ ≤ R := by
  have hp := pi_pos
  set w := c (j + 1) - z with hw
  set x := fi c (j + 1) with hx
  have hh : oper A hA x = pr x (c (j + 1)) :=
    le_antisymm (Finset.sup'_le hA _ fun r hr => vrchol O j (fi_lt O j).le le_rfl hr)
      (Finset.le_sup' (pr x) (O.mem _))
  have hr : r ≤ pr x w := by rw [hw, pr_sub, ← hh]; exact h2 x
  have hwR : ‖w‖ ≤ R := by
    by_cases h0 : w = 0
    · rw [h0, norm_zero]; exact hR.le
    have hn : 0 < ‖w‖ := norm_pos_iff.2 h0
    set y := Complex.arg ⟨w 0, w 1⟩ with hy
    have nn : ‖(⟨w 0, w 1⟩ : ℂ)‖ = ‖w‖ := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
    have e1 := Complex.norm_mul_cos_arg ⟨w 0, w 1⟩
    have e2 := Complex.norm_mul_sin_arg ⟨w 0, w 1⟩
    rw [nn, ← hy] at e1 e2
    simp only at e1 e2
    have : pr y w = ‖w‖ := by
      unfold pr
      linear_combination -cos y * e1 - sin y * e2 + ‖w‖ * sin_sq_add_cos_sq y
    rw [← this, hw, pr_sub]
    exact (sub_le_sub_right (Finset.le_sup' (pr y) (O.mem (j + 1))) _).trans (h1 y)
  exact ⟨hr, hwR⟩
private theorem vrchol_poloha (O : Obvod A m c) (z : ℝ²) (R r η : ℝ) (hR : 0 < R)
    (h1 : ∀ x, oper A hA x - pr x z ≤ R) (h2 : ∀ x, r ≤ oper A hA x - pr x z)
    (hη0 : 0 ≤ η) (hη : η ≤ π / 2) (hc : cos η * R ≤ r) (j : ℕ) :
    angle (c (j + 1) - z) (sm (fi c (j + 1))) ≤ η := by
  have hp := pi_pos
  obtain ⟨hr, hwR⟩ := vrchol_mez hA O z R r hR h1 h2 j
  set w := c (j + 1) - z with hw
  set x := fi c (j + 1) with hx
  have c0 : 0 ≤ cos η := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hη
  rw [← arccos_cos hη0 (by linarith : η ≤ π), angle, sm_norm, mul_one, ← pr_sm]
  refine arccos_le_arccos ?_
  by_cases h0 : ‖w‖ = 0
  · have : pr x w = 0 := by
      have := pr_le_norm x w; rw [h0] at this; exact abs_nonpos_iff.1 this
    rw [h0, div_zero]
    by_contra hne
    nlinarith [mul_pos (not_le.1 hne) hR]
  · have hn : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    rw [le_div_iff₀ hn]
    exact (mul_le_mul_of_nonneg_left hwR c0).trans (hc.trans hr)
private noncomputable def pocetP (V : Finset ℝ²) (z : ℝ²) (φ l : ℝ) : ℕ := by
  classical exact (V.filter fun v => angle (v - z) (sm φ) ≤ l).card
private theorem pocetP_eq (O : Obvod A m c) (V : Finset ℝ²) (hV : ∀ x, x ∈ V ↔ ∃ i < m, c i = x)
    (z : ℝ²) (φ l : ℝ) [DecidablePred fun j => angle (c (j + 1) - z) (sm φ) ≤ l] :
    pocetP V z φ l = ((Finset.range m).filter fun j => angle (c (j + 1) - z) (sm φ) ≤ l).card := by
  classical
  have hm := O.three
  unfold pocetP
  symm
  refine Finset.card_bij (fun j _ => c (j + 1)) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    refine Finset.mem_filter.2 ⟨(hV _).2 ?_, hj.2⟩
    rcases Nat.lt_or_ge (j + 1) m with h | h
    · exact ⟨j + 1, h, rfl⟩
    · exact ⟨0, by omega, by rw [show j + 1 = 0 + m by omega, O.per]⟩
  · intro i hi j hj h
    rw [Finset.mem_filter, Finset.mem_range] at hi hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hl | hl
    · exact O.inj' (i + 1) (j - i) (by omega) (by omega)
        (by rw [show i + 1 + (j - i) = j + 1 by omega]; exact h.symm)
    · exact O.inj' (j + 1) (i - j) (by omega) (by omega)
        (by rw [show j + 1 + (i - j) = i + 1 by omega]; exact h)
  · intro v hv
    obtain ⟨hv, ha⟩ := Finset.mem_filter.1 hv
    obtain ⟨i, hi, rfl⟩ := (hV v).1 hv
    have key : ∃ j < m, c (j + 1) = c i := by
      rcases Nat.eq_zero_or_pos i with h | h
      · exact ⟨m - 1, by omega, by rw [show m - 1 + 1 = 0 + m by omega, O.per, h]⟩
      · exact ⟨i - 1, by omega, by rw [show i - 1 + 1 = i by omega]⟩
    obtain ⟨j, hj, he⟩ := key
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, by rw [he]; exact ha⟩, he⟩
private theorem sevreni (O : Obvod A m c) (V : Finset ℝ²) (hV : ∀ x, x ∈ V ↔ ∃ i < m, c i = x) (z : ℝ²)
    (η : ℝ) (hη : ∀ j, angle (c (j + 1) - z) (sm (fi c (j + 1))) ≤ η) (φ l : ℝ) :
    pocet m (fi c) φ (l - η) ≤ pocetP V z φ l ∧ pocetP V z φ l ≤ pocet m (fi c) φ (l + η) := by
  classical
  rw [pocetP_eq O V hV]
  unfold pocet
  constructor
  · refine Finset.card_le_card (Finset.monotone_filter_right _ fun j _ hj => ?_)
    rw [dst_angle] at hj
    have := angle_le_angle_add_angle (c (j + 1) - z) (sm (fi c (j + 1))) (sm φ)
    linarith [hη j]
  · refine Finset.card_le_card (Finset.monotone_filter_right _ fun j _ hj => ?_)
    rw [dst_angle]
    have := angle_le_angle_add_angle (sm (fi c (j + 1))) (c (j + 1) - z) (sm φ)
    rw [angle_comm (sm (fi c (j + 1))) (c (j + 1) - z)] at this
    linarith [hη j]
end Rafek
end
section
namespace Rafek
open Real Set MeasureTheory InnerProductGeometry Metric
open scoped NNReal InnerProductSpace EuclideanGeometry
open Sirka (pr)
private theorem zaver_obvod (A V : Finset ℝ²) (hA : A.Nonempty) (m : ℕ) (c : ℕ → ℝ²) (O : Obvod A m c)
    (hV : ∀ x, x ∈ V ↔ ∃ i < m, c i = x) (hD : 0 < diam (A : Set ℝ²))
    (hm : π * diam (A : Set ℝ²) - 1 < m) (E : ℝ)
    (hE : π * diam (A : Set ℝ²) ^ 2 / 2 - 2 * (volume (convexHull ℝ (A : Set ℝ²))).toReal ≤ E) :
    ∃ z : ℝ²,
      (∀ v ∈ V, diam (A : Set ℝ²) / 2 - (2 * √(π * E) + 1) ≤ ‖v - z‖ ∧
        ‖v - z‖ ≤ diam (A : Set ℝ²) / 2 + (2 * √(π * E) + 1)) ∧
      ∀ δ, 0 < δ → ∀ φ l, 0 ≤ l → l ≤ π →
        |(pocet m (fi c) φ l : ℝ) - diam (A : Set ℝ²) * l| ≤
          diam (A : Set ℝ²) * δ + 1 + √(9 / 4 * E * (4 / δ + 2 * π)) ∧
        |(pocetP V z φ l : ℝ) - diam (A : Set ℝ²) * l| ≤ diam (A : Set ℝ²) * δ + 1 +
          √(9 / 4 * E * (4 / δ + 2 * π)) +
          2 * diam (A : Set ℝ²) * (π * √(2 * (2 * √(π * E) + 1) / diam (A : Set ℝ²))) := by
  classical
  set D := diam (A : Set ℝ²) with hDd
  have hpi := pi_pos
  obtain ⟨K, hK⟩ := oper_lip hA
  have P := ngon hA O
  have hp := oper_per hA
  have hw := oper_width hA
  rw [← hDd] at hw
  have hF := obsah hA O
  set E0 := π * D ^ 2 / 2 - ((∫ x in (0:ℝ)..2 * π, oper A hA x ^ 2) -
    ∫ x in (0:ℝ)..2 * π, deriv (oper A hA) x ^ 2) with hE0
  have hEE : E0 ≤ E := by linarith
  have hn := n_le P hK hp D hw
  set ρ := 2 * √(π * E) + 1 with hρ
  have hρ1 : 1 ≤ ρ := by linarith [sqrt_nonneg (π * E)]
  obtain ⟨u, v, huv⟩ := c7_sup P hK hp D hw E0 hE0
  set z : ℝ² := !₂[u, v] with hz
  have hzx : ∀ x, pr x z = har u v x := fun x => by simp [pr, har, hz]
  have r1 : √(π * (9 / 8 * E0)) ≤ 2 * √(π * E) := by
    have : (2:ℝ) = √4 := by rw [show (4:ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    rw [this, ← sqrt_mul (by norm_num)]
    by_cases h0 : 0 ≤ E0
    · exact sqrt_le_sqrt (by nlinarith [mul_nonneg hpi.le h0, mul_le_mul_of_nonneg_left hEE hpi.le])
    · rw [sqrt_eq_zero_of_nonpos (by nlinarith [not_le.1 h0])]; exact sqrt_nonneg _
  have r2 : √(π * E0) ≤ √(π * E) := sqrt_le_sqrt (mul_le_mul_of_nonneg_left hEE hpi.le)
  have r3 : (π * D - m) / (2 * π) ≤ 1 := by
    rw [div_le_one two_pi_pos]; linarith [pi_gt_three]
  have b1 : ∀ x, oper A hA x - pr x z ≤ D / 2 + ρ := fun x => by
    rw [hzx]; have := (huv x).1; linarith [sqrt_nonneg (π * E)]
  have b2 : ∀ x, D / 2 - ρ ≤ oper A hA x - pr x z := fun x => by
    rw [hzx]; have := (huv x).2; linarith
  have hR : 0 < D / 2 + ρ := by linarith
  have hidx : ∀ v ∈ V, ∃ j, c (j + 1) = v := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := (hV v).1 hv
    exact ⟨i + m - 1, by rw [show i + m - 1 + 1 = i + m by omega, O.per]⟩
  refine ⟨z, fun v hv => ?_, fun δ hδ φ l hl hl' => ?_⟩
  · obtain ⟨j, rfl⟩ := hidx v hv
    obtain ⟨h1, h2⟩ := vrchol_mez hA O z _ _ hR b1 b2 j
    exact ⟨h1.trans ((le_abs_self _).trans (pr_le_norm _ _)), h2⟩
  · have U := fun l hl hl' => pocet_unif P hK hp D hD.le hw E hEE φ l δ hl hl' hδ
    set S := √(9 / 4 * E * (4 / δ + 2 * π)) with hS
    have S0 : 0 ≤ S := sqrt_nonneg _
    have dd := mul_nonneg hD.le hδ.le
    set η := π * √(2 * ρ / D) with hη
    have η0 : 0 ≤ η := by positivity
    have dη := mul_nonneg hD.le η0
    have hle : (pocetP V z φ l : ℝ) ≤ m := by
      rw [pocetP_eq O V hV]
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    have h0 : (0:ℝ) ≤ pocetP V z φ l := Nat.cast_nonneg _
    have hDl : D * l ≤ D * π := mul_le_mul_of_nonneg_left hl' hD.le
    have hDl0 := mul_nonneg hD.le hl
    refine ⟨(U l hl hl').trans (by linarith), ?_⟩
    by_cases h2 : η ≤ π / 2
    · have hcos : cos η * (D / 2 + ρ) ≤ D / 2 - ρ := by
        have q := Real.cos_le_one_sub_mul_cos_sq (x := η) (by rw [abs_of_nonneg η0]; linarith)
        have e : 2 / π ^ 2 * η ^ 2 = 4 * ρ / D := by
          rw [hη, mul_pow, sq_sqrt (by positivity)]; field_simp; ring
        rw [e] at q
        have e2 : (1 - 4 * ρ / D) * (D / 2 + ρ) = D / 2 - ρ - 4 * ρ ^ 2 / D := by field_simp; ring
        have e3 : 0 ≤ 4 * ρ ^ 2 / D := by positivity
        have := mul_le_mul_of_nonneg_right q hR.le
        linarith
      have G := vrchol_poloha hA O z _ _ η hR b1 b2 η0 h2 hcos
      obtain ⟨g1, g2⟩ := sevreni O V hV z η G φ l
      have g1 : (pocet m (fi c) φ (l - η) : ℝ) ≤ pocetP V z φ l := by exact_mod_cast g1
      have g2 : (pocetP V z φ l : ℝ) ≤ pocet m (fi c) φ (l + η) := by exact_mod_cast g2
      rw [abs_le]
      constructor
      · by_cases h3 : η ≤ l
        · have := (abs_le.1 (U (l - η) (by linarith) (by linarith))).1
          rw [mul_sub] at this; linarith
        · have := mul_le_mul_of_nonneg_left (not_le.1 h3).le hD.le
          linarith
      · by_cases h3 : l + η ≤ π
        · have := (abs_le.1 (U (l + η) (by linarith) h3)).2
          rw [mul_add] at this; linarith
        · have := mul_le_mul_of_nonneg_left (not_le.1 h3).le hD.le
          rw [mul_add] at this; linarith
    · have h3 := mul_le_mul_of_nonneg_left (not_le.1 h2).le hD.le
      rw [abs_le]; constructor <;> linarith
private theorem zaver (C : ℝ) (hC : 0 ≤ C) : ∃ K : ℝ, ∀ A : Finset ℝ², 65 ≤ A.card →
    let D := diam (A : Set ℝ²)
    let V := A.filter (∃ q ∈ A, dist · q = D)
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) →
    (∀ v ∈ V, 2 ≤ (V.filter (dist v · = 1)).card) →
    π * D - 1 < V.card →
    π * D ^ 2 / 4 - C * D ≤ (volume (convexHull ℝ (A : Set ℝ²))).toReal →
    ∃ (c : ℕ → ℝ²) (z : ℝ²), Obvod A V.card c ∧ (∀ x, x ∈ V ↔ ∃ i < V.card, c i = x) ∧
      (∀ v ∈ V, |‖v - z‖ - D / 2| ≤ K * D ^ (1 / 2 : ℝ)) ∧
      ∀ φ l, 0 ≤ l → l ≤ π →
        |(pocet V.card (fi c) φ l : ℝ) - D * l| ≤ K * D ^ (2 / 3 : ℝ) ∧
        |(pocetP V z φ l : ℝ) - D * l| ≤ K * D ^ (3 / 4 : ℝ) := by
  have hpi := pi_pos
  set R := 2 * √(π * (2 * C)) + 1 with hR
  have hR1 : 1 ≤ R := by linarith [sqrt_nonneg (π * (2 * C))]
  refine ⟨R + 2 + √(47 * C) + 2 * π * √(2 * R), ?_⟩
  intro A hcard D V hsep hdeg hm hF
  obtain ⟨-, -, -, -, h3, c, hper, hinj, hmem, hc⟩ := LemmaS.lemmaS A hcard hsep hdeg
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  have hD2 : 2 ≤ D :=
    OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.diam_ge_two
      A hcard hsep
  have O : Obvod A V.card c := ⟨h3, Sirka.c_mem A V V.card (lt_of_lt_of_le (by norm_num) h3) c hper hmem
    (Finset.filter_subset _ _), hper, hinj, fun i => (hc i).1, fun i => (hc i).2⟩
  obtain ⟨z, hz, hcnt⟩ := zaver_obvod A V hA V.card c O hmem (by linarith) hm (2 * C * D)
    (by linarith)
  set t := D ^ (1 / 12 : ℝ) with ht
  have hD0 : 0 ≤ D := by linarith
  have t1 : 1 ≤ t := one_le_rpow (by linarith) (by norm_num)
  have t0 : 0 < t := by linarith
  have pw : ∀ k : ℕ, t ^ k = D ^ ((k:ℝ) / 12) := fun k => by
    rw [ht, ← rpow_natCast, ← rpow_mul hD0]; congr 1; ring
  have p12 : t ^ 12 = D := by rw [pw]; norm_num
  have p6 : D ^ (1 / 2 : ℝ) = t ^ 6 := by rw [pw]; norm_num
  have p8 : D ^ (2 / 3 : ℝ) = t ^ 8 := by rw [pw]; norm_num
  have p9 : D ^ (3 / 4 : ℝ) = t ^ 9 := by rw [pw]; norm_num
  rw [p6, p8, p9]
  change ∀ v ∈ V, D / 2 - _ ≤ ‖v - z‖ ∧ ‖v - z‖ ≤ D / 2 + _ at hz
  have k6 : 1 ≤ t ^ 6 := one_le_pow₀ t1
  have k89 : t ^ 8 ≤ t ^ 9 := pow_le_pow_right₀ t1 (by norm_num)
  have k8 : 1 ≤ t ^ 8 := one_le_pow₀ t1
  have hρ : 2 * √(π * (2 * C * D)) + 1 ≤ R * t ^ 6 := by
    have : √(π * (2 * C * D)) = √(π * (2 * C)) * t ^ 6 := by
      rw [← p12, show π * (2 * C * t ^ 12) = π * (2 * C) * (t ^ 6) ^ 2 by ring,
        sqrt_mul (by positivity), sqrt_sq (by positivity)]
    rw [this, hR]; nlinarith
  have s47 : √(9 / 4 * (2 * C * D) * (4 / (1 / t ^ 4) + 2 * π)) ≤ √(47 * C) * t ^ 8 := by
    have h4 : 1 ≤ t ^ 4 := one_le_pow₀ t1
    rw [show √(47 * C) * t ^ 8 = √(47 * C * (t ^ 8) ^ 2) by
      rw [sqrt_mul (show 0 ≤ 47 * C by positivity) ((t ^ 8) ^ 2), sqrt_sq (by positivity)]]
    refine sqrt_le_sqrt ?_
    have h5 : 4 / (1 / t ^ 4) + 2 * π ≤ 94 / 9 * t ^ 4 := by
      rw [div_div_eq_mul_div, div_one]; nlinarith [pi_lt_d2]
    calc 9 / 4 * (2 * C * D) * (4 / (1 / t ^ 4) + 2 * π)
        ≤ 9 / 4 * (2 * C * D) * (94 / 9 * t ^ 4) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = 47 * C * (t ^ 8) ^ 2 := by rw [← p12]; ring
  have hη : 2 * D * (π * √(2 * (2 * √(π * (2 * C * D)) + 1) / D)) ≤ 2 * π * √(2 * R) * t ^ 9 := by
    have h1 : √(2 * (2 * √(π * (2 * C * D)) + 1) / D) ≤ √(2 * R) / t ^ 3 := by
      rw [show √(2 * R) / t ^ 3 = √(2 * R / (t ^ 3) ^ 2) by
        rw [sqrt_div (by positivity), sqrt_sq (by positivity)]]
      refine sqrt_le_sqrt ?_
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      calc 2 * (2 * √(π * (2 * C * D)) + 1) * (t ^ 3) ^ 2 ≤ 2 * (R * t ^ 6) * (t ^ 3) ^ 2 := by gcongr
        _ = 2 * R * D := by rw [← p12]; ring
    calc 2 * D * (π * √(2 * (2 * √(π * (2 * C * D)) + 1) / D))
        ≤ 2 * D * (π * (√(2 * R) / t ^ 3)) := by gcongr
      _ = 2 * π * √(2 * R) * t ^ 9 := by rw [← p12]; field_simp
  have q1 := sqrt_nonneg (47 * C)
  have q2 : 0 ≤ 2 * π * √(2 * R) := by positivity
  have hδ : D * (1 / t ^ 4) = t ^ 8 := by rw [← p12]; field_simp
  have w6 := mul_nonneg q1 (zero_le_one.trans k6)
  have w6' := mul_nonneg q2 (zero_le_one.trans k6)
  have w8 := mul_nonneg q2 (zero_le_one.trans k8)
  have w8' : 0 ≤ R * t ^ 8 := by positivity
  have w9 := mul_le_mul_of_nonneg_left k89 q1
  have w9' : 0 ≤ R * t ^ 9 := by positivity
  have w2 : 0 ≤ R * t ^ 6 := by positivity
  have e6 : (R + 2 + √(47 * C) + 2 * π * √(2 * R)) * t ^ 6 =
    R * t ^ 6 + 2 * t ^ 6 + √(47 * C) * t ^ 6 + 2 * π * √(2 * R) * t ^ 6 := by ring
  have e8 : (R + 2 + √(47 * C) + 2 * π * √(2 * R)) * t ^ 8 =
    R * t ^ 8 + 2 * t ^ 8 + √(47 * C) * t ^ 8 + 2 * π * √(2 * R) * t ^ 8 := by ring
  have e9 : (R + 2 + √(47 * C) + 2 * π * √(2 * R)) * t ^ 9 =
    R * t ^ 9 + 2 * t ^ 9 + √(47 * C) * t ^ 9 + 2 * π * √(2 * R) * t ^ 9 := by ring
  refine ⟨c, z, O, hmem, fun v hv => ?_, fun φ l hl hl' => ?_⟩
  · obtain ⟨h1, h2⟩ := hz v hv
    rw [abs_le, e6]
    exact ⟨by linarith only [h1, hρ, k6, w6, w6'], by linarith only [h2, hρ, k6, w6, w6']⟩
  · obtain ⟨h1, h2⟩ := hcnt (1 / t ^ 4) (by positivity) φ l hl hl'
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · change D * _ + 1 + _ ≤ _
      rw [hδ, e8]; linarith only [s47, k8, w8, w8']
    · change D * _ + 1 + _ + 2 * D * _ ≤ _
      rw [hδ, e9]; linarith only [s47, hη, k8, k89, w9, w9']
end Rafek
end
section
open Set Metric MeasureTheory Real
open scoped ENNReal InnerProductSpace
namespace Bunky
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private noncomputable def R : ℝ := 1 / √3
private noncomputable def lam : ℝ := 1 / 6 - √3 / (4 * π)
private noncomputable def w (a : ℝ) : ℝ := π / 6 * (2 * R - a) / (2 * R - 1)
private theorem R_pos : 0 < R := by unfold R; positivity
private theorem R_sq : R ^ 2 = 1 / 3 := by
  unfold R; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
private theorem R_gt : 1 / 2 < R := by
  by_contra h; push Not at h; nlinarith [R_sq, R_pos]
private theorem R_lt : R < 7 / 12 := by
  by_contra h; push Not at h; nlinarith [R_sq, R_pos]
private theorem meas_le_lt {α : Type*} [MeasurableSpace α] {f g f' g' : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hf' : Measurable f') (hg' : Measurable g') :
    MeasurableSet {z | f z ≤ g z ∧ f' z < g' z} :=
  (measurableSet_le hf hg).inter (measurableSet_lt hf' hg')
private theorem meas_lt_lt {α : Type*} [MeasurableSpace α] {f g f' g' : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hf' : Measurable f') (hg' : Measurable g') :
    MeasurableSet {z | f z < g z ∧ f' z < g' z} :=
  (measurableSet_lt hf hg).inter (measurableSet_lt hf' hg')
private theorem inner_coord (x y : E2) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]
  ring
private theorem norm_sq_coord (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_coord]; ring
private theorem rot (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    MeasurePreserving (fun y : E2 => (c * y 0 + s * y 1, -s * y 0 + c * y 1)) volume volume := by
  set M : Matrix (Fin 2) (Fin 2) ℝ := !![c, s; -s, c] with hM
  have hdet : M.det = 1 := by rw [hM, Matrix.det_fin_two_of]; linear_combination h
  have hmap : Measure.map (Matrix.toLin' M) volume = volume := by
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hdet]; norm_num), hdet]; simp
  have h1 : MeasurePreserving (Matrix.toLin' M) (volume : Measure (Fin 2 → ℝ)) volume :=
    ⟨(LinearMap.continuous_of_finiteDimensional _).measurable, hmap⟩
  have h2 : MeasurePreserving
      (fun y : E2 => MeasurableEquiv.finTwoArrow (Matrix.toLin' M (WithLp.ofLp y))) volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (h1.comp (PiLp.volume_preserving_ofLp (Fin 2)))
  have e : (fun y : E2 => (c * y 0 + s * y 1, -s * y 0 + c * y 1))
      = fun y : E2 => MeasurableEquiv.finTwoArrow (Matrix.toLin' M (WithLp.ofLp y)) := by
    funext y
    simp [hM, MeasurableEquiv.finTwoArrow, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  rw [e]; exact h2
private theorem cap_one : ∫ t in (1 / 2 : ℝ)..R, 2 * √(R ^ 2 - t ^ 2) = π / 18 - √3 / 12 := by
  have hs : R * sin (π / 3) = 1 / 2 := by
    rw [sin_pi_div_three]; unfold R; field_simp
  have key : ∫ φ in (π / 3)..(π / 2), 2 * √(R ^ 2 - (R * sin φ) ^ 2) * (R * cos φ)
      = ∫ t in (R * sin (π / 3))..(R * sin (π / 2)), 2 * √(R ^ 2 - t ^ 2) :=
    intervalIntegral.integral_comp_mul_deriv (f := fun φ => R * sin φ) (f' := fun φ => R * cos φ)
      (g := fun t => 2 * √(R ^ 2 - t ^ 2))
      (fun x _ => (hasDerivAt_sin x).const_mul R) (by fun_prop) (by fun_prop)
  rw [hs, sin_pi_div_two, mul_one] at key
  rw [← key]
  have e : ∀ φ ∈ uIcc (π / 3) (π / 2),
      2 * √(R ^ 2 - (R * sin φ) ^ 2) * (R * cos φ) = 2 * R ^ 2 * cos φ ^ 2 := by
    intro φ hφ
    rw [uIcc_of_le (by linarith [pi_pos])] at hφ
    have hc : 0 ≤ cos φ := cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, pi_pos], hφ.2⟩
    have : R ^ 2 - (R * sin φ) ^ 2 = (R * cos φ) ^ 2 := by
      linear_combination (-(R ^ 2)) * sin_sq_add_cos_sq φ
    rw [this, Real.sqrt_sq (mul_nonneg R_pos.le hc)]; ring
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul, integral_cos_sq, R_sq,
    cos_pi_div_two, sin_pi_div_two, cos_pi_div_three, sin_pi_div_three]
  ring
private theorem cap_chord (c : ℝ) (h1 : 1 / 2 ≤ c) (h2 : c ≤ R) :
    ∫ t in c..R, 2 * √(R ^ 2 - t ^ 2) ≤ (R - c) / (R - 1 / 2) * (π / 18 - √3 / 12) := by
  set g : ℝ → ℝ := fun t => 2 * √(R ^ 2 - t ^ 2) with hg
  have hgc : Continuous g := by fun_prop
  have hi : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b => hgc.intervalIntegrable a b
  have hanti : ∀ s t : ℝ, 0 ≤ s → s ≤ t → g t ≤ g s := fun s t hs hst =>
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) (by norm_num)
  have I1 : (c - 1 / 2) * g c ≤ ∫ t in (1 / 2 : ℝ)..c, g t := by
    have := intervalIntegral.integral_mono_on h1 (intervalIntegrable_const (c := g c)) (hi _ _)
      (fun x hx => hanti x c (by linarith [hx.1]) hx.2)
    rwa [intervalIntegral.integral_const, smul_eq_mul] at this
  have I2 : ∫ t in c..R, g t ≤ (R - c) * g c := by
    have := intervalIntegral.integral_mono_on h2 (hi _ _) (intervalIntegrable_const (c := g c))
      (fun x hx => hanti c x (by linarith) hx.1)
    rwa [intervalIntegral.integral_const, smul_eq_mul] at this
  have hsum : (∫ t in (1 / 2 : ℝ)..c, g t) + ∫ t in c..R, g t = π / 18 - √3 / 12 := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]; exact cap_one
  have hR := R_gt
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  have e1 := mul_le_mul_of_nonneg_left I1 (sub_nonneg.mpr h2)
  have e2 := mul_le_mul_of_nonneg_left I2 (sub_nonneg.mpr h1)
  nlinarith
private theorem usec_rovina (c : ℝ) (_h1 : 1 / 2 ≤ c) (h2 : c ≤ R) :
    volume {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2 ∧ c < z.1}
      ≤ ENNReal.ofReal (∫ t in c..R, 2 * √(R ^ 2 - t ^ 2)) := by
  have hmeas : MeasurableSet {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2 ∧ c < z.1} :=
    meas_le_lt (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hsec : ∀ s : ℝ, volume (Prod.mk s ⁻¹' {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2 ∧ c < z.1})
      ≤ (Ioc c R).indicator (fun s => ENNReal.ofReal (2 * √(R ^ 2 - s ^ 2))) s := fun s => by
    by_cases hs : s ∈ Ioc c R
    · rw [Set.indicator_of_mem hs]
      refine (measure_mono (t := Icc (-√(R ^ 2 - s ^ 2)) (√(R ^ 2 - s ^ 2))) fun t ht => ?_).trans ?_
      · have h : s ^ 2 + t ^ 2 ≤ R ^ 2 := ht.1
        exact abs_le.mp (Real.abs_le_sqrt (by linarith))
      · rw [Real.volume_Icc]; apply le_of_eq; congr 1; ring
    · rw [Set.indicator_of_notMem hs]
      have : Prod.mk s ⁻¹' {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2 ∧ c < z.1} = ∅ :=
        Set.eq_empty_of_forall_notMem fun t ht => hs ⟨ht.2, by
          have h : s ^ 2 + t ^ 2 ≤ R ^ 2 := ht.1
          by_contra hlt; push Not at hlt
          nlinarith [sq_nonneg t, R_pos]⟩
      rw [this, measure_empty]
  have hint : Integrable (fun s => 2 * √(R ^ 2 - s ^ 2)) (volume.restrict (Ioc c R)) :=
    (by fun_prop : Continuous fun s : ℝ => 2 * √(R ^ 2 - s ^ 2)).integrableOn_Ioc
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc c R)] fun s => 2 * √(R ^ 2 - s ^ 2) :=
    ae_of_all _ fun s => by positivity
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  calc ∫⁻ s, volume (Prod.mk s ⁻¹' {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2 ∧ c < z.1})
      ≤ ∫⁻ s, (Ioc c R).indicator (fun s => ENNReal.ofReal (2 * √(R ^ 2 - s ^ 2))) s :=
        lintegral_mono hsec
    _ = ∫⁻ s in Ioc c R, ENNReal.ofReal (2 * √(R ^ 2 - s ^ 2)) :=
        lintegral_indicator measurableSet_Ioc _
    _ = ENNReal.ofReal (∫ s in Ioc c R, 2 * √(R ^ 2 - s ^ 2)) :=
        (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    _ = _ := by rw [intervalIntegral.integral_of_le h2]
private theorem usec_le (q : E2) (a : ℝ) (ha : ‖q‖ = a) (h1 : 1 ≤ a) (h2 : a ≤ 2 * R) :
    volume {y : E2 | ‖y‖ ≤ R ∧ a ^ 2 / 2 < ⟪y, q⟫_ℝ} ≤ ENNReal.ofReal (2 * lam * w a) := by
  have ha0 : 0 < a := by linarith
  have hq2 : q 0 ^ 2 + q 1 ^ 2 = a ^ 2 := by rw [← norm_sq_coord, ha]
  have hu2 : (q 0 / a) ^ 2 + (q 1 / a) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, hq2]; exact div_self (by positivity)
  have hmp := rot (q 0 / a) (q 1 / a) hu2
  have hmeas : MeasurableSet {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2 ∧ a / 2 < z.1} :=
    meas_le_lt (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hpre : {y : E2 | ‖y‖ ≤ R ∧ a ^ 2 / 2 < ⟪y, q⟫_ℝ}
      ⊆ (fun y : E2 => (q 0 / a * y 0 + q 1 / a * y 1, -(q 1 / a) * y 0 + q 0 / a * y 1)) ⁻¹'
        {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2 ∧ a / 2 < z.1} := by
    rintro y ⟨hy1, hy2⟩
    refine ⟨?_, ?_⟩
    · have e : (q 0 / a * y 0 + q 1 / a * y 1) ^ 2 + (-(q 1 / a) * y 0 + q 0 / a * y 1) ^ 2
          = ‖y‖ ^ 2 := by
        rw [norm_sq_coord]; linear_combination (y 0 ^ 2 + y 1 ^ 2) * hu2
      show (q 0 / a * y 0 + q 1 / a * y 1) ^ 2 + (-(q 1 / a) * y 0 + q 0 / a * y 1) ^ 2 ≤ R ^ 2
      rw [e]; exact pow_le_pow_left₀ (norm_nonneg y) hy1 2
    · show a / 2 < q 0 / a * y 0 + q 1 / a * y 1
      rw [inner_coord] at hy2
      have e : q 0 / a * y 0 + q 1 / a * y 1 = (y 0 * q 0 + y 1 * q 1) / a := by ring
      rw [e, lt_div_iff₀ ha0]; nlinarith
  have hR := R_gt
  have hfin : (R - a / 2) / (R - 1 / 2) * (π / 18 - √3 / 12) = 2 * lam * w a := by
    unfold lam w
    have h3 : R - 1 / 2 ≠ 0 := by linarith
    have h4 : 2 * R - 1 ≠ 0 := by linarith
    field_simp
    ring
  calc volume {y : E2 | ‖y‖ ≤ R ∧ a ^ 2 / 2 < ⟪y, q⟫_ℝ}
      ≤ volume ((fun y : E2 => (q 0 / a * y 0 + q 1 / a * y 1, -(q 1 / a) * y 0 + q 0 / a * y 1)) ⁻¹'
        {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2 ∧ a / 2 < z.1}) := measure_mono hpre
    _ = volume {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2 ∧ a / 2 < z.1} :=
        hmp.measure_preimage hmeas.nullMeasurableSet
    _ ≤ ENNReal.ofReal (∫ t in (a / 2)..R, 2 * √(R ^ 2 - t ^ 2)) :=
        usec_rovina (a / 2) (by linarith) (by linarith)
    _ ≤ ENNReal.ofReal (2 * lam * w a) :=
        ENNReal.ofReal_le_ofReal ((cap_chord (a / 2) (by linarith) (by linarith)).trans hfin.le)
private def kuzel (u : E2) (r : ℝ) : Set E2 := {y | ‖y‖ < 1 ∧ ‖y‖ * cos r < ⟪y, u⟫_ℝ}
private theorem lint_id (b : ℝ) (hb : 0 ≤ b) :
    ∫⁻ r in Ioo (0:ℝ) b, ENNReal.ofReal r = ENNReal.ofReal (b ^ 2 / 2) := by
  have hint : Integrable (fun r : ℝ => r) (volume.restrict (Ioc 0 b)) :=
    continuous_id.integrableOn_Ioc
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 b)] fun r : ℝ => r :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun r hr => hr.1.le)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← intervalIntegral.integral_of_le hb, integral_id]
  congr 1; ring
private theorem kuzel_rovina (r : ℝ) (_h0 : 0 ≤ r) (h1 : r ≤ π) :
    ENNReal.ofReal r
      ≤ volume {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1 ∧ √(z.1 ^ 2 + z.2 ^ 2) * cos r < z.1} := by
  set K0 : Set (ℝ × ℝ) := {z | z.1 ^ 2 + z.2 ^ 2 < 1 ∧ √(z.1 ^ 2 + z.2 ^ 2) * cos r < z.1} with hK0
  have e0 : ∫⁻ p in Ioo (0:ℝ) 1 ×ˢ Ioo (-r) r, ENNReal.ofReal p.1 = ENNReal.ofReal r := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have := lintegral_prod_mul (μ := volume.restrict (Ioo (0:ℝ) 1))
      (ν := volume.restrict (Ioo (-r) r)) (f := fun x => ENNReal.ofReal x) (g := fun _ => 1)
      ENNReal.measurable_ofReal.aemeasurable aemeasurable_const
    simp only [mul_one] at this
    rw [this, lint_id 1 zero_le_one, lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  calc ENNReal.ofReal r = ∫⁻ p in Ioo (0:ℝ) 1 ×ˢ Ioo (-r) r, ENNReal.ofReal p.1 := e0.symm
    _ ≤ ∫⁻ p in Ioo (0:ℝ) 1 ×ˢ Ioo (-r) r,
          ENNReal.ofReal p.1 • K0.indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm p) :=
        setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => by
          obtain ⟨⟨hp1, hp2⟩, hp3, hp4⟩ := hp
          have hc : cos r < cos p.2 := by
            rw [← cos_abs p.2]
            exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) h1 (abs_lt.mpr ⟨hp3, hp4⟩)
          have hsq : (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2 = p.1 ^ 2 := by
            linear_combination p.1 ^ 2 * sin_sq_add_cos_sq p.2
          have hmem : polarCoord.symm p ∈ K0 := by
            rw [polarCoord_symm_apply]
            refine ⟨?_, ?_⟩
            · show (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2 < 1
              rw [hsq]; nlinarith
            · show √((p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2) * cos r < p.1 * cos p.2
              rw [hsq, Real.sqrt_sq hp1.le]
              exact mul_lt_mul_of_pos_left hc hp1
          rw [Set.indicator_of_mem hmem]; simp
    _ ≤ ∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 • K0.indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm p) :=
        lintegral_mono_set (by
          rw [polarCoord_target]
          exact Set.prod_mono Ioo_subset_Ioi_self (Ioo_subset_Ioo (by linarith) h1))
    _ = ∫⁻ p, K0.indicator 1 p := lintegral_comp_polarCoord_symm _
    _ ≤ volume K0 := lintegral_indicator_one_le K0
private theorem kuzel_vol (u : E2) (hu : ‖u‖ = 1) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ π) :
    ENNReal.ofReal r ≤ volume (kuzel u r) := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_coord, hu]; norm_num
  have hmp := rot (u 0) (u 1) hu2
  have hmeas : MeasurableSet
      {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1 ∧ √(z.1 ^ 2 + z.2 ^ 2) * cos r < z.1} :=
    meas_lt_lt (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hpre : (fun y : E2 => (u 0 * y 0 + u 1 * y 1, -u 1 * y 0 + u 0 * y 1)) ⁻¹'
      {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1 ∧ √(z.1 ^ 2 + z.2 ^ 2) * cos r < z.1} ⊆ kuzel u r := by
    intro y hy
    have e : (u 0 * y 0 + u 1 * y 1) ^ 2 + (-u 1 * y 0 + u 0 * y 1) ^ 2 = ‖y‖ ^ 2 := by
      rw [norm_sq_coord]; linear_combination (y 0 ^ 2 + y 1 ^ 2) * hu2
    have h1' : (u 0 * y 0 + u 1 * y 1) ^ 2 + (-u 1 * y 0 + u 0 * y 1) ^ 2 < 1 := hy.1
    have h2' : √((u 0 * y 0 + u 1 * y 1) ^ 2 + (-u 1 * y 0 + u 0 * y 1) ^ 2) * cos r
        < u 0 * y 0 + u 1 * y 1 := hy.2
    rw [e] at h1' h2'
    rw [Real.sqrt_sq (norm_nonneg y)] at h2'
    refine ⟨by nlinarith [norm_nonneg y], ?_⟩
    rw [inner_coord]; linarith
  calc ENNReal.ofReal r ≤ volume {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1
        ∧ √(z.1 ^ 2 + z.2 ^ 2) * cos r < z.1} := kuzel_rovina r h0 h1
    _ = volume ((fun y : E2 => (u 0 * y 0 + u 1 * y 1, -u 1 * y 0 + u 0 * y 1)) ⁻¹'
        {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1 ∧ √(z.1 ^ 2 + z.2 ^ 2) * cos r < z.1}) :=
        (hmp.measure_preimage hmeas.nullMeasurableSet).symm
    _ ≤ volume (kuzel u r) := measure_mono hpre
private theorem kuzel_disj (u v : E2) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : r + s ≤ InnerProductGeometry.angle u v) : Disjoint (kuzel u r) (kuzel v s) := by
  rw [Set.disjoint_left]
  rintro y ⟨-, hy1⟩ ⟨-, hy2⟩
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy1
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have key : ∀ (v : E2) (s : ℝ), 0 ≤ s → ‖v‖ = 1 → ‖y‖ * cos s < ⟪y, v⟫_ℝ →
      InnerProductGeometry.angle y v < s := by
    intro v s hs hv hy
    by_contra hge; push Not at hge
    have := cos_le_cos_of_nonneg_of_le_pi hs (InnerProductGeometry.angle_le_pi y v) hge
    rw [InnerProductGeometry.cos_angle, hv, mul_one, div_le_iff₀ hn] at this
    linarith
  have a1 := key u r hr hu hy1
  have a2 := key v s hs hv hy2
  have := InnerProductGeometry.angle_le_angle_add_angle u y v
  rw [InnerProductGeometry.angle_comm u y] at this
  linarith
private theorem soucet_kuzelu {ι : Type*} (s : Finset ι) (u : ι → E2) (r : ι → ℝ)
    (hu : ∀ i ∈ s, ‖u i‖ = 1) (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ π)
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r i + r j ≤ InnerProductGeometry.angle (u i) (u j)) :
    ∑ i ∈ s, r i ≤ π := by
  have hmeas : ∀ i, MeasurableSet (kuzel (u i) (r i)) := fun i => by
    show MeasurableSet {y : E2 | ‖y‖ < 1 ∧ ‖y‖ * cos (r i) < ⟪y, u i⟫_ℝ}
    exact meas_lt_lt (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have h1 : volume (⋃ i ∈ s, kuzel (u i) (r i)) = ∑ i ∈ s, volume (kuzel (u i) (r i)) :=
    measure_biUnion_finset (fun i hi j hj hij => kuzel_disj _ _ _ _ (hr i hi).1 (hr j hj).1
      (hu i hi) (hu j hj) (hdis i hi j hj hij)) fun i _ => hmeas i
  have h2 : volume (⋃ i ∈ s, kuzel (u i) (r i)) ≤ volume (ball (0 : E2) 1) :=
    measure_mono (iUnion₂_subset fun i _ y hy => by simpa using hy.1)
  have h3 : ∑ i ∈ s, ENNReal.ofReal (r i) ≤ ∑ i ∈ s, volume (kuzel (u i) (r i)) :=
    Finset.sum_le_sum fun i hi => kuzel_vol _ (hu i hi) _ (hr i hi).1 (hr i hi).2
  rw [← ENNReal.ofReal_sum_of_nonneg fun i hi => (hr i hi).1, ← h1] at h3
  have h4 := h3.trans h2
  rw [EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul] at h4
  exact (ENNReal.ofReal_le_ofReal_iff pi_pos.le).mp h4
private theorem kappa_pos : 0 < 2 * R - 1 := by linarith [R_gt]
private theorem kappa_lt : 2 * R - 1 < 1 / 6 := by linarith [R_lt]
private theorem w_nonneg (a : ℝ) (h : a ≤ 2 * R) : 0 ≤ w a := by
  unfold w
  have := kappa_pos
  exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
private theorem w_le (a : ℝ) (h : 1 ≤ a) : w a ≤ π / 6 := by
  unfold w
  rw [div_le_iff₀ kappa_pos]
  nlinarith [mul_nonneg pi_pos.le (sub_nonneg.mpr h)]
private theorem w_one : w 1 = π / 6 := by
  unfold w
  have := kappa_pos
  field_simp
private theorem cos_chord (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ π / 3) : 1 - 3 / (2 * π) * τ ≤ cos τ := by
  have hp := pi_pos
  have hc : (1 - 3 * τ / π) • cos 0 + (3 * τ / π) • cos (π / 3)
      ≤ cos ((1 - 3 * τ / π) • (0:ℝ) + (3 * τ / π) • (π / 3)) :=
    strictConcaveOn_cos_Icc.concaveOn.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by rw [sub_nonneg, div_le_one hp]; linarith) (by positivity) (by ring)
  simp only [smul_eq_mul, cos_zero, cos_pi_div_three, mul_zero, zero_add] at hc
  have e : 3 * τ / π * (π / 3) = τ := by field_simp
  have e2 : (1 - 3 * τ / π) * 1 + 3 * τ / π * (1 / 2) = 1 - 3 / (2 * π) * τ := by
    field_simp; ring
  rw [e, e2] at hc
  exact hc
private theorem uhel_sousedu (q q' : E2) (a b : ℝ) (ha : ‖q‖ = a) (hb : ‖q'‖ = b) (ha1 : 1 ≤ a)
    (ha2 : a ≤ 2 * R) (hb1 : 1 ≤ b) (hb2 : b ≤ 2 * R) (hd : 1 ≤ dist q q') :
    w a + w b ≤ InnerProductGeometry.angle q q' := by
  have hk := kappa_pos
  have hk6 := kappa_lt
  have hin : ⟪q, q'⟫_ℝ ≤ (a ^ 2 + b ^ 2 - 1) / 2 := by
    have h1 := norm_sub_sq_real q q'
    rw [← dist_eq_norm, ha, hb] at h1
    nlinarith [hd]
  have hτ0 : 0 ≤ w a + w b := add_nonneg (w_nonneg a ha2) (w_nonneg b hb2)
  have hτ1 : w a + w b ≤ π / 3 := by linarith [w_le a ha1, w_le b hb1]
  have h1 := cos_chord _ hτ0 hτ1
  have e : 1 - 3 / (2 * π) * (w a + w b)
      = (a * b * ((a + b - 2) + 2 * (2 * R - 1))) / (4 * (2 * R - 1)) / (a * b) := by
    unfold w
    have : a * b ≠ 0 := by positivity
    field_simp
    ring
  rw [e] at h1
  have hab : 0 < a * b := by positivity
  have hs0 : 0 ≤ a + b - 2 := by linarith
  have t1 : a ^ 2 + b ^ 2 - 1 - a * b ≤ (a + b - 2) * (1 + (a + b - 2)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)]
  have t2 : 2 * (2 * R - 1) * (1 + (a + b - 2)) ≤ 1 := by nlinarith
  have t3 : 2 * (2 * R - 1) * ((a + b - 2) * (1 + (a + b - 2))) ≤ a + b - 2 := by
    nlinarith [mul_nonneg hs0 (sub_nonneg.mpr t2)]
  have t4 : a + b - 2 ≤ a * b * (a + b - 2) := by
    nlinarith [mul_nonneg hs0 (by nlinarith : (0:ℝ) ≤ a * b - 1)]
  have t5 : 2 * (2 * R - 1) * (a ^ 2 + b ^ 2 - 1 - a * b)
      ≤ 2 * (2 * R - 1) * ((a + b - 2) * (1 + (a + b - 2))) :=
    mul_le_mul_of_nonneg_left t1 (by linarith)
  have key : ⟪q, q'⟫_ℝ * (4 * (2 * R - 1)) ≤ a * b * ((a + b - 2) + 2 * (2 * R - 1)) := by
    nlinarith [mul_le_mul_of_nonneg_right hin (by linarith : (0:ℝ) ≤ 4 * (2 * R - 1))]
  have hcos : ⟪q, q'⟫_ℝ / (a * b) ≤ cos (w a + w b) := by
    refine le_trans ?_ h1
    rw [div_le_div_iff_of_pos_right hab, le_div_iff₀ (by linarith)]
    exact key
  unfold InnerProductGeometry.angle
  calc w a + w b = arccos (cos (w a + w b)) := (arccos_cos hτ0 (by linarith [pi_pos])).symm
    _ ≤ arccos (⟪q, q'⟫_ℝ / (‖q‖ * ‖q'‖)) := Real.arccos_le_arccos (by rw [ha, hb]; exact hcos)
private theorem norm_soucet (q q' : E2) (hq : ‖q‖ = 1) (hq' : ‖q'‖ = 1) (h : ℝ) (hh0 : 0 ≤ h)
    (hh1 : h < π / 2) (hang : InnerProductGeometry.angle q q' = 2 * h) :
    ‖q + q'‖ = 2 * cos h := by
  have hch : 0 < cos h := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hh1⟩
  have hqq : ⟪q, q'⟫_ℝ = cos (2 * h) := by
    have := InnerProductGeometry.cos_angle q q'
    rw [hang, hq, hq', mul_one, div_one] at this; exact this.symm
  have h2 : ‖q + q'‖ ^ 2 = (2 * cos h) ^ 2 := by
    rw [norm_add_sq_real, hq, hq', hqq, cos_two_mul]; ring
  rw [← Real.sqrt_sq (norm_nonneg (q + q')), h2, Real.sqrt_sq (by positivity)]
private theorem arccos_cos_abs (x : ℝ) (hx : |x| ≤ π) : arccos (cos x) = |x| := by
  rw [← cos_abs, arccos_cos (abs_nonneg x) hx]
private theorem dvojice (q q' z : E2) (hq : ‖q‖ = 1) (hq' : ‖q'‖ = 1) (hz : ‖z‖ = 1) (h : ℝ)
    (hh0 : 0 ≤ h) (hh1 : h < π / 2) (hang : InnerProductGeometry.angle q q' = 2 * h) :
    (InnerProductGeometry.angle z q = |InnerProductGeometry.angle z (q + q') - h| ∧
      cos (InnerProductGeometry.angle z q') = cos (InnerProductGeometry.angle z (q + q') + h)) ∨
    (InnerProductGeometry.angle z q' = |InnerProductGeometry.angle z (q + q') - h| ∧
      cos (InnerProductGeometry.angle z q) = cos (InnerProductGeometry.angle z (q + q') + h)) := by
  set δ := InnerProductGeometry.angle z (q + q') with hδ
  have hδ0 : 0 ≤ δ := InnerProductGeometry.angle_nonneg _ _
  have hδ1 : δ ≤ π := InnerProductGeometry.angle_le_pi _ _
  have hch : 0 < cos h := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hh1⟩
  have hq2 : q 0 ^ 2 + q 1 ^ 2 = 1 := by rw [← norm_sq_coord, hq]; norm_num
  have hp2 : q' 0 ^ 2 + q' 1 ^ 2 = 1 := by rw [← norm_sq_coord, hq']; norm_num
  have hz2 : z 0 ^ 2 + z 1 ^ 2 = 1 := by rw [← norm_sq_coord, hz]; norm_num
  have hqq : q 0 * q' 0 + q 1 * q' 1 = 2 * cos h ^ 2 - 1 := by
    have := InnerProductGeometry.cos_angle q q'
    rw [hang, hq, hq', mul_one, div_one, inner_coord, cos_two_mul] at this; exact this.symm
  have hP : cos (InnerProductGeometry.angle z q) = z 0 * q 0 + z 1 * q 1 := by
    rw [InnerProductGeometry.cos_angle, hz, hq, mul_one, div_one, inner_coord]
  have hP' : cos (InnerProductGeometry.angle z q') = z 0 * q' 0 + z 1 * q' 1 := by
    rw [InnerProductGeometry.cos_angle, hz, hq', mul_one, div_one, inner_coord]
  have hsum : (z 0 * q 0 + z 1 * q 1) + (z 0 * q' 0 + z 1 * q' 1) = 2 * cos h * cos δ := by
    have := InnerProductGeometry.cos_angle z (q + q')
    rw [hz, norm_soucet q q' hq hq' h hh0 hh1 hang, one_mul, inner_coord] at this
    simp only [PiLp.add_apply] at this
    rw [hδ, this]
    field_simp
    ring
  have gram : ((z 0 * q 0 + z 1 * q 1) - (z 0 * q' 0 + z 1 * q' 1)) ^ 2
        * ((q 0 + q' 0) ^ 2 + (q 1 + q' 1) ^ 2)
      + ((z 0 * q 0 + z 1 * q 1) + (z 0 * q' 0 + z 1 * q' 1)) ^ 2
        * ((q 0 - q' 0) ^ 2 + (q 1 - q' 1) ^ 2)
      = ((q 0 - q' 0) ^ 2 + (q 1 - q' 1) ^ 2) * ((q 0 + q' 0) ^ 2 + (q 1 + q' 1) ^ 2) := by
    linear_combination (((q 0 - q' 0) ^ 2 + (q 1 - q' 1) ^ 2)
        * ((q 0 + q' 0) ^ 2 + (q 1 + q' 1) ^ 2)) * hz2
      + (2 * ((z 0 * q 0 + z 1 * q 1) - (z 0 * q' 0 + z 1 * q' 1))
          * ((z 0 * q 0 + z 1 * q 1) + (z 0 * q' 0 + z 1 * q' 1))
        - (z 0 ^ 2 + z 1 ^ 2) * (q 0 ^ 2 + q 1 ^ 2 - q' 0 ^ 2 - q' 1 ^ 2)) * (hq2 - hp2)
  have hSS : (q 0 + q' 0) ^ 2 + (q 1 + q' 1) ^ 2 = 4 * cos h ^ 2 := by
    linear_combination hq2 + hp2 + 2 * hqq
  have hDD : (q 0 - q' 0) ^ 2 + (q 1 - q' 1) ^ 2 = 4 * sin h ^ 2 := by
    linear_combination hq2 + hp2 - 2 * hqq - 4 * sin_sq_add_cos_sq h
  rw [hSS, hDD, hsum] at gram
  have hdiff : ((z 0 * q 0 + z 1 * q 1) - (z 0 * q' 0 + z 1 * q' 1)) ^ 2
      = (2 * sin h * sin δ) ^ 2 := by
    have : ((z 0 * q 0 + z 1 * q 1) - (z 0 * q' 0 + z 1 * q' 1)) ^ 2 * (4 * cos h ^ 2)
        = (2 * sin h * sin δ) ^ 2 * (4 * cos h ^ 2) := by
      linear_combination gram - 16 * sin h ^ 2 * cos h ^ 2 * sin_sq_add_cos_sq δ
    exact mul_right_cancel₀ (by positivity) this
  have hab : |δ - h| ≤ π := abs_le.mpr ⟨by linarith [pi_pos], by linarith⟩
  have hang' : ∀ v : E2, InnerProductGeometry.angle z v
      = arccos (cos (InnerProductGeometry.angle z v)) := fun v =>
    (arccos_cos (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _)).symm
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hdiff with hd | hd
  · left
    refine ⟨?_, ?_⟩
    · rw [hang' q, hP, ← arccos_cos_abs _ hab, cos_sub]; congr 1; linarith
    · rw [hP', cos_add]; linarith
  · right
    refine ⟨?_, ?_⟩
    · rw [hang' q', hP', ← arccos_cos_abs _ hab, cos_sub]; congr 1; linarith
    · rw [hP, cos_add]; linarith
private theorem uhel_osy (q q' : E2) (hq : ‖q‖ = 1) (hq' : ‖q'‖ = 1) (h : ℝ) (hh0 : 0 ≤ h)
    (hh1 : h < π / 2) (hang : InnerProductGeometry.angle q q' = 2 * h) :
    InnerProductGeometry.angle q (q + q') = h := by
  have hch : 0 < cos h := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hh1⟩
  have hqq : ⟪q, q'⟫_ℝ = cos (2 * h) := by
    have := InnerProductGeometry.cos_angle q q'
    rw [hang, hq, hq', mul_one, div_one] at this; exact this.symm
  have hc : cos (InnerProductGeometry.angle q (q + q')) = cos h := by
    rw [InnerProductGeometry.cos_angle, hq, norm_soucet q q' hq hq' h hh0 hh1 hang, one_mul,
      inner_add_right, real_inner_self_eq_norm_sq, hq, hqq, cos_two_mul]
    field_simp
    ring
  exact injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    ⟨hh0, by linarith [pi_pos]⟩ hc
private theorem mezera_soused (q q' z : E2) (hq : ‖q‖ = 1) (hq' : ‖q'‖ = 1) (hz : z ≠ 0) (h : ℝ)
    (hh0 : 0 ≤ h) (hh1 : h < π / 2) (hang : InnerProductGeometry.angle q q' = 2 * h) (θ : ℝ)
    (hθ : h < θ) (h1 : θ ≤ InnerProductGeometry.angle z q)
    (h2 : θ ≤ InnerProductGeometry.angle z q') :
    h + θ ≤ InnerProductGeometry.angle z (q + q') := by
  have hn : 0 < ‖z‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hz)
  have hz1 : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have key := dvojice q q' (‖z‖⁻¹ • z) hq hq' hz1 h hh0 hh1 hang
  simp only [InnerProductGeometry.angle_smul_left_of_pos _ _ hn] at key
  have hδ0 := InnerProductGeometry.angle_nonneg z (q + q')
  rcases key with ⟨k, -⟩ | ⟨k, -⟩
  · rw [k] at h1
    rcases le_abs.mp h1 with h3 | h3 <;> linarith
  · rw [k] at h2
    rcases le_abs.mp h2 with h3 | h3 <;> linarith
open InnerProductGeometry
private theorem R_lt_cos : R < cos (π / 4) := by
  rw [cos_pi_div_four]
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  by_contra h; push Not at h
  nlinarith [R_sq, R_pos, Real.sqrt_nonneg 2]
private theorem uhel_velky (z v : E2) (b : ℝ) (hz : ‖z‖ = b) (hv : ‖v‖ = 1) (hb1 : 1 ≤ b)
    (hb2 : b ≤ 2 * R) (hd : 1 ≤ dist z v) : π / 4 < angle z v := by
  by_contra hle; push Not at hle
  have h1 := cos_le_cos_of_nonneg_of_le_pi (angle_nonneg z v) (by linarith [pi_pos]) hle
  rw [cos_angle, hz, hv, mul_one] at h1
  have hin : ⟪z, v⟫_ℝ ≤ b ^ 2 / 2 := by
    have h2 := norm_sub_sq_real z v
    rw [← dist_eq_norm, hz, hv] at h2
    nlinarith [hd]
  have hb0 : 0 < b := by linarith
  have : ⟪z, v⟫_ℝ / b ≤ b / 2 := by rw [div_le_iff₀ hb0]; nlinarith
  linarith [R_lt_cos]
private theorem mezery_disj (q1 q1' q2 q2' : E2) (h1 h2 : ℝ) (u1 : ‖q1‖ = 1) (u1' : ‖q1'‖ = 1)
    (u2 : ‖q2‖ = 1) (u2' : ‖q2'‖ = 1) (hh1 : π / 6 ≤ h1 ∧ h1 ≤ π / 4)
    (hh2 : π / 6 ≤ h2 ∧ h2 ≤ π / 4) (a1 : angle q1 q1' = 2 * h1) (a2 : angle q2 q2' = 2 * h2)
    (s11 : q1 = q2 ∨ π / 3 ≤ angle q1 q2) (s12 : q1 = q2' ∨ π / 3 ≤ angle q1 q2')
    (s21 : q1' = q2 ∨ π / 3 ≤ angle q1' q2) (s22 : q1' = q2' ∨ π / 3 ≤ angle q1' q2')
    (hne : ¬(q1 = q2 ∧ q1' = q2') ∧ ¬(q1 = q2' ∧ q1' = q2)) :
    (h1 - π / 6) + (h2 - π / 6) ≤ angle (q1 + q1') (q2 + q2') := by
  have hp := pi_pos
  have a2' : angle q2' q2 = 2 * h2 := by rw [angle_comm]; exact a2
  have o2 : angle q2 (q2 + q2') = h2 := uhel_osy q2 q2' u2 u2' h2 (by linarith) (by linarith) a2
  have o2' : angle q2' (q2 + q2') = h2 := by
    rw [add_comm]; exact uhel_osy q2' q2 u2' u2 h2 (by linarith) (by linarith) a2'
  have stepA : ∀ v : E2, v ≠ 0 → (v = q2 ∨ π / 3 ≤ angle v q2) → (v = q2' ∨ π / 3 ≤ angle v q2') →
      h2 ≤ angle v (q2 + q2') ∧ (v ≠ q2 → v ≠ q2' → h2 + π / 3 ≤ angle v (q2 + q2')) := by
    intro v hv c1 c2
    rcases c1 with rfl | c1
    · exact ⟨o2.ge, fun h => absurd rfl h⟩
    rcases c2 with rfl | c2
    · exact ⟨o2'.ge, fun _ h => absurd rfl h⟩
    have := mezera_soused q2 q2' v u2 u2' hv h2 (by linarith) (by linarith) a2 (π / 3)
      (by linarith) c1 c2
    exact ⟨by linarith, fun _ _ => this⟩
  have n1 : q1 ≠ 0 := fun h => by rw [h, norm_zero] at u1; norm_num at u1
  have n1' : q1' ≠ 0 := fun h => by rw [h, norm_zero] at u1'; norm_num at u1'
  obtain ⟨b1, B1⟩ := stepA q1 n1 s11 s12
  obtain ⟨b1', B1'⟩ := stepA q1' n1' s21 s22
  have hself : q1 ≠ q1' := fun h => by
    rw [← h, angle_self n1] at a1; linarith
  have big : h2 + π / 3 ≤ angle q1 (q2 + q2') ∨ h2 + π / 3 ≤ angle q1' (q2 + q2') := by
    by_cases c : q1 = q2
    · by_cases c' : q1' = q2'
      · exact absurd ⟨c, c'⟩ hne.1
      · exact Or.inr (B1' (fun h => hself (c.trans h.symm)) c')
    · by_cases d : q1 = q2'
      · by_cases d' : q1' = q2
        · exact absurd ⟨d, d'⟩ hne.2
        · exact Or.inr (B1' d' (fun h => hself (d.trans h.symm)))
      · exact Or.inl (B1 c d)
  have hzn : ‖q2 + q2'‖ = 2 * cos h2 :=
    norm_soucet q2 q2' u2 u2' h2 (by linarith) (by linarith) a2
  have hc2 : 0 < cos h2 := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hz0 : q2 + q2' ≠ 0 := fun h => by rw [h, norm_zero] at hzn; linarith
  have hn : 0 < ‖q2 + q2'‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hz0)
  have hz1 : ‖‖q2 + q2'‖⁻¹ • (q2 + q2')‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]
  have key := dvojice q1 q1' (‖q2 + q2'‖⁻¹ • (q2 + q2')) u1 u1' hz1 h1 (by linarith)
    (by linarith) a1
  simp only [angle_smul_left_of_pos _ _ hn] at key
  rw [angle_comm q1 (q2 + q2')] at b1 big
  rw [angle_comm q1' (q2 + q2')] at b1' big
  rw [angle_comm (q1 + q1') (q2 + q2')]
  have hδ0 := angle_nonneg (q2 + q2') (q1 + q1')
  have hδ1 := angle_le_pi (q2 + q2') (q1 + q1')
  by_contra hlt; push Not at hlt
  have habs : |angle (q2 + q2') (q1 + q1') - h1| = h1 - angle (q2 + q2') (q1 + q1') := by
    rw [abs_of_nonpos (by linarith)]; ring
  rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · have k3 : angle (q2 + q2') q1' = angle (q2 + q2') (q1 + q1') + h1 :=
      injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ⟨by linarith, by linarith⟩ k2
    rw [habs] at k1
    rcases big with g | g <;> linarith
  · have k3 : angle (q2 + q2') q1 = angle (q2 + q2') (q1 + q1') + h1 :=
      injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ⟨by linarith, by linarith⟩ k2
    rw [habs] at k1
    rcases big with g | g <;> linarith
private def bunka (A : Finset E2) (p : E2) : Set E2 := {y | dist y p ≤ R ∧ ∀ q ∈ A, dist y p ≤ dist y q}
private theorem lam_pos : 0 < lam := by
  unfold lam
  have h3 : √3 < 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  rw [sub_pos, div_lt_iff₀ (by positivity)]
  nlinarith [pi_gt_three]
private theorem bunka_pokryti (A : Finset E2) (p y : E2) (hy : dist y p ≤ R) (hn : y ∉ bunka A p) :
    ∃ x ∈ A, x ≠ p ∧ dist x p ≤ 2 * R ∧ ‖x - p‖ ^ 2 / 2 < ⟪y - p, x - p⟫_ℝ := by
  have hex : ¬ ∀ q ∈ A, dist y p ≤ dist y q := fun h => hn ⟨hy, h⟩
  push Not at hex
  obtain ⟨x, hx, hlt⟩ := hex
  refine ⟨x, hx, ?_, ?_, ?_⟩
  · rintro rfl; exact lt_irrefl _ hlt
  · have := dist_triangle x y p
    rw [dist_comm x y] at this
    linarith
  · have h1 := norm_sub_sq_real (y - p) (x - p)
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm y x, ← dist_eq_norm y p] at h1
    have h2 := mul_self_lt_mul_self dist_nonneg hlt
    nlinarith
private theorem bunka_ge (A : Finset E2) (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y) (p : E2)
    (hp : p ∈ A) {ι : Type*} (s : Finset ι) (q q' : ι → E2)
    (hq : ∀ i ∈ s, q i ∈ A ∧ q' i ∈ A ∧ dist (q i) p = 1 ∧ dist (q' i) p = 1 ∧ q i ≠ q' i ∧
      angle (q i - p) (q' i - p) ≤ π / 2)
    (hdist : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ¬(q i = q j ∧ q' i = q' j) ∧ ¬(q i = q' j ∧ q' i = q j)) :
    √3 / 2 + lam * ∑ i ∈ s, (angle (q i - p) (q' i - p) - π / 3)
      ≤ (volume (bunka A p)).toReal := by
  classical
  have hpi := pi_pos
  have hRg := R_gt
  set N : Finset E2 := A.filter (fun x => x ≠ p ∧ dist x p ≤ 2 * R) with hN
  have hNmem : ∀ x ∈ N, x ∈ A ∧ x ≠ p ∧ dist x p ≤ 2 * R := fun x hx => by
    simpa [hN] using hx
  have hN1 : ∀ x ∈ N, 1 ≤ ‖x - p‖ := fun x hx => by
    rw [← dist_eq_norm]; exact hsep x (hNmem x hx).1 p hp (hNmem x hx).2.1
  have hN2 : ∀ x ∈ N, ‖x - p‖ ≤ 2 * R := fun x hx => by
    rw [← dist_eq_norm]; exact (hNmem x hx).2.2
  have hN0 : ∀ x ∈ N, 0 < ‖x - p‖ := fun x hx => by linarith [hN1 x hx]
  set H : ι → ℝ := fun i => angle (q i - p) (q' i - p) / 2 with hH
  have hang : ∀ i, angle (q i - p) (q' i - p) = 2 * H i := fun i => by simp only [hH]; ring
  have hqn : ∀ i ∈ s, ‖q i - p‖ = 1 ∧ ‖q' i - p‖ = 1 := fun i hi => by
    rw [← dist_eq_norm, ← dist_eq_norm]; exact ⟨(hq i hi).2.2.1, (hq i hi).2.2.2.1⟩
  have cross : ∀ v ∈ A, ∀ v' ∈ A, ‖v - p‖ = 1 → ‖v' - p‖ = 1 →
      (v - p = v' - p ∨ π / 3 ≤ angle (v - p) (v' - p)) := by
    intro v hv v' hv' n n'
    by_cases e : v = v'
    · exact Or.inl (by rw [e])
    · right
      have := uhel_sousedu (v - p) (v' - p) 1 1 n n' le_rfl (by linarith) le_rfl (by linarith)
        (by rw [dist_sub_right]; exact hsep v hv v' hv' e)
      rw [w_one] at this; linarith
  have hHlo : ∀ i ∈ s, π / 6 ≤ H i := fun i hi => by
    rcases cross _ (hq i hi).1 _ (hq i hi).2.1 (hqn i hi).1 (hqn i hi).2 with e | e
    · exact absurd (sub_left_inj.mp e) (hq i hi).2.2.2.2.1
    · simp only [hH]; linarith
  have hHhi : ∀ i ∈ s, H i ≤ π / 4 := fun i hi => by
    simp only [hH]; linarith [(hq i hi).2.2.2.2.2]
  have hm : ∀ i ∈ s, 0 < ‖(q i - p) + (q' i - p)‖ := fun i hi => by
    rw [norm_soucet _ _ (hqn i hi).1 (hqn i hi).2 (H i) (by linarith [hHlo i hi])
      (by linarith [hHhi i hi]) (hang i)]
    have := cos_pos_of_mem_Ioo (x := H i) ⟨by linarith [hHlo i hi], by linarith [hHhi i hi]⟩
    linarith
  have LR : ∀ x ∈ N, ∀ i ∈ s,
      w ‖x - p‖ + (H i - π / 6) ≤ angle (x - p) ((q i - p) + (q' i - p)) := by
    intro x hx i hi
    obtain ⟨n, n'⟩ := hqn i hi
    have hlo := hHlo i hi
    have hhi := hHhi i hi
    by_cases e1 : x = q i
    · rw [e1, n, w_one, uhel_osy _ _ n n' (H i) (by linarith) (by linarith) (hang i)]; linarith
    by_cases e2 : x = q' i
    · rw [e2, n', w_one, add_comm (q i - p), uhel_osy _ _ n' n (H i) (by linarith) (by linarith)
        (by rw [angle_comm]; exact hang i)]
      linarith
    have d1 : 1 ≤ dist (x - p) (q i - p) := by
      rw [dist_sub_right]; exact hsep x (hNmem x hx).1 _ (hq i hi).1 e1
    have d2 : 1 ≤ dist (x - p) (q' i - p) := by
      rw [dist_sub_right]; exact hsep x (hNmem x hx).1 _ (hq i hi).2.1 e2
    have A1 := uhel_sousedu (x - p) (q i - p) _ 1 rfl n (hN1 x hx) (hN2 x hx) le_rfl
      (by linarith) d1
    have A2 := uhel_sousedu (x - p) (q' i - p) _ 1 rfl n' (hN1 x hx) (hN2 x hx) le_rfl
      (by linarith) d2
    have B1 := uhel_velky (x - p) (q i - p) _ rfl n (hN1 x hx) (hN2 x hx) d1
    have B2 := uhel_velky (x - p) (q' i - p) _ rfl n' (hN1 x hx) (hN2 x hx) d2
    rw [w_one] at A1 A2
    have := mezera_soused (q i - p) (q' i - p) (x - p) n n' (norm_pos_iff.mp (hN0 x hx)) (H i)
      (by linarith) (by linarith) (hang i)
      (min (angle (x - p) (q i - p)) (angle (x - p) (q' i - p)))
      (lt_min (by linarith) (by linarith)) (min_le_left _ _) (min_le_right _ _)
    have hmin : w ‖x - p‖ + π / 6 ≤ min (angle (x - p) (q i - p)) (angle (x - p) (q' i - p)) :=
      le_min A1 A2
    linarith
  let u : E2 ⊕ ι → E2 := Sum.elim (fun x => ‖x - p‖⁻¹ • (x - p))
    (fun i => ‖(q i - p) + (q' i - p)‖⁻¹ • ((q i - p) + (q' i - p)))
  let r : E2 ⊕ ι → ℝ := Sum.elim (fun x => w ‖x - p‖) (fun i => H i - π / 6)
  have hpack : ∑ t ∈ N.disjSum s, r t ≤ π := by
    refine soucet_kuzelu _ u r ?_ ?_ ?_
    · rintro (x | i) ht
      · have hx := Finset.inl_mem_disjSum.mp ht
        simp only [u, Sum.elim_inl]
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hN0 x hx).ne']
      · have hi := Finset.inr_mem_disjSum.mp ht
        simp only [u, Sum.elim_inr]
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hm i hi).ne']
    · rintro (x | i) ht
      · have hx := Finset.inl_mem_disjSum.mp ht
        simp only [r, Sum.elim_inl]
        exact ⟨w_nonneg _ (hN2 x hx), by linarith [w_le _ (hN1 x hx)]⟩
      · have hi := Finset.inr_mem_disjSum.mp ht
        simp only [r, Sum.elim_inr]
        exact ⟨by linarith [hHlo i hi], by linarith [hHhi i hi]⟩
    · rintro (x | i) ht (y | j) ht' hne
      · have hx := Finset.inl_mem_disjSum.mp ht
        have hy := Finset.inl_mem_disjSum.mp ht'
        simp only [u, r, Sum.elim_inl]
        rw [angle_smul_left_of_pos _ _ (inv_pos.mpr (hN0 x hx)),
          angle_smul_right_of_pos _ _ (inv_pos.mpr (hN0 y hy))]
        exact uhel_sousedu _ _ _ _ rfl rfl (hN1 x hx) (hN2 x hx) (hN1 y hy) (hN2 y hy)
          (by rw [dist_sub_right]
              exact hsep x (hNmem x hx).1 y (hNmem y hy).1 fun h => hne (by rw [h]))
      · have hx := Finset.inl_mem_disjSum.mp ht
        have hj := Finset.inr_mem_disjSum.mp ht'
        simp only [u, r, Sum.elim_inl, Sum.elim_inr]
        rw [angle_smul_left_of_pos _ _ (inv_pos.mpr (hN0 x hx)),
          angle_smul_right_of_pos _ _ (inv_pos.mpr (hm j hj))]
        exact LR x hx j hj
      · have hi := Finset.inr_mem_disjSum.mp ht
        have hy := Finset.inl_mem_disjSum.mp ht'
        simp only [u, r, Sum.elim_inl, Sum.elim_inr]
        rw [angle_smul_left_of_pos _ _ (inv_pos.mpr (hm i hi)),
          angle_smul_right_of_pos _ _ (inv_pos.mpr (hN0 y hy)), angle_comm, add_comm]
        exact LR y hy i hi
      · have hi := Finset.inr_mem_disjSum.mp ht
        have hj := Finset.inr_mem_disjSum.mp ht'
        have hij : i ≠ j := fun h => hne (by rw [h])
        simp only [u, r, Sum.elim_inr]
        rw [angle_smul_left_of_pos _ _ (inv_pos.mpr (hm i hi)),
          angle_smul_right_of_pos _ _ (inv_pos.mpr (hm j hj))]
        obtain ⟨d1, d2⟩ := hdist i hi j hj hij
        exact mezery_disj _ _ _ _ (H i) (H j) (hqn i hi).1 (hqn i hi).2 (hqn j hj).1 (hqn j hj).2
          ⟨hHlo i hi, hHhi i hi⟩ ⟨hHlo j hj, hHhi j hj⟩ (hang i) (hang j)
          (cross _ (hq i hi).1 _ (hq j hj).1 (hqn i hi).1 (hqn j hj).1)
          (cross _ (hq i hi).1 _ (hq j hj).2.1 (hqn i hi).1 (hqn j hj).2)
          (cross _ (hq i hi).2.1 _ (hq j hj).1 (hqn i hi).2 (hqn j hj).1)
          (cross _ (hq i hi).2.1 _ (hq j hj).2.1 (hqn i hi).2 (hqn j hj).2)
          ⟨fun h => d1 ⟨sub_left_inj.mp h.1, sub_left_inj.mp h.2⟩,
            fun h => d2 ⟨sub_left_inj.mp h.1, sub_left_inj.mp h.2⟩⟩
  have hcov : closedBall p R ⊆ bunka A p ∪
      ⋃ x ∈ N, {y : E2 | dist y p ≤ R ∧ ‖x - p‖ ^ 2 / 2 < ⟪y - p, x - p⟫_ℝ} := by
    intro y hy
    by_cases hb : y ∈ bunka A p
    · exact Or.inl hb
    · obtain ⟨x, hxA, hxp, hx2, hx3⟩ := bunka_pokryti A p y (mem_closedBall.mp hy) hb
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨x, by simp [hN, hxA, hxp, hx2],
        mem_closedBall.mp hy, hx3⟩)
  have hseg : ∀ x ∈ N, volume {y : E2 | dist y p ≤ R ∧ ‖x - p‖ ^ 2 / 2 < ⟪y - p, x - p⟫_ℝ}
      ≤ ENNReal.ofReal (2 * lam * w ‖x - p‖) := fun x hx => by
    have hms : MeasurableSet {y : E2 | ‖y‖ ≤ R ∧ ‖x - p‖ ^ 2 / 2 < ⟪y, x - p⟫_ℝ} :=
      meas_le_lt (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    have e : {y : E2 | dist y p ≤ R ∧ ‖x - p‖ ^ 2 / 2 < ⟪y - p, x - p⟫_ℝ}
        = (fun y => y - p) ⁻¹' {y : E2 | ‖y‖ ≤ R ∧ ‖x - p‖ ^ 2 / 2 < ⟪y, x - p⟫_ℝ} := by
      ext y; simp [dist_eq_norm]
    rw [e, (measurePreserving_sub_right volume p).measure_preimage hms.nullMeasurableSet]
    exact usec_le (x - p) _ rfl (hN1 x hx) (hN2 x hx)
  have hw0 : ∀ x ∈ N, 0 ≤ 2 * lam * w ‖x - p‖ := fun x hx =>
    mul_nonneg (mul_nonneg zero_le_two lam_pos.le) (w_nonneg _ (hN2 x hx))
  have hvol : ENNReal.ofReal (π / 3)
      ≤ volume (bunka A p) + ENNReal.ofReal (∑ x ∈ N, 2 * lam * w ‖x - p‖) := by
    calc ENNReal.ofReal (π / 3) = volume (closedBall p R) := by
          rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow R_pos.le, R_sq,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
      _ ≤ volume (bunka A p ∪
          ⋃ x ∈ N, {y : E2 | dist y p ≤ R ∧ ‖x - p‖ ^ 2 / 2 < ⟪y - p, x - p⟫_ℝ}) :=
          measure_mono hcov
      _ ≤ volume (bunka A p) + volume
          (⋃ x ∈ N, {y : E2 | dist y p ≤ R ∧ ‖x - p‖ ^ 2 / 2 < ⟪y - p, x - p⟫_ℝ}) :=
          measure_union_le _ _
      _ ≤ volume (bunka A p) + ∑ x ∈ N,
          volume {y : E2 | dist y p ≤ R ∧ ‖x - p‖ ^ 2 / 2 < ⟪y - p, x - p⟫_ℝ} :=
          add_le_add le_rfl (measure_biUnion_finset_le _ _)
      _ ≤ volume (bunka A p) + ∑ x ∈ N, ENNReal.ofReal (2 * lam * w ‖x - p‖) :=
          add_le_add le_rfl (Finset.sum_le_sum hseg)
      _ = _ := by rw [← ENNReal.ofReal_sum_of_nonneg hw0]
  have hfin : volume (bunka A p) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_closedBall_lt_top (x := p) (r := R)).ne
      (measure_mono fun y hy => mem_closedBall.mpr hy.1)
  have hreal : π / 3 ≤ (volume (bunka A p)).toReal + ∑ x ∈ N, 2 * lam * w ‖x - p‖ := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩) hvol
    rwa [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (Finset.sum_nonneg hw0)] at this
  rw [Finset.sum_disjSum] at hpack
  simp only [r, Sum.elim_inl, Sum.elim_inr] at hpack
  have e3 : ∑ i ∈ s, (angle (q i - p) (q' i - p) - π / 3) = 2 * ∑ i ∈ s, (H i - π / 6) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [hH]; ring
  rw [e3]
  rw [← Finset.mul_sum] at hreal
  have hlp : 2 * lam * π = π / 3 - √3 / 2 := by unfold lam; field_simp; ring
  have hl := mul_le_mul_of_nonneg_left hpack lam_pos.le
  nlinarith
private theorem bunka_ge_zaklad (A : Finset E2) (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y) (p : E2)
    (hp : p ∈ A) : √3 / 2 ≤ (volume (bunka A p)).toReal := by
  have := bunka_ge A hsep p hp (∅ : Finset Unit) (fun _ => p) (fun _ => p) (by simp) (by simp)
  simpa using this
private theorem bunka_closed (A : Finset E2) (p : E2) : IsClosed (bunka A p) := by
  have e : bunka A p = {y | dist y p ≤ R} ∩ ⋂ q ∈ A, {y | dist y p ≤ dist y q} := by
    ext y; simp [bunka]
  rw [e]
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter
    (isClosed_biInter fun q _ => isClosed_le (by fun_prop) (by fun_prop))
private theorem bunka_fin (A : Finset E2) (p : E2) : volume (bunka A p) ≠ ⊤ :=
  ne_top_of_le_ne_top (measure_closedBall_lt_top (x := p) (r := R)).ne
    (measure_mono fun _ hy => mem_closedBall.mpr hy.1)
private theorem bunky_soucet (A : Finset E2) :
    volume (⋃ p ∈ A, bunka A p) = ∑ p ∈ A, volume (bunka A p) := by
  refine measure_biUnion_finset₀ (fun p hp p' hp' hne => ?_) fun p _ =>
    (bunka_closed A p).measurableSet.nullMeasurableSet
  have hsub : bunka A p ∩ bunka A p' ⊆ (AffineSubspace.perpBisector p p' : Set E2) := fun y hy => by
    rw [SetLike.mem_coe, AffineSubspace.mem_perpBisector_iff_dist_eq]
    exact le_antisymm (hy.1.2 p' hp') (hy.2.2 p hp)
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume _
    (by rwa [Ne, AffineSubspace.perpBisector_eq_top]))
private theorem piR_le : π * R ≤ 1.814 := by
  have h1 : R ≤ 0.5774 := by
    by_contra h; push Not at h; nlinarith [R_sq, R_pos]
  nlinarith [pi_lt_d4, pi_pos, R_pos]
end Bunky
end
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (dist_sq)
open LemmaS (kriz)
open Bunky (R R_pos R_sq bunka)
namespace RafekC4
private theorem c_mod (m : ℕ) (c : ℕ → ℝ²) (hper : ∀ i, c (i + m) = c i) (i : ℕ) : c i = c (i % m) := by
  have hp : ∀ k, c (i % m + k * m) = c (i % m) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← add_assoc, hper, ih]
  have := hp (i / m)
  rwa [Nat.mod_add_div'] at this
private theorem c_ne (m : ℕ) (hm : 3 ≤ m) (c : ℕ → ℝ²) (hper : ∀ i, c (i + m) = c i)
    (hinj : ∀ i < m, ∀ j < m, c i = c j → i = j) (i : ℕ) : c i ≠ c (i + 1 + 1) := by
  intro h
  rw [c_mod m c hper i, c_mod m c hper (i + 1 + 1)] at h
  have h1 := hinj _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) h
  have h2 : i ≡ i + 1 + 1 [MOD m] := h1
  have h3 := (Nat.modEq_iff_dvd' (by omega)).mp h2
  have h4 := Nat.le_of_dvd (by omega) h3
  omega
private theorem kriz_af (a a' p y : ℝ²) (t : ℝ) :
    kriz a a' (p + t • (y - p)) = (1 - t) * kriz a a' p + t * kriz a a' y := by
  unfold kriz
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring
private theorem na_strane (v0 v1 v2 v3 b : ℝ²) (h1 : dist v1 v2 = 1) (h01 : 0 < kriz v0 v1 v2)
    (h23 : 0 < kriz v2 v3 v1) (hb0 : 0 ≤ kriz v0 v1 b) (hb1 : kriz v1 v2 b = 0)
    (hb2 : 0 ≤ kriz v2 v3 b) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ b 0 = v1 0 + s * (v2 0 - v1 0) ∧ b 1 = v1 1 + s * (v2 1 - v1 1) := by
  have hu : (v2 0 - v1 0) ^ 2 + (v2 1 - v1 1) ^ 2 = 1 := by
    have := dist_sq v1 v2; rw [h1] at this; linarith
  obtain ⟨s, hs⟩ : ∃ s, s = (b 0 - v1 0) * (v2 0 - v1 0) + (b 1 - v1 1) * (v2 1 - v1 1) :=
    ⟨_, rfl⟩
  have hk : (v2 0 - v1 0) * (b 1 - v1 1) = (v2 1 - v1 1) * (b 0 - v1 0) := by
    unfold kriz at hb1; linarith
  have e0 : b 0 = v1 0 + s * (v2 0 - v1 0) := by
    rw [hs]; linear_combination (-(b 0 - v1 0)) * hu - (v2 1 - v1 1) * hk
  have e1 : b 1 = v1 1 + s * (v2 1 - v1 1) := by
    rw [hs]; linear_combination (-(b 1 - v1 1)) * hu + (v2 0 - v1 0) * hk
  have k0 : kriz v0 v1 b = s * kriz v0 v1 v2 := by unfold kriz; rw [e0, e1]; ring
  have k2 : kriz v2 v3 b = (1 - s) * kriz v2 v3 v1 := by unfold kriz; rw [e0, e1]; ring
  rw [k0] at hb0
  rw [k2] at hb2
  have := nonneg_of_mul_nonneg_left hb0 h01
  have := nonneg_of_mul_nonneg_left hb2 h23
  exact ⟨s, by linarith, by linarith, e0, e1⟩
private theorem vystup (m : ℕ) (P Y : ℕ → ℝ) (hP : ∀ i, 0 ≤ P i) (i1 : ℕ) (hi1 : i1 < m)
    (hY : Y i1 ≤ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (∀ j < m, 0 ≤ (1 - t) * P j + t * Y j) ∧
      ∃ i0 < m, (1 - t) * P i0 + t * Y i0 = 0 := by
  classical
  obtain ⟨I, hI⟩ : ∃ I : Finset ℕ, ∀ i, i ∈ I ↔ i < m ∧ Y i ≤ 0 :=
    ⟨(Finset.range m).filter fun i => Y i ≤ 0, fun i => by simp⟩
  have hne : I.Nonempty := ⟨i1, (hI i1).mpr ⟨hi1, hY⟩⟩
  obtain ⟨i0, hi0, hmin⟩ := I.exists_min_image (fun i => P i / (P i - Y i)) hne
  have ht : ∀ i ∈ I, 0 ≤ P i / (P i - Y i) ∧ P i / (P i - Y i) ≤ 1 ∧
      (1 - P i / (P i - Y i)) * P i + P i / (P i - Y i) * Y i = 0 := by
    intro i hi
    have hy := ((hI i).mp hi).2
    have hp := hP i
    rcases eq_or_lt_of_le (show 0 ≤ P i - Y i by linarith) with h | h
    · have hp0 : P i = 0 := by linarith
      rw [← h, hp0]; simp
    · have hc := div_mul_cancel₀ (P i) h.ne'
      exact ⟨div_nonneg hp h.le, (div_le_one h).mpr (by linarith), by linear_combination -hc⟩
  obtain ⟨ht0, ht1, hz⟩ := ht i0 hi0
  refine ⟨P i0 / (P i0 - Y i0), ht0, ht1, fun j hj => ?_, i0, ((hI i0).mp hi0).1, hz⟩
  rcases lt_or_ge 0 (Y j) with hy | hy
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (hP j), mul_nonneg ht0 hy.le]
  · have hj' : j ∈ I := (hI j).mpr ⟨hj, hy⟩
    have h1 : P i0 / (P i0 - Y i0) ≤ P j / (P j - Y j) := hmin j hj'
    obtain ⟨-, -, h3⟩ := ht j hj'
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ P j - Y j by linarith [hP j])]
private noncomputable def sour (a a' y : ℝ²) : ℝ × ℝ :=
  ((a' 0 - a 0) * (y 0 - a 0) + (a' 1 - a 1) * (y 1 - a 1),
    -(a' 1 - a 1) * (y 0 - a 0) + (a' 0 - a 0) * (y 1 - a 1))
private def obd (a a' : ℝ²) : Set ℝ² := sour a a' ⁻¹' (Icc (0:ℝ) 1 ×ˢ Icc (-R) R)
private theorem obd_vol (a a' : ℝ²) (h : dist a a' = 1) : volume (obd a a') = ENNReal.ofReal (2 * R) := by
  have hu : (a' 0 - a 0) ^ 2 + (a' 1 - a 1) ^ 2 = 1 := by
    have := dist_sq a a'; rw [h] at this; linarith
  have hmp : MeasurePreserving (sour a a') volume volume := by
    have h2 := (Bunky.rot _ _ hu).comp (measurePreserving_sub_right volume a)
    have e : sour a a' = (fun y : ℝ² => ((a' 0 - a 0) * y 0 + (a' 1 - a 1) * y 1,
        -(a' 1 - a 1) * y 0 + (a' 0 - a 0) * y 1)) ∘ (fun y => y - a) := by
      funext y; simp [sour]
    rw [e]; exact h2
  unfold obd
  rw [hmp.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring
private theorem stadion (a a' y : ℝ²) (h : dist a a' = 1) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (b : ℝ²)
    (hb0 : b 0 = a 0 + s * (a' 0 - a 0)) (hb1 : b 1 = a 1 + s * (a' 1 - a 1))
    (hy : dist y b ≤ R) : y ∈ obd a a' ∨ dist y a ≤ R ∨ dist y a' ≤ R := by
  have hu : (a' 0 - a 0) ^ 2 + (a' 1 - a 1) ^ 2 = 1 := by
    have := dist_sq a a'; rw [h] at this; linarith
  have hR := R_pos
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (sour a a' y).1 := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (sour a a' y).2 := ⟨_, rfl⟩
  have hσ' : σ = (a' 0 - a 0) * (y 0 - a 0) + (a' 1 - a 1) * (y 1 - a 1) := hσ
  have hτ' : τ = -(a' 1 - a 1) * (y 0 - a 0) + (a' 0 - a 0) * (y 1 - a 1) := hτ
  have hyb : (σ - s) ^ 2 + τ ^ 2 ≤ R ^ 2 := by
    have h1 := dist_sq y b
    have h2 : dist y b ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg hy 2
    have e : (y 0 - b 0) ^ 2 + (y 1 - b 1) ^ 2 = (σ - s) ^ 2 + τ ^ 2 := by
      rw [hb0, hb1, hσ', hτ']
      linear_combination (s ^ 2 - (y 0 - a 0) ^ 2 - (y 1 - a 1) ^ 2) * hu
    linarith
  rcases lt_or_ge σ 0 with h0 | h0
  · right; left
    have h1 := dist_sq y a
    have e : (y 0 - a 0) ^ 2 + (y 1 - a 1) ^ 2 = σ ^ 2 + τ ^ 2 := by
      rw [hσ', hτ']
      linear_combination (-(y 0 - a 0) ^ 2 - (y 1 - a 1) ^ 2) * hu
    have h3 : dist y a ^ 2 ≤ R ^ 2 := by
      nlinarith [mul_nonneg hs0 (show 0 ≤ s - 2 * σ by linarith)]
    exact (abs_le_of_sq_le_sq' h3 hR.le).2
  rcases lt_or_ge 1 σ with h1 | h1
  · right; right
    have h2 := dist_sq y a'
    have e : (y 0 - a' 0) ^ 2 + (y 1 - a' 1) ^ 2 = (σ - 1) ^ 2 + τ ^ 2 := by
      rw [hσ', hτ']
      linear_combination (1 - (y 0 - a 0) ^ 2 - (y 1 - a 1) ^ 2) * hu
    have h3 : dist y a' ^ 2 ≤ R ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (show 0 ≤ 2 * σ - s - 1 by linarith)]
    exact (abs_le_of_sq_le_sq' h3 hR.le).2
  · left
    show sour a a' y ∈ Icc (0:ℝ) 1 ×ˢ Icc (-R) R
    rw [Set.mem_prod, ← hσ, ← hτ]
    exact ⟨⟨h0, h1⟩, abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (σ - s)]) hR.le⟩
private theorem pokryti (A : Finset ℝ²) (m : ℕ) (c : ℕ → ℝ²) (O : Rafek.Obvod A m c)
    (p : ℝ²) (hp : p ∈ A) (y : ℝ²) (hy : dist y p ≤ R) :
    y ∈ convexHull ℝ (A : Set ℝ²) ∨ ∃ i < m, y ∈ obd (c i) (c (i + 1)) ∨ dist y (c i) ≤ R := by
  obtain ⟨hm, hcA, hper, hinj, hd, hc⟩ := O
  by_cases hin : ∀ i, 0 < kriz (c i) (c (i + 1)) y
  · exact Or.inl (LemmaS.v_obalu _ m hm c hcA (by simpa using hper 0) y hin)
  right
  push Not at hin
  obtain ⟨i1, hi1⟩ := hin
  have hm0 : 0 < m := by omega
  have hc1 : ∀ i, c (i + 1) = c (i % m + 1) := fun i => by
    rw [c_mod m c hper (i + 1), c_mod m c hper (i % m + 1), Nat.mod_add_mod]
  have hkz : ∀ j z, kriz (c j) (c (j + 1)) z = kriz (c (j % m)) (c (j % m + 1)) z :=
    fun j z => by rw [← hc1 j, ← c_mod m c hper j]
  have hY1 : kriz (c (i1 % m)) (c (i1 % m + 1)) y ≤ 0 := by rw [← hkz]; exact hi1
  obtain ⟨t, ht0, ht1, hall, i0, hi0, hzero⟩ := vystup m
    (fun j => kriz (c j) (c (j + 1)) p) (fun j => kriz (c j) (c (j + 1)) y)
    (fun j => Sirka.kriz_nonneg A _ _ p hp (hc j)) (i1 % m) (Nat.mod_lt _ hm0) hY1
  have hbj : ∀ j, 0 ≤ kriz (c j) (c (j + 1)) (p + t • (y - p)) := by
    intro j
    rw [hkz, kriz_af]
    exact hall _ (Nat.mod_lt _ hm0)
  have hb1 : kriz (c i0) (c (i0 + 1)) (p + t • (y - p)) = 0 := by rw [kriz_af]; exact hzero
  have hne : ∀ i, c i ≠ c (i + 1) := fun i h => by
    have := hd i; rw [h, dist_self] at this; norm_num at this
  obtain ⟨j, hj⟩ : ∃ j, j + 1 = i0 + m := ⟨i0 + m - 1, by omega⟩
  have hj1 : c (j + 1) = c i0 := by rw [hj]; exact hper i0
  have hj2 : c (j + 1 + 1) = c (i0 + 1) := by
    rw [show j + 1 + 1 = i0 + 1 + m by omega]; exact hper _
  have h01 : 0 < kriz (c j) (c i0) (c (i0 + 1)) := by
    have := hc j (c (i0 + 1)) (hcA _)
      (fun h => c_ne m hm c hper hinj j (by rw [hj2]; exact h.symm))
      (by rw [hj1]; exact (hne i0).symm)
    rwa [hj1] at this
  have h23 : 0 < kriz (c (i0 + 1)) (c (i0 + 1 + 1)) (c i0) :=
    hc (i0 + 1) (c i0) (hcA _) (hne i0) (c_ne m hm c hper hinj i0)
  have hb0 : 0 ≤ kriz (c j) (c i0) (p + t • (y - p)) := by
    have := hbj j; rwa [hj1] at this
  obtain ⟨s, hs0, hs1, e0, e1⟩ := na_strane (c j) (c i0) (c (i0 + 1)) (c (i0 + 1 + 1)) _
    (hd i0) h01 h23 hb0 hb1 (hbj (i0 + 1))
  have hyb : dist y (p + t • (y - p)) ≤ R := by
    have e : y - (p + t • (y - p)) = (1 - t) • (y - p) := by module
    rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      ← dist_eq_norm]
    nlinarith [mul_nonneg ht0 (dist_nonneg (x := y) (y := p))]
  rcases stadion (c i0) (c (i0 + 1)) y (hd i0) s hs0 hs1 _ e0 e1 hyb with h | h | h
  · exact ⟨i0, hi0, Or.inl h⟩
  · exact ⟨i0, hi0, Or.inr h⟩
  · rcases Nat.lt_or_ge (i0 + 1) m with h' | h'
    · exact ⟨i0 + 1, h', Or.inr h⟩
    · refine ⟨0, hm0, Or.inr ?_⟩
      have e : c (i0 + 1) = c 0 := by rw [show i0 + 1 = 0 + m by omega]; exact hper 0
      rwa [e] at h
private theorem obsah (A : Finset ℝ²) (m : ℕ) (c : ℕ → ℝ²) (O : Rafek.Obvod A m c)
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y) :
    (A.card : ℝ) * (√3 / 2)
      ≤ (volume (convexHull ℝ (A : Set ℝ²))).toReal + m * (2 * R + π / 3) := by
  have hR := R_pos
  have hd := O.unit
  have hsub : (⋃ p ∈ A, bunka A p) ⊆ convexHull ℝ (A : Set ℝ²) ∪
      ⋃ i ∈ Finset.range m, (obd (c i) (c (i + 1)) ∪ closedBall (c i) R) := by
    intro y hy
    obtain ⟨p, hp, hy⟩ := Set.mem_iUnion₂.mp hy
    rcases pokryti A m c O p hp y hy.1 with h | ⟨i, hi, h⟩
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi,
        h.imp id mem_closedBall.mpr⟩)
  have hball : ∀ x : ℝ², ENNReal.ofReal (π / 3) = volume (closedBall x R) := fun x => by
    rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow R_pos.le, R_sq,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  have hkus : ∀ i, volume (obd (c i) (c (i + 1)) ∪ closedBall (c i) R)
      ≤ ENNReal.ofReal (2 * R + π / 3) := fun i => by
    refine (measure_union_le _ _).trans (le_of_eq ?_)
    rw [obd_vol _ _ (hd i), ← hball (c i), ← ENNReal.ofReal_add (by linarith) (by positivity)]
  have h1 : volume (⋃ p ∈ A, bunka A p)
      ≤ volume (convexHull ℝ (A : Set ℝ²)) + ENNReal.ofReal (m * (2 * R + π / 3)) := by
    calc volume (⋃ p ∈ A, bunka A p)
        ≤ volume (convexHull ℝ (A : Set ℝ²) ∪
          ⋃ i ∈ Finset.range m, (obd (c i) (c (i + 1)) ∪ closedBall (c i) R)) :=
          measure_mono hsub
      _ ≤ volume (convexHull ℝ (A : Set ℝ²)) + volume
          (⋃ i ∈ Finset.range m, (obd (c i) (c (i + 1)) ∪ closedBall (c i) R)) :=
          measure_union_le _ _
      _ ≤ volume (convexHull ℝ (A : Set ℝ²)) + ∑ i ∈ Finset.range m,
          volume (obd (c i) (c (i + 1)) ∪ closedBall (c i) R) :=
          add_le_add le_rfl (measure_biUnion_finset_le _ _)
      _ ≤ volume (convexHull ℝ (A : Set ℝ²)) + ∑ _i ∈ Finset.range m,
          ENNReal.ofReal (2 * R + π / 3) :=
          add_le_add le_rfl (Finset.sum_le_sum fun i _ => hkus i)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast m,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
  have hfin : volume (convexHull ℝ (A : Set ℝ²)) ≠ ⊤ :=
    (isBounded_convexHull.mpr A.finite_toSet.isBounded).measure_lt_top.ne
  have h0 : (0:ℝ) ≤ m * (2 * R + π / 3) :=
    mul_nonneg (Nat.cast_nonneg m) (by positivity)
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩) h1
  rw [Bunky.bunky_soucet, ENNReal.toReal_sum fun p _ => Bunky.bunka_fin A p,
    ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal h0] at h2
  have h3 : (A.card : ℝ) * (√3 / 2) ≤ ∑ p ∈ A, (volume (bunka A p)).toReal := by
    calc (A.card : ℝ) * (√3 / 2) = ∑ _p ∈ A, √3 / 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun p hp => Bunky.bunka_ge_zaklad A hsep p hp
  linarith
private theorem hustota {A : Finset ℝ²} (hust : diam (A : Set ℝ²) ≤ √(2 * √3 / π * A.card)) :
    π * diam (A : Set ℝ²) ^ 2 / 4 ≤ A.card * (√3 / 2) := by
  have h2 := pow_le_pow_left₀ diam_nonneg hust 2
  rw [sq_sqrt (by positivity)] at h2
  calc π * diam (A : Set ℝ²) ^ 2 / 4 ≤ π * (2 * √3 / π * A.card) / 4 := by gcongr
    _ = A.card * (√3 / 2) := by field_simp; ring
private theorem obsah_S (A : Finset ℝ²) (hcard : 65 ≤ A.card) :
    let D := diam (A : Set ℝ²)
    let V := A.filter (∃ q ∈ A, dist · q=D)
    (∀ p∈A, ∀ q∈A, p≠q→1 ≤ dist p q)→
    (∀ v∈V, 2 ≤ (V.filter (dist v ·=1)).card)→
    (V.card : ℝ) ≤ π * D ∧
    (A.card : ℝ) * (√3 / 2)
      ≤ (volume (convexHull ℝ (A : Set ℝ²))).toReal + V.card * (2 * R + π / 3) ∧
    (A.card : ℝ) * (√3 / 2) - 7 * D ≤ (volume (convexHull ℝ (A : Set ℝ²))).toReal := by
  intro D V hsep hdeg
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨-, -, -, -, h3, c, hper, hinj, hmem, hc⟩ := LemmaS.lemmaS A hcard hsep hdeg
  have hVA : V ⊆ A := Finset.filter_subset _ _
  have hm0 : 0 < V.card := lt_of_lt_of_le (by norm_num) h3
  have hcA := Sirka.c_mem A V V.card hm0 c hper hmem hVA
  obtain ⟨hw, hint, -⟩ := Sirka.sirka_schodek A hcard hA hsep hdeg
  have hmD : (V.card : ℝ) ≤ π * D := by
    have h := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => D) pi_pos.le
      ((Sirka.sirka_spojita A hA).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun θ _ => hw θ)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    exact hint.symm.trans_le h
  have hob := obsah A V.card c ⟨h3, hcA, hper, hinj, fun i => (hc i).1, fun i => (hc i).2⟩ hsep
  have hD0 : 0 ≤ D := diam_nonneg
  have hR := R_pos
  have hk : (V.card : ℝ) * (2 * R + π / 3) ≤ 7 * D := by
    have h1 := Bunky.piR_le
    have h2 := pi_lt_d4
    have h5 : π ^ 2 ≤ 9.87 := by nlinarith [mul_pos pi_pos (sub_pos.mpr h2)]
    calc (V.card : ℝ) * (2 * R + π / 3) ≤ (π * D) * (2 * R + π / 3) :=
          mul_le_mul_of_nonneg_right hmD (by positivity)
      _ = D * (2 * (π * R) + π ^ 2 / 3) := by ring
      _ ≤ D * 7 := mul_le_mul_of_nonneg_left (by linarith) hD0
      _ = 7 * D := by ring
  exact ⟨hmD, hob, by linarith⟩
private theorem c4 (A : Finset ℝ²) (hcard : 65 ≤ A.card) :
    let D := diam (A : Set ℝ²)
    let V := A.filter (∃ q ∈ A, dist · q=D)
    (∀ p∈A, ∀ q∈A, p≠q→1 ≤ dist p q)→
    (∀ v∈V, 2 ≤ (V.filter (dist v ·=1)).card)→
    D < √(2 * √3 / π * A.card) - 43 / 1250 →
    π * D ^ 2 / 4 - 7 * D ≤ (volume (convexHull ℝ (A : Set ℝ²))).toReal := by
  intro D V hsep hdeg hust
  have h1 := (obsah_S A hcard hsep hdeg).2.2
  have h2 := hustota (A := A) (by linarith)
  linarith
end RafekC4
end
section
open Set Metric MeasureTheory Real Filter
open scoped InnerProductSpace EuclideanGeometry
open private contactDarts
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Kostra
open Most
private theorem karta65 {A : Finset ℝ²} (h : diam (A : Set ℝ²) < √(2 * √3 / π * A.card) - 43 / 1250)
    (hD : 9 ≤ diam (A : Set ℝ²)) : 65 ≤ A.card := by
  have hp := pi_gt_three
  have h1 : 9 < √(2 * √3 / π * A.card) := by linarith
  rw [lt_sqrt (by norm_num)] at h1
  have h3 : √3 ≤ 1.74 := by rw [sqrt_le_left (by norm_num)]; norm_num
  have h2 : 2 * √3 / π ≤ 1.16 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have h4 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) A.card)
  have h5 : (65 : ℝ) < A.card + 1 := by nlinarith
  have : 65 < A.card + 1 := by exact_mod_cast h5
  omega
private theorem c7 : C7 := by
  classical
  intro δ hδ
  obtain ⟨K, hK⟩ := Rafek.zaver 7 (by norm_num)
  refine ⟨max 9 ((K / δ) ^ 2), fun A V I B h O hv hD => ?_⟩
  have hD9 := (le_max_left _ _).trans hD
  have hD2 := (le_max_right _ _).trans hD
  have hVe : ∀ inst : DecidablePred fun x => ∃ q ∈ A, dist x q = diam (A : Set ℝ²),
      @Finset.filter _ (fun x => ∃ q ∈ A, dist x q = diam (A : Set ℝ²)) inst A = V := fun inst => by
    ext x; rw [h.hV, Finset.mem_filter]
  have hc := karta65 hv.hust hD9
  have key := hK A hc h.sep
  have c4 := RafekC4.c4 A hc h.sep
  simp only [hVe] at key c4
  obtain ⟨c, z, -, -, hz, -⟩ := key h.deg hv.obvod (c4 h.deg hv.hust)
  refine ⟨z, fun v hv => ?_⟩
  have h1 := hz v hv
  rw [dist_eq_norm]
  refine h1.trans ?_
  set D := diam (A : Set ℝ²)
  have hD0 : 0 < D := by linarith
  rw [← sqrt_eq_rpow]
  have h2 : K / δ ≤ √D := (le_abs_self _).trans (abs_le_sqrt hD2)
  rw [div_le_iff₀ hδ] at h2
  calc K * √D ≤ √D * δ * √D := mul_le_mul_of_nonneg_right h2 (sqrt_nonneg _)
    _ = δ * D := by rw [mul_right_comm, mul_self_sqrt hD0.le, mul_comm]
end Kostra
end
section
namespace Kostra
private theorem plus_z_D (h3 : D3) (h4 : D4) (h5 : D5) (h6 : D6) : Prihrada.TrussBoundPlus :=
  plus_z_casti' h3 h4 h5 h6 c7
private theorem list4_z_D (h3 : D3) (h4 : D4) (h5 : D5) (h6 : D6) : Prihrada.DeepOpen :=
  Prihrada.deepOpen_of_plus (plus_z_D h3 h4 h5 h6)
end Kostra
end
namespace OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
open Kostra Most
def H1 : Prop := ∀ (K : ℕ) (β₁ η κ z : ℝ), 0 < K → 0 < β₁ → β₁ ≤ 1 / 10 ^ 6 → 0 < η → η < π / 360 →
  η < π / K → 0 < κ → κ ≤ 1 / 1000 → 0 < z →
  ∃ δ > 0, ∃ D₁ : ℝ, ∀ A V I C (h : Sit A V I C) O, Vst A V I C h O → let D := diam (A : Set ℝ²)
  D₁ ≤ D → ∀ c, Blizko V D δ c → exc h.sepC O < 2 * V.card →
  (strany h.sepC O c ((1 / 2 - β₁) * D) : ℝ) < κ * D → Male h.sepC O A c ((1 / 2 - β₁) * D) κ D →
  ∀ Θ, Orientace h.sepC O c ((1 / 2 - 2 * β₁) * D) η D Θ →
  (V.card : ℝ) + (5 / 100 * π / 30 - (41.8 / K + 21 / 20 *
    (160 * K * β₁ + 6 * K * (7 * √β₁ + 5 * κ) + 2 * η + 2 * κ)) - z) * D ≤ exc h.sepC O
def H2 : Prop := ∀ β₁ η κ : ℝ, 0 < β₁ → β₁ ≤ 1 / 100 → 0 < η → η ≤ 1 / 10 → 0 < κ → κ ≤ β₁ * η / 10 ^ 6 →
  ∃ δ > 0, ∃ D₁ : ℝ, ∀ A V I C (h : Sit A V I C) O, Vst A V I C h O → let D := diam (A : Set ℝ²)
  D₁ ≤ D → ∀ c, Blizko V D δ c → (strany h.sepC O c ((1 / 2 - β₁) * D) : ℝ) < κ * D →
  Male h.sepC O A c ((1 / 2 - β₁) * D) κ D → ∃ Θ, Orientace h.sepC O c ((1 / 2 - 2 * β₁) * D) η D Θ
def H3 : Prop := ∀ ε β₁ z : ℝ, 0 < ε → ε ≤ 1 / 100 → 0 < β₁ → β₁ ≤ 1 / 100 → 0 < z →
  ∃ δ > 0, ∃ D₁ : ℝ, ∀ A V I C (h : Sit A V I C) O, Vst A V I C h O →
  let D := diam (A : Set ℝ²)
  D₁ ≤ D → ∀ c, Blizko V D δ c → exc h.sepC O < 2 * V.card →
  ∃ β, 0 < β ∧ β ≤ ε ^ 3 * β₁ ∧
    (V.card : ℝ) - exc h.sepC O ≤ (480 * ε + z) * D - strany h.sepC O c ((1 / 2 - β) * D) / 5
def H4 : Prop := ∀ A V I C (h : Sit A V I C) O, Vst A V I C h O → let D := diam (A : Set ℝ²)
  100 ≤ D → ∀ c, ∀ f ∈ hvezdy h.sepC O, ball c ((1 / 2 - 1 / 200) * D) ⊆ telo f →
  (V.card : ℤ) - exc h.sepC O ≤ 4
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := Kostra.list4_z_D
end OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
