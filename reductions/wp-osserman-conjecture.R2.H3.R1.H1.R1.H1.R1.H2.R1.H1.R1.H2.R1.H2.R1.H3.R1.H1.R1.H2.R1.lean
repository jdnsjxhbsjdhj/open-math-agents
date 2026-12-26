import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-
Sub-reduction of the (7; 3, 1, 4) middle-simple-eigenvalue regime of the 16-dimensional Osserman
conjecture (where multiplicity 3 lies alone on one side of multiplicity 7, and the simple
eigenvalue lies strictly between multiplicities 7 and 4):
  * H1: Shifted Gram rigidity of the simple middle eigenvalue c (0 < c < b, a < 0): for every
    unit vector u and kernel vector w of the shifted Jacobi operator, L(u,w) L(u,w)^T acts by
    c^2 |w|^2 on the simple eigenspace im(R u).
  * H2: From simple-eigenvalue Gram rigidity, orthogonal deflation onto the rank-4 eigenspace Q u
    yields negative-block rigidity and cube-vanishing (J_C(z))^3 = 0 on the complex null cone.
  * H3: From cube-vanishing on the complex null cone, odd-degree polynomial factorization of the
    rank-one eigenprojection R and null-cone norm descent show that R is quadratic on S^15.

Credit: @bigdegenenergy
-/

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1

open scoped BigOperators
open Matrix

/-- Shifted Gram rigidity of the simple middle eigenvalue `0 < c < b` with `a < 0` and traces
`3, 4, 1`: for every unit vector `u` and kernel vector `w` of the shifted Jacobi operator, the
Gram operator `L(u, w) L(u, w)^T` acts as `c^2 |w|^2` on `im(R u)`. -/
def H1 : Prop :=
  ∀ (T : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (a b c : ℝ)
    (P Q R : (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ),
    ((∀ i j k l, T i j k l = -T j i k l) ∧ (∀ i j k l, T i j k l = -T i j l k) ∧
      (∀ i j k l, T i j k l + T j k i l + T k i j l = 0)) →
    (a < 0 ∧ 0 < c ∧ c < b) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (P u).transpose = P u ∧ (Q u).transpose = Q u ∧ (R u).transpose = R u ∧
      P u * P u = P u ∧ Q u * Q u = Q u ∧ R u * R u = R u ∧
      P u * Q u = 0 ∧ P u * R u = 0 ∧ Q u * R u = 0 ∧
      (P u).trace = 3 ∧ (Q u).trace = 4 ∧ (R u).trace = 1 ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l) = a • P u + b • Q u + c • R u) →
    ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      ∀ w : Fin 16 → ℝ, (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l).mulVec w = 0 →
        ∀ z : Fin 16 → ℝ, (R u).mulVec z = z →
          (Matrix.of fun l m => ∑ i, ∑ j, w i * u j * (T i j m l + T i m j l)).mulVec
            ((Matrix.of fun l m => ∑ i, ∑ j, w i * u j * (T i j m l + T i m j l)).transpose.mulVec z) =
            (c ^ 2 * ∑ i, w i * w i) • z

/-- Given simple-eigenvalue Gram rigidity on `im(R u)`, negative-block rigidity and complexified
kernel polynomial transfer force the cube of the complexified Jacobi matrix to vanish at every
complex null vector. -/
def H2 : Prop :=
  ∀ (T : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (a b c : ℝ)
    (P Q R : (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ),
    ((∀ i j k l, T i j k l = -T j i k l) ∧ (∀ i j k l, T i j k l = -T i j l k) ∧
      (∀ i j k l, T i j k l + T j k i l + T k i j l = 0)) →
    (a < 0 ∧ 0 < c ∧ c < b) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (P u).transpose = P u ∧ (Q u).transpose = Q u ∧ (R u).transpose = R u ∧
      P u * P u = P u ∧ Q u * Q u = Q u ∧ R u * R u = R u ∧
      P u * Q u = 0 ∧ P u * R u = 0 ∧ Q u * R u = 0 ∧
      (P u).trace = 3 ∧ (Q u).trace = 4 ∧ (R u).trace = 1 ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l) = a • P u + b • Q u + c • R u) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      ∀ w : Fin 16 → ℝ, (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l).mulVec w = 0 →
        ∀ z : Fin 16 → ℝ, (R u).mulVec z = z →
          (Matrix.of fun l m => ∑ i, ∑ j, w i * u j * (T i j m l + T i m j l)).mulVec
            ((Matrix.of fun l m => ∑ i, ∑ j, w i * u j * (T i j m l + T i m j l)).transpose.mulVec z) =
            (c ^ 2 * ∑ i, w i * w i) • z) →
    ∀ z : Fin 16 → ℂ, ∑ i, z i * z i = 0 →
      (Matrix.of fun l i => ∑ j, ∑ k, z j * z k * (T i j k l : ℂ)) *
        ((Matrix.of fun l i => ∑ j, ∑ k, z j * z k * (T i j k l : ℂ)) *
          (Matrix.of fun l i => ∑ j, ∑ k, z j * z k * (T i j k l : ℂ))) = 0

/-- Given cube-vanishing of the complexified Jacobi matrix on the complex null cone, odd-degree
polynomial factorization of the rank-one eigenprojection `R` and null-cone norm division yield
a quadratic tensor representation of `R` on the unit sphere. -/
def H3 : Prop :=
  ∀ (T : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (a b c : ℝ)
    (P Q R : (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ),
    ((∀ i j k l, T i j k l = -T j i k l) ∧ (∀ i j k l, T i j k l = -T i j l k) ∧
      (∀ i j k l, T i j k l + T j k i l + T k i j l = 0)) →
    (a < 0 ∧ 0 < c ∧ c < b) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (P u).transpose = P u ∧ (Q u).transpose = Q u ∧ (R u).transpose = R u ∧
      P u * P u = P u ∧ Q u * Q u = Q u ∧ R u * R u = R u ∧
      P u * Q u = 0 ∧ P u * R u = 0 ∧ Q u * R u = 0 ∧
      (P u).trace = 3 ∧ (Q u).trace = 4 ∧ (R u).trace = 1 ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l) = a • P u + b • Q u + c • R u) →
    (∀ z : Fin 16 → ℂ, ∑ i, z i * z i = 0 →
      (Matrix.of fun l i => ∑ j, ∑ k, z j * z k * (T i j k l : ℂ)) *
        ((Matrix.of fun l i => ∑ j, ∑ k, z j * z k * (T i j k l : ℂ)) *
          (Matrix.of fun l i => ∑ j, ∑ k, z j * z k * (T i j k l : ℂ))) = 0) →
    ∃ B : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * B i l j k) = R u

lemma shift_case (h1 : H1) (h2 : H2) (h3 : H3)
    (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ)
    (hR : (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0))
    (h : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧
        (E t u).trace = (m t : ℝ) ∧
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u)
    {α β γ δ : ℝ} (hβ : β ∈ σ) (hγ : γ ∈ σ) (hδ : δ ∈ σ)
    (hβγ : β ≠ γ) (hβδ : β ≠ δ) (hγδ : γ ≠ δ)
    (hsum : ∀ f : ℝ → Matrix (Fin 16) (Fin 16) ℝ, ∑ t ∈ σ, f t = f α + (f β + (f γ + f δ)))
    (mb : m β = 3) (mg : m γ = 4) (md : m δ = 1)
    {ε : ℝ} (e1 : ε * (β - α) < 0) (e3 : 0 < ε * (δ - α)) (e4 : ε * (δ - α) < ε * (γ - α)) :
    ∃ t ∈ σ, ∃ B : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ u : Fin 16 → ℝ,
      ∑ i, u i * u i = 1 → (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * B i l j k) = E t u := by
  classical
  obtain ⟨hR1, hR2, hR3⟩ := hR
  let I : Matrix (Fin 16) (Fin 16) ℝ := 1
  have hI : ∀ p q, I p q = I q p := fun p q =>
    congrFun (congrFun (transpose_one (n := Fin 16) (α := ℝ)).symm p) q
  let T : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ := fun i j k l =>
    ε * (R i j k l - α * (I l i * I j k - I l j * I i k))
  have hTcurv : (∀ i j k l, T i j k l = -T j i k l) ∧ (∀ i j k l, T i j k l = -T i j l k) ∧
      (∀ i j k l, T i j k l + T j k i l + T k i j l = 0) := by
    refine ⟨fun i j k l => ?_, fun i j k l => ?_, fun i j k l => ?_⟩
    · show ε * (R i j k l - α * (I l i * I j k - I l j * I i k)) =
        -(ε * (R j i k l - α * (I l j * I i k - I l i * I j k)))
      linear_combination ε * hR1 i j k l
    · show ε * (R i j k l - α * (I l i * I j k - I l j * I i k)) =
        -(ε * (R i j l k - α * (I k i * I j l - I k j * I i l)))
      rw [hI k i, hI j l, hI k j, hI i l]
      linear_combination ε * hR2 i j k l
    · show ε * (R i j k l - α * (I l i * I j k - I l j * I i k)) +
        ε * (R j k i l - α * (I l j * I k i - I l k * I j i)) +
        ε * (R k i j l - α * (I l k * I i j - I l i * I k j)) = 0
      rw [hI k i, hI j i, hI k j]
      linear_combination ε * hR3 i j k l
  have hJu : ∀ u : Fin 16 → ℝ,
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec u = 0 := by
    intro u
    ext l
    simp only [mulVec, dotProduct, of_apply, Pi.zero_apply]
    have e : ∑ i, (∑ j, ∑ k, u j * u k * R i j k l) * u i =
        -∑ i, (∑ j, ∑ k, u j * u k * R i j k l) * u i := by
      conv_lhs => simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      rw [hR1 j i k l]
      ring
    linarith
  have hsh : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l) =
      ε • ((Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) - α • (1 - vecMulVec u u)) := by
    intro u hu
    ext l i
    have s1 : ∑ j, ∑ k, u j * u k * I j k = 1 := by
      rw [← hu]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [I, Matrix.one_apply]
    have s2 : ∑ j, ∑ k, u j * u k * (I l j * I i k) = u l * u i := by
      simp [I, Matrix.one_apply]
    simp only [of_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    have s3 : ∑ j, ∑ k, u j * u k * T i j k l = ε * ((∑ j, ∑ k, u j * u k * R i j k l) -
        α * (I l i * (∑ j, ∑ k, u j * u k * I j k) - ∑ j, ∑ k, u j * u k * (I l j * I i k))) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      show u j * u k * (ε * (R i j k l - α * (I l i * I j k - I l j * I i k))) = _
      ring
    rw [s3, s1, s2, mul_one]
  have hspec : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (E β u).transpose = E β u ∧ (E γ u).transpose = E γ u ∧ (E δ u).transpose = E δ u ∧
      E β u * E β u = E β u ∧ E γ u * E γ u = E γ u ∧ E δ u * E δ u = E δ u ∧
      E β u * E γ u = 0 ∧ E β u * E δ u = 0 ∧ E γ u * E δ u = 0 ∧
      (E β u).trace = 3 ∧ (E γ u).trace = 4 ∧ (E δ u).trace = 1 ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l) =
        (ε * (β - α)) • E β u + (ε * (γ - α)) • E γ u + (ε * (δ - α)) • E δ u := by
    intro u hu
    obtain ⟨k1, k2, k3⟩ := h u hu
    refine ⟨(k1 β hβ).1, (k1 γ hγ).1, (k1 δ hδ).1,
      (k1 β hβ).2.1, (k1 γ hγ).2.1, (k1 δ hδ).2.1,
      k2 β hβ γ hγ hβγ, k2 β hβ δ hδ hβδ, k2 γ hγ δ hδ hγδ,
      by rw [(k1 β hβ).2.2.1, mb]; norm_num,
      by rw [(k1 γ hγ).2.2.1, mg]; norm_num,
      by rw [(k1 δ hδ).2.2.1, md]; norm_num, ?_⟩
    have eR : (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) =
        α • E α u + (β • E β u + (γ • E γ u + δ • E δ u)) := by
      rw [← hsum fun t => t • E t u]
      have eJ : (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * (1 - vecMulVec u u) =
          Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_vecMulVec, hJu]
        simp
      conv_lhs => rw [← eJ, ← k3, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s hs => (k1 s hs).2.2.2
    rw [hsh u hu, eR, ← k3, hsum fun t => E t u]
    module
  have hord : ε * (β - α) < 0 ∧ 0 < ε * (δ - α) ∧ ε * (δ - α) < ε * (γ - α) := ⟨e1, e3, e4⟩
  have hrig := h1 T (ε * (β - α)) (ε * (γ - α)) (ε * (δ - α)) (E β) (E γ) (E δ) hTcurv hord hspec
  have hcub := h2 T (ε * (β - α)) (ε * (γ - α)) (ε * (δ - α)) (E β) (E γ) (E δ) hTcurv hord hspec hrig
  obtain ⟨B, hB⟩ := h3 T (ε * (β - α)) (ε * (γ - α)) (ε * (δ - α)) (E β) (E γ) (E δ) hTcurv hord hspec hcub
  exact ⟨δ, hδ, B, hB⟩

theorem main : H1 → H2 → H3 →
    OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  classical
  intro h1 h2 h3 R σ m E hR h h4 h7
  obtain ⟨α, hα, β, hβ, γ, hγ, δ, hδ, m1, m2, m3, m4, ho⟩ := h7
  have o1 : α ≠ β := by rintro rfl; omega
  have o2 : α ≠ γ := by rintro rfl; omega
  have o3 : α ≠ δ := by rintro rfl; omega
  have o4 : β ≠ γ := by rintro rfl; omega
  have o5 : β ≠ δ := by rintro rfl; omega
  have o6 : γ ≠ δ := by rintro rfl; omega
  have sum4 : ∀ (f : ℝ → Matrix (Fin 16) (Fin 16) ℝ),
      ∑ t ∈ ({α, β, γ, δ} : Finset ℝ), f t = f α + (f β + (f γ + f δ)) := fun f => by
    rw [Finset.sum_insert (by simp [o1, o2, o3]),
      Finset.sum_insert (by simp [o4, o5]),
      Finset.sum_pair o6]
  have sub : ({α, β, γ, δ} : Finset ℝ) ⊆ σ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have c4 : ({α, β, γ, δ} : Finset ℝ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [o1, o2, o3]),
      Finset.card_insert_of_notMem (by simp [o4, o5]),
      Finset.card_pair o6]
  have hσ : ({α, β, γ, δ} : Finset ℝ) = σ := Finset.eq_of_subset_of_card_le sub (by rw [h4, c4])
  have hsum : ∀ (f : ℝ → Matrix (Fin 16) (Fin 16) ℝ), ∑ t ∈ σ, f t = f α + (f β + (f γ + f δ)) :=
    fun f => by
      conv_lhs => rw [← hσ]
      exact sum4 f
  rcases ho with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
  · exact shift_case h1 h2 h3 R σ m E hR h hβ hγ hδ o4 o5 o6 hsum m2 m3 m4 (ε := 1)
      (by linarith) (by linarith) (by linarith)
  · exact shift_case h1 h2 h3 R σ m E hR h hβ hγ hδ o4 o5 o6 hsum m2 m3 m4 (ε := -1)
      (by linarith) (by linarith) (by linarith)

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
