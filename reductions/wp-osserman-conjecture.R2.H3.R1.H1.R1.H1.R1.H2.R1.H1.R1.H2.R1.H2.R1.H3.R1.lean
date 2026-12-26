import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-
Dimension 16, at least four tangent Jacobi eigenvalues, the large eigenvalue lies strictly between two
eigenvalues of multiplicity at least three.

The multiplicities add up to 15, so the pattern is (8; 3, 3, 1), (7; 4, 3, 1), (7; 3, 3, 2) or
(7; 3, 3, 1, 1). This file proves the case in which the large eigenvalue has multiplicity eight.
H1 is the pattern (7; 4, 3, 1). H2 is the case of multiplicity seven with all others at most three.

Proof for (8; 3, 3, 1).
* Shift by the large eigenvalue and choose the sign so that one side has the single eigenvalue a < 0 of
  multiplicity three. The other side has eigenvalues b, c > 0 of total multiplicity four. So
  T(u,u) = a P + b Q + c R has rank seven on unit vectors.
* Rigidity. For w in ker T(u,u) let L y = 2 T(u,y) w. Then H(w) = L L^T - a |w|^2 T(u,u) is positive
  semidefinite, and its kernel is a graph over the image of P. A dimension count (9 - 4 > 4) shows that
  H(w) is zero on the image of P for every w.
* So F(w) = T (T - b |w|^2) (T - c |w|^2) satisfies a^2 (u.u)^4 F(w) = (w.w)^2 L^T F(u) L on ker T(u,u).
* Null cone. For a complex null vector w with T(w,w) of maximal rank the kernel has dimension at least
  nine, so it is not isotropic and contains u with u.u = 1. Then T(u,u) w = 0 and F(w) = 0. So |x|^4
  divides F, and P is quadratic in the unit vector.

The lemmas in the namespace Cas are adapted from the merged proof of
PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1.H2 by @lettucrisp.
-/
-- Credit: @bigdegenenergy, @lettucrisp

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1

/-- The pattern (7; 4, 3, 1). -/
def H1 : Prop :=
  ∀ (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ),
    ((∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧
        (E t u).trace = (m t : ℝ) ∧
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u) →
    4 ≤ σ.card → (∀ t ∈ σ, 1 ≤ m t) →
    (∃ α ∈ σ, m α = 7 ∧ (∃ t ∈ σ, m t = 4) ∧
      (∃ β ∈ σ, β < α ∧ 3 ≤ m β) ∧ ∃ γ ∈ σ, α < γ ∧ 3 ≤ m γ) →
    ∃ t ∈ σ, ∃ B : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ u : Fin 16 → ℝ,
      ∑ i, u i * u i = 1 → (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * B i l j k) = E t u

/-- Multiplicity seven, and every other multiplicity is at most three. -/
def H2 : Prop :=
  ∀ (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ),
    ((∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧
        (E t u).trace = (m t : ℝ) ∧
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u) →
    4 ≤ σ.card → (∀ t ∈ σ, 1 ≤ m t) →
    (∃ α ∈ σ, m α = 7 ∧ (∀ t ∈ σ, t ≠ α → m t ≤ 3) ∧
      (∃ β ∈ σ, β < α ∧ 3 ≤ m β) ∧ ∃ γ ∈ σ, α < γ ∧ 3 ≤ m γ) →
    ∃ t ∈ σ, ∃ B : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ u : Fin 16 → ℝ,
      ∑ i, u i * u i = 1 → (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * B i l j k) = E t u

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B
open Matrix Topology Filter

/-- Limits of values stay in the range of the limit matrix when the rank does not jump up. -/
lemma lim_range {n p : ℕ} (A : ℝ → Matrix (Fin n) (Fin p) ℝ) (y : ℝ → Fin n → ℝ)
    (hA : Continuous A) (hy : Continuous y)
    (hr : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (A t).rank ≤ (A 0).rank)
    (hx : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∃ x, (A t).mulVec x = y t) : ∃ x, (A 0).mulVec x = y 0 := by
  by_contra hno
  let b := Module.finBasisOfFinrankEq ℝ (LinearMap.range (A 0).mulVecLin) (rfl : _ = (A 0).rank)
  choose c hc using fun i => LinearMap.mem_range.1 (b i).2
  let f : ℝ → Fin ((A 0).rank + 1) → (Fin n → ℝ) :=
    fun t => Fin.cons (y t) (fun i => (A t).mulVec (c i))
  have hf : Continuous f := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [f] using hy
    · simpa [f] using hA.matrix_mulVec continuous_const
  have h0 : LinearIndependent ℝ (f 0) := by
    have hb : (fun i => (A 0).mulVec (c i)) = fun i => ((b i : _) : Fin n → ℝ) := by
      funext i
      exact hc i
    refine linearIndependent_finCons.2 ⟨?_, ?_⟩
    · rw [hb]
      exact b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
    · intro hm
      have : Submodule.span ℝ (Set.range fun i => (A 0).mulVec (c i)) ≤
          LinearMap.range (A 0).mulVecLin := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨c i, rfl⟩
      obtain ⟨x, hx⟩ := this hm
      exact hno ⟨x, hx⟩
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), LinearIndependent ℝ (f t) :=
    (hf.continuousAt.eventually (isOpen_setOfPred_linearIndependent.mem_nhds h0)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t, h1, h2, x, h3⟩ := (hev.and (hr.and hx)).exists
  have h4 : Submodule.span ℝ (Set.range (f t)) ≤ LinearMap.range (A t).mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨x, h3⟩
    · exact ⟨c i, rfl⟩
  have h5 := Submodule.finrank_mono h4
  rw [finrank_span_eq_card h1, Fintype.card_fin] at h5
  have : (A t).rank = Module.finrank ℝ (LinearMap.range (A t).mulVecLin) := rfl
  omega

/-- The rank is lower semicontinuous. -/
lemma rank_lower {n p : ℕ} (A : ℝ → Matrix (Fin n) (Fin p) ℝ) (hA : Continuous A) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (A 0).rank ≤ (A t).rank := by
  let b := Module.finBasisOfFinrankEq ℝ (LinearMap.range (A 0).mulVecLin) (rfl : _ = (A 0).rank)
  choose c hc using fun i => LinearMap.mem_range.1 (b i).2
  let f : ℝ → Fin (A 0).rank → (Fin n → ℝ) := fun t i => (A t).mulVec (c i)
  have hf : Continuous f := continuous_pi fun i => hA.matrix_mulVec continuous_const
  have h0 : LinearIndependent ℝ (f 0) := by
    have hb : f 0 = fun i => ((b i : _) : Fin n → ℝ) := by
      funext i
      exact hc i
    rw [hb]
    exact b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  filter_upwards [hf.continuousAt.eventually (isOpen_setOfPred_linearIndependent.mem_nhds h0)]
    with t h1
  have h4 : Submodule.span ℝ (Set.range (f t)) ≤ LinearMap.range (A t).mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨c i, rfl⟩
  have h5 := Submodule.finrank_mono h4
  have h1' : LinearIndependent ℝ (f t) := h1
  rw [finrank_span_eq_card h1', Fintype.card_fin] at h5
  exact h5

/-- For a symmetric matrix the range is orthogonal to the kernel. -/
lemma sym_dot {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A) (x y : Fin n → ℝ) :
    A.mulVec x ⬝ᵥ y = x ⬝ᵥ A.mulVec y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA]

section Pencil
variable {n p : ℕ} (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin p) (Fin p) ℝ)

lemma pencil_expand (hs : ∀ u v, T u v = T v u) (X Y : Fin n → ℝ) (t : ℝ) :
    T (X + t • Y) (X + t • Y) = T X X + (2 * t) • T X Y + (t * t) • T Y Y := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hs Y X]
  module

lemma pencil_cont (hs : ∀ u v, T u v = T v u) (X Y : Fin n → ℝ) :
    Continuous fun t : ℝ => T (X + t • Y) (X + t • Y) := by
  simp only [pencil_expand T hs]
  fun_prop

lemma line_ne {X Y : Fin n → ℝ} (hX : X ≠ 0) : ∀ᶠ t in 𝓝 (0 : ℝ), X + t • Y ≠ 0 := by
  have : Continuous fun t : ℝ => X + t • Y := by fun_prop
  exact this.continuousAt.eventually_ne (by simpa using hX)

/-- First order: the derivative maps the kernel to the range. -/
lemma first_order (hs : ∀ u v, T u v = T v u) (r : ℕ) (hr : ∀ u, u ≠ 0 → (T u u).rank = r)
    {X : Fin n → ℝ} (hX : X ≠ 0) {w : Fin p → ℝ} (hw : (T X X).mulVec w = 0) (Y : Fin n → ℝ) :
    ∃ x, (T X X).mulVec x = (T X Y).mulVec w := by
  obtain ⟨x, hx⟩ := lim_range (fun t => T (X + t • Y) (X + t • Y))
    (fun t => (2 : ℝ) • (T X Y).mulVec w + t • (T Y Y).mulVec w) (pencil_cont T hs X Y)
    (by fun_prop) (by
      filter_upwards [(line_ne (Y := Y) hX).filter_mono nhdsWithin_le_nhds] with t ht
      rw [hr _ ht, zero_smul, add_zero, hr _ hX]) (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht
      refine ⟨t⁻¹ • w, ?_⟩
      rw [pencil_expand T hs, add_mulVec, add_mulVec, mulVec_smul, hw, smul_mulVec, smul_mulVec,
        mulVec_smul, mulVec_smul, smul_zero, zero_add, smul_smul, smul_smul]
      congr 2 <;> field_simp)
  refine ⟨(1 / 2 : ℝ) • x, ?_⟩
  simp only [zero_smul, add_zero] at hx
  rw [mulVec_smul, hx, smul_smul]
  norm_num

/-- Second order: the Schur complement of a pencil of constant rank vanishes on the kernel. -/
lemma second_order (hs : ∀ u v, T u v = T v u) (r : ℕ) (hr : ∀ u, u ≠ 0 → (T u u).rank = r)
    {X : Fin n → ℝ} (hX : X ≠ 0) {w z : Fin p → ℝ} (hw : (T X X).mulVec w = 0) (Y : Fin n → ℝ)
    (hz : (T X X).mulVec z = (2 : ℝ) • (T X Y).mulVec w) :
    ∃ x, (T X X).mulVec x = (T Y Y).mulVec w - (2 : ℝ) • (T X Y).mulVec z := by
  obtain ⟨x, hx⟩ := lim_range (fun t => T (X + t • Y) (X + t • Y))
    (fun t => (T Y Y).mulVec w - (2 : ℝ) • (T X Y).mulVec z - t • (T Y Y).mulVec z)
    (pencil_cont T hs X Y)
    (by fun_prop) (by
      filter_upwards [(line_ne (Y := Y) hX).filter_mono nhdsWithin_le_nhds] with t ht
      rw [hr _ ht, zero_smul, add_zero, hr _ hX]) (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht
      refine ⟨(t⁻¹ * t⁻¹) • (w - t • z), ?_⟩
      rw [pencil_expand T hs, mulVec_smul, add_mulVec, add_mulVec]
      simp only [mulVec_sub, mulVec_smul, smul_mulVec, hw, hz]
      match_scalars <;> field_simp <;> ring)
  exact ⟨x, by simpa using hx⟩

/-- A positive semidefinite pencil of constant rank with large source has a constant kernel. -/
lemma const_kernel (hs : ∀ u v, T u v = T v u) (ht : ∀ u, (T u u).transpose = T u u)
    (r : ℕ) (hr : ∀ u, u ≠ 0 → (T u u).rank = r)
    (hpos : ∀ u w, 0 ≤ (T u u).mulVec w ⬝ᵥ w) (hn : (p - r + 1) * r < n)
    {X X' : Fin n → ℝ} (hX : X ≠ 0) (hX' : X' ≠ 0) {w : Fin p → ℝ}
    (hw : (T X' X').mulVec w = 0) : (T X X).mulVec w = 0 := by
  -- the zero set of the form at a kernel vector
  have key : ∀ {Z : Fin n → ℝ} (_ : Z ≠ 0) {v : Fin p → ℝ} (_ : (T Z Z).mulVec v = 0)
      (Y : Fin n → ℝ), (T Z Y).mulVec v = 0 → (T Y Y).mulVec v = 0 := by
    intro Z hZ v hv Y hY
    obtain ⟨x, hx⟩ := second_order T hs r hr hZ hv Y (z := 0) (by simp [hY])
    have h0 : (T Y Y).mulVec v ⬝ᵥ v = 0 := by
      have : (T Y Y).mulVec v = (T Z Z).mulVec x := by simp [hx]
      rw [this, sym_dot (ht Z), hv, dotProduct_zero]
    have hP : (T Y Y).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ht]
      · have := hpos Y x
        rw [dotProduct_comm] at this
        simpa using this
    exact (hP.dotProduct_mulVec_zero_iff v).1 (by
      rw [dotProduct_comm] at h0
      simpa using h0)
  have hker : ∀ Z, Z ≠ 0 → Module.finrank ℝ (LinearMap.ker (T Z Z).mulVecLin) = p - r := by
    intro Z hZ
    have h1 := LinearMap.finrank_range_add_finrank_ker (T Z Z).mulVecLin
    have h2 : Module.finrank ℝ (LinearMap.range (T Z Z).mulVecLin) = r := hr Z hZ
    rw [h2, Module.finrank_fin_fun] at h1
    omega
  let b := Module.finBasisOfFinrankEq ℝ (LinearMap.ker (T X X).mulVecLin) (hker X hX)
  have hb : ∀ i, (T X X).mulVec (b i : Fin p → ℝ) = 0 := fun i => LinearMap.mem_ker.1 (b i).2
  let g : ∀ (Z : Fin n → ℝ) (v : Fin p → ℝ), (Fin n → ℝ) →ₗ[ℝ] (Fin p → ℝ) := fun Z v =>
    { toFun := fun Y => (T Z Y).mulVec v
      map_add' := fun a c => by simp [add_mulVec]
      map_smul' := fun a c => by simp [smul_mulVec] }
  have hg : ∀ Z, Z ≠ 0 → ∀ v, (T Z Z).mulVec v = 0 → ∀ Y,
      g Z v Y ∈ LinearMap.range (T Z Z).mulVecLin := by
    intro Z hZ v hv Y
    obtain ⟨x, hx⟩ := first_order T hs r hr hZ hv Y
    exact ⟨x, hx⟩
  let G : (Fin n → ℝ) →ₗ[ℝ] (Fin (p - r) → LinearMap.range (T X X).mulVecLin) ×
      LinearMap.range (T X' X').mulVecLin :=
    (LinearMap.pi fun i => (g X (b i)).codRestrict _ (hg X hX _ (hb i))).prod
      ((g X' w).codRestrict _ (hg X' hX' _ hw))
  have hlt : Module.finrank ℝ ((Fin (p - r) → LinearMap.range (T X X).mulVecLin) ×
      LinearMap.range (T X' X').mulVecLin) < Module.finrank ℝ (Fin n → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_fin_fun]
    have h1 : Module.finrank ℝ (LinearMap.range (T X X).mulVecLin) = r := hr X hX
    have h2 : Module.finrank ℝ (LinearMap.range (T X' X').mulVecLin) = r := hr X' hX'
    simp only [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    nlinarith
  obtain ⟨Y, hY, hY0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := G) hlt)
  have hGY : G Y = 0 := hY
  have h1 : ∀ i, (T Y Y).mulVec (b i : Fin p → ℝ) = 0 := by
    intro i
    refine key hX (hb i) Y ?_
    have := congrFun (congrArg Prod.fst hGY) i
    exact congrArg Subtype.val this
  have h2 : (T Y Y).mulVec w = 0 := by
    refine key hX' hw Y ?_
    have := congrArg Prod.snd hGY
    exact congrArg Subtype.val this
  have hle : LinearMap.ker (T X X).mulVecLin ≤ LinearMap.ker (T Y Y).mulVecLin := by
    intro v hv
    have := b.sum_repr ⟨v, hv⟩
    have h3 : v = ∑ i, b.repr ⟨v, hv⟩ i • (b i : Fin p → ℝ) := by
      have h4 := congrArg Subtype.val this
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using h4.symm
    rw [LinearMap.mem_ker, h3]
    simp [mulVec_smul, h1, map_sum]
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by rw [hker X hX, hker Y hY0])
  have : w ∈ LinearMap.ker (T Y Y).mulVecLin := h2
  rw [← heq] at this
  exact this

end Pencil
end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B
open Matrix Topology Filter

/-- Rank-one deflation: subtracting a multiple of the projection on a unit eigenvector changes the
characteristic polynomial in a way that depends only on the polynomial and the eigenvalue. -/
lemma deflate_eval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (hw : ∑ i, w i * w i = 1)
    (μ c : ℝ) (hA : A.mulVec w = μ • w) (x : ℝ) (hx : x ≠ μ) :
    (A - c • Matrix.vecMulVec w w).charpoly.eval x * (x - μ) =
      A.charpoly.eval x * (x - μ + c) := by
  have hx' : x - μ ≠ 0 := sub_ne_zero.2 hx
  have hww : w ⬝ᵥ w = 1 := hw
  have key : Matrix.scalar (Fin n) x - (A - c • Matrix.vecMulVec w w) =
      (Matrix.scalar (Fin n) x - A) *
        (1 + Matrix.vecMulVec ((c / (x - μ)) • w) w) := by
    have h1 : (Matrix.scalar (Fin n) x - A) * Matrix.vecMulVec ((c / (x - μ)) • w) w =
        c • Matrix.vecMulVec w w := by
      rw [Matrix.mul_vecMulVec, Matrix.mulVec_smul, Matrix.sub_mulVec, hA]
      have : (Matrix.scalar (Fin n) x).mulVec w = x • w := by
        ext i
        simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
      rw [this, ← sub_smul, smul_smul, div_mul_cancel₀ _ hx', Matrix.smul_vecMulVec]
    rw [Matrix.mul_add, h1, Matrix.mul_one]
    abel
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly, key, Matrix.det_mul]
  have hd : (1 + Matrix.vecMulVec ((c / (x - μ)) • w) w).det = 1 + c / (x - μ) := by
    rw [Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow]
    rw [dotProduct_smul, hww]
    simp
  rw [hd]
  field_simp

/-- Two real polynomials that agree away from one point are equal. -/
lemma poly_eq_of_ne {p q : Polynomial ℝ} (μ : ℝ) (h : ∀ x, x ≠ μ → p.eval x = q.eval x) : p = q :=
  Polynomial.eq_of_infinite_eval_eq p q
    ((Set.finite_singleton μ).infinite_compl.mono fun x hx => h x hx)

/-- A matrix of full column rank is injective. -/
lemma inj_of_rank {n p : ℕ} {A : Matrix (Fin n) (Fin p) ℝ} (h : p ≤ A.rank) {v : Fin p → ℝ}
    (hv : A.mulVec v = 0) : v = 0 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h2 : Module.finrank ℝ (LinearMap.range A.mulVecLin) = A.rank := rfl
  rw [h2, Module.finrank_fin_fun] at h1
  have h3 : LinearMap.ker A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  have : v ∈ LinearMap.ker A.mulVecLin := hv
  rwa [h3, Submodule.mem_bot] at this

lemma left_inv {n p : ℕ} {A : Matrix (Fin n) (Fin p) ℝ} (h : ∀ v, A.mulVec v = 0 → v = 0) :
    ∃ E : Matrix (Fin p) (Fin n) ℝ, E * A = 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective A.mulVecLin
    (LinearMap.ker_eq_bot'.2 h)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have := congrArg LinearMap.toMatrix' hg
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] at this
  rw [← this]
  congr 1
  exact (LinearMap.toMatrix'_toLin' A).symm

lemma det_of_rank {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (h : p ≤ A.rank) : IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  exact hv (inj_of_rank h hv0)

lemma nullity_le {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (B : Matrix (Fin p) (Fin n) ℝ) :
    Module.finrank ℝ (LinearMap.ker (1 - B * A).mulVecLin) ≤
      Module.finrank ℝ (LinearMap.ker (1 - A * B).mulVecLin) := by
  have hm : ∀ v, v ∈ LinearMap.ker (1 - B * A).mulVecLin → v = B.mulVec (A.mulVec v) := by
    intro v hv
    have : (1 - B * A).mulVec v = 0 := hv
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_zero.1 this
  let f : LinearMap.ker (1 - B * A).mulVecLin →ₗ[ℝ] LinearMap.ker (1 - A * B).mulVecLin :=
    (A.mulVecLin.comp (Submodule.subtype _)).codRestrict _ (by
      intro v
      have h := hm v.1 v.2
      show (1 - A * B).mulVec (A.mulVec v.1) = 0
      rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, ← h, sub_self])
  refine LinearMap.finrank_le_finrank_of_injective (f := f) ?_
  intro v w hvw
  have h : A.mulVec v.1 = A.mulVec w.1 := congrArg Subtype.val hvw
  apply Subtype.ext
  rw [hm v.1 v.2, hm w.1 w.2, h]

lemma rank_swap {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (B : Matrix (Fin p) (Fin n) ℝ) :
    (1 - B * A).rank + n = (1 - A * B).rank + p := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (1 - B * A).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker (1 - A * B).mulVecLin
  have h3 : Module.finrank ℝ (LinearMap.range (1 - B * A).mulVecLin) = (1 - B * A).rank := rfl
  have h4 : Module.finrank ℝ (LinearMap.range (1 - A * B).mulVecLin) = (1 - A * B).rank := rfl
  rw [h3, Module.finrank_fin_fun] at h1
  rw [h4, Module.finrank_fin_fun] at h2
  have := nullity_le A B
  have := nullity_le B A
  omega

lemma herm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.transpose = A) : A.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, h]

lemma rank_smul' {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) {c : ℝ} (hc : c ≠ 0) :
    (c • A).rank = A.rank := by
  have h1 : ∀ (B : Matrix (Fin n) (Fin p) ℝ) (d : ℝ), (d • B).rank ≤ B.rank := by
    intro B d
    have : d • B = (d • (1 : Matrix (Fin n) (Fin n) ℝ)) * B := by simp
    rw [this]
    exact Matrix.rank_mul_le_right _ _
  refine le_antisymm (h1 _ _) ?_
  have := h1 (c • A) c⁻¹
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

/-- Symmetric matrices with the same characteristic polynomial have eigenspaces of equal size. -/
lemma rank_shift {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A)
    (hB : B.transpose = B) (h : A.charpoly = B.charpoly) (c : ℝ) :
    (1 - c • A).rank = (1 - c • B).rank := by
  by_cases hc : c = 0
  · simp [hc]
  have e : ∀ C : Matrix (Fin n) (Fin n) ℝ, (1 - c • C).rank = (C - c⁻¹ • 1).rank := by
    intro C
    have : 1 - c • C = (-c) • (C - c⁻¹ • 1) := by
      rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hc]
      module
    rw [this, rank_smul' _ (neg_ne_zero.2 hc)]
  rw [e, e]
  have s : ∀ C : Matrix (Fin n) (Fin n) ℝ, C.transpose = C →
      (C - c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
    intro C hC
    apply herm
    rw [transpose_sub, transpose_smul, transpose_one, hC]
  have hp : (A - c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).charpoly =
      (B - c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).charpoly := by
    have k : ∀ (C : Matrix (Fin n) (Fin n) ℝ) (x : ℝ),
        (C - c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).charpoly.eval x =
          C.charpoly.eval (x + c⁻¹) := by
      intro C x
      rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
      congr 1
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.scalar_apply]
        ring
      · simp [Matrix.scalar_apply, hij]
    exact Polynomial.funext fun x => by rw [k, k, h]
  rw [(s A hA).rank_eq_card_non_zero_eigs, (s B hB).rank_eq_card_non_zero_eigs]
  simp only [((s A hA).eigenvalues_eq_eigenvalues_iff (s B hB)).2 hp]

/-- Orthonormal eigenvectors of a symmetric matrix. -/
lemma spec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A) :
    ∃ (x : Fin n → Fin n → ℝ) (e : Fin n → ℝ),
      (∀ i j, x i ⬝ᵥ x j = if i = j then 1 else 0) ∧ (∀ i, A.mulVec (x i) = e i • x i) ∧
      (∀ v : Fin n → ℝ, v = ∑ i, (x i ⬝ᵥ v) • x i) ∧
      A.rank = Fintype.card {i // e i ≠ 0} := by
  have h := herm hA
  refine ⟨fun i => (h.eigenvectorBasis i).ofLp, h.eigenvalues, ?_, ?_, ?_,
    h.rank_eq_card_non_zero_eigs⟩
  · intro i j
    have := orthonormal_iff_ite.1 h.eigenvectorBasis.orthonormal i j
    rw [← this, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp
  · intro i
    exact h.mulVec_eigenvectorBasis i
  · intro v
    have := h.eigenvectorBasis.sum_repr (WithLp.toLp 2 v)
    have h2 := congrArg (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) this
    rw [map_sum] at h2
    simp only [map_smul] at h2
    refine Eq.trans h2.symm ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [h.eigenvectorBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
    simp

lemma eig_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    A.charpoly.eval c = 0 ↔ ∃ x, x ≠ 0 ∧ A.mulVec x = c • x := by
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  have : ∀ v, (Matrix.scalar (Fin n) c).mulVec v = c • v := by
    intro v
    ext i
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [sub_mulVec, this, sub_eq_zero, eq_comm]

/-- The form of a symmetric matrix dominates a multiple of the form of its square. -/
lemma dom {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A) (m : ℝ)
    (h : ∀ e, e ≠ 0 → (∃ x, x ≠ 0 ∧ A.mulVec x = e • x) → m ≤ e⁻¹) (y : Fin n → ℝ) :
    m * (A.mulVec y ⬝ᵥ A.mulVec y) ≤ A.mulVec y ⬝ᵥ y := by
  obtain ⟨x, e, h1, h2, h3, -⟩ := spec hA
  have hx : ∀ i, x i ≠ 0 := by
    intro i h0
    have := h1 i i
    simp [h0] at this
  have par : ∀ a b : Fin n → ℝ, a ⬝ᵥ b = ∑ i, (x i ⬝ᵥ a) * (x i ⬝ᵥ b) := by
    intro a b
    conv_lhs => rw [h3 a]
    rw [sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
  have hc : ∀ i, x i ⬝ᵥ A.mulVec y = e i * (x i ⬝ᵥ y) := by
    intro i
    rw [← sym_dot hA, h2, smul_dotProduct, smul_eq_mul]
  rw [par (A.mulVec y) (A.mulVec y), par (A.mulVec y) y, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hc]
  by_cases h0 : e i = 0
  · simp [h0]
  · have h4 := h (e i) h0 ⟨x i, hx i, h2 i⟩
    have h5 : 0 ≤ (e i * (x i ⬝ᵥ y)) ^ 2 := sq_nonneg _
    have h6 := mul_le_mul_of_nonneg_right h4 h5
    have h7 : (e i)⁻¹ * (e i * (x i ⬝ᵥ y)) ^ 2 = e i * (x i ⬝ᵥ y) * (x i ⬝ᵥ y) := by
      field_simp
    nlinarith

lemma skew_of {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ} (h : ∀ u, J.mulVec u ⬝ᵥ u = 0) :
    J.transpose = -J := by
  have hq : ∀ u v, J.mulVec u ⬝ᵥ v + J.mulVec v ⬝ᵥ u = 0 := by
    intro u v
    have := h (u + v)
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h u, h v] at this
    linarith
  ext i j
  have := hq (Pi.single i 1) (Pi.single j 1)
  simp at this
  simp only [transpose_apply, Matrix.neg_apply]
  linarith

lemma normalize {n : ℕ} {u : Fin n → ℝ} (hu : u ≠ 0) :
    ∃ (r : ℝ) (v : Fin n → ℝ), r ≠ 0 ∧ v ⬝ᵥ v = 1 ∧ u = r • v := by
  have hp : 0 < u ⬝ᵥ u := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))
    fun h => hu (dotProduct_self_eq_zero.1 h.symm)
  have hs : Real.sqrt (u ⬝ᵥ u) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  refine ⟨Real.sqrt (u ⬝ᵥ u), (Real.sqrt (u ⬝ᵥ u))⁻¹ • u, hs, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  · rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

/-- The matrix with columns M_s u. -/
private def mm {n p : ℕ} (M : Fin p → Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    Matrix (Fin n) (Fin p) ℝ := Matrix.of fun i s => (M s).mulVec u i

lemma mm_eq {n p : ℕ} (M : Fin p → Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin p) (Fin p) ℝ)
    (u : Fin n → ℝ) : (∑ s, ∑ t, L s t • vecMulVec ((M s).mulVec u) ((M t).mulVec u)) =
      mm M u * L * (mm M u).transpose := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, mul_apply, mm, of_apply,
    transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  ring

lemma mm_smul {n p : ℕ} (M : Fin p → Matrix (Fin n) (Fin n) ℝ) (r : ℝ) (u : Fin n → ℝ) :
    mm M (r • u) = r • mm M u := by
  ext i s
  simp [mm, mulVec_smul]

lemma mm_add {n p : ℕ} (M : Fin p → Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    mm M (u + v) = mm M u + mm M v := by
  ext i s
  simp [mm, mulVec_add]

lemma mm_mulVec {n p : ℕ} (M : Fin p → Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ)
    (w : Fin p → ℝ) : (mm M u).mulVec w = (∑ s, w s • M s).mulVec u := by
  ext i
  rw [sum_mulVec]
  simp only [Finset.sum_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, mm,
    of_apply]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B
open Matrix Topology Filter

/-- Two symmetric matrices with the same quadratic form are equal. -/
lemma eq_of_quad {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A)
    (hB : B.transpose = B) (h : ∀ y, A.mulVec y ⬝ᵥ y = B.mulVec y ⬝ᵥ y) : A = B := by
  have h1 : (A - B).transpose = -(A - B) := skew_of fun y => by
    rw [sub_mulVec, sub_dotProduct, h, sub_self]
  rw [transpose_sub, hA, hB] at h1
  have h2 : (2 : ℝ) • (A - B) = 0 := by
    rw [two_smul]
    nth_rw 1 [h1]
    simp
  exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- Three matrices of small rank have a common kernel vector. -/
lemma common {n ν : ℕ} (hn : 3 * ν < n) {A B C : Matrix (Fin n) (Fin n) ℝ} (hA : A.rank = ν)
    (hB : B.rank = ν) (hC : C.rank = ν) :
    ∃ w, w ≠ 0 ∧ A.mulVec w = 0 ∧ B.mulVec w = 0 ∧ C.mulVec w = 0 := by
  let G := (A.mulVecLin.rangeRestrict).prod
    ((B.mulVecLin.rangeRestrict).prod C.mulVecLin.rangeRestrict)
  have hlt : Module.finrank ℝ (LinearMap.range A.mulVecLin × LinearMap.range B.mulVecLin ×
      LinearMap.range C.mulVecLin) < Module.finrank ℝ (Fin n → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun]
    have h1 : Module.finrank ℝ (LinearMap.range A.mulVecLin) = ν := hA
    have h2 : Module.finrank ℝ (LinearMap.range B.mulVecLin) = ν := hB
    have h3 : Module.finrank ℝ (LinearMap.range C.mulVecLin) = ν := hC
    omega
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := G) hlt)
  have h : G w = 0 := hw
  exact ⟨w, hw0, congrArg Subtype.val (congrArg Prod.fst h),
    congrArg Subtype.val (congrArg (fun z => z.2.1) h),
    congrArg Subtype.val (congrArg (fun z => z.2.2) h)⟩

section Curv
variable {n ν : ℕ} (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
  (hs : ∀ u v, T u v = T v u) (ht : ∀ u v, (T u v).transpose = T u v)
  (hp : ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v)
  (hr : ∀ u, u ≠ 0 → (T u u).rank = ν)
include hs ht hp hr

/-- Duality for the kernel. -/
lemma dual {X v : Fin n → ℝ} (hX : X ≠ 0) (hv : (T X X).mulVec v = 0) :
    (T v v).mulVec X = 0 := by
  obtain ⟨x, hx⟩ := first_order T hs ν hr hX hv ((T v v).mulVec X)
  refine dotProduct_self_eq_zero.1 ?_
  rw [← hp X ((T v v).mulVec X) v v, ← hx, sym_dot (ht X X), hv, dotProduct_zero]

/-- On the kernel of the Jacobi operator at w there is a linear factorization. -/
lemma local_factor {w : Fin n → ℝ} (hw : w ≠ 0) :
    ∃ (D : Matrix (Fin ν) (Fin ν) ℝ) (m : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin ν) ℝ)
      (x : Fin ν → Fin n → ℝ), D.transpose = D ∧ IsUnit D.det ∧
      (∀ u i s, m u i s = (T u (x s)).mulVec w i) ∧
      ∀ u u', (T w w).mulVec u = 0 → (T w w).mulVec u' = 0 →
        (2 : ℝ) • T u u' = m u * D * (m u').transpose + m u' * D * (m u).transpose := by
  obtain ⟨x, e, h1, h2, h3, h4⟩ := spec (ht w w)
  rw [hr w hw] at h4
  let σ : Fin ν ≃ {i // e i ≠ 0} := Fintype.equivOfCardEq (by rw [Fintype.card_fin, h4])
  let m : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin ν) ℝ :=
    { toFun := fun u => Matrix.of fun i s => (T u (x (σ s))).mulVec w i
      map_add' := fun a b => by
        ext i s
        simp [add_mulVec]
      map_smul' := fun r a => by
        ext i s
        simp [smul_mulVec] }
  have hD : ∀ s, 4 / e (σ s) ≠ 0 := fun s => div_ne_zero (by norm_num) (σ s).2
  refine ⟨diagonal fun s => 4 / e (σ s), m, fun s => x (σ s), diagonal_transpose _, ?_,
    fun u i s => rfl, ?_⟩
  · rw [det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun s _ => hD s
  intro u u' hu hu'
  have hcol : ∀ v y s, (m v).transpose.mulVec y s = x (σ s) ⬝ᵥ (T w y).mulVec v := by
    intro v y s
    rw [dotProduct_comm, hp w y v (x (σ s))]
    simp only [mulVec, dotProduct, transpose_apply]
    rfl
  have par : ∀ a b : Fin n → ℝ, a ⬝ᵥ b = ∑ i, (x i ⬝ᵥ a) * (x i ⬝ᵥ b) := by
    intro a b
    conv_lhs => rw [h3 a]
    rw [sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
  have key : ∀ y, (T u u').mulVec y ⬝ᵥ y =
      ∑ s, 4 / e (σ s) * ((m u).transpose.mulVec y s * (m u').transpose.mulVec y s) := by
    intro y
    obtain ⟨z, hz⟩ := first_order T hs ν hr hw hu y
    obtain ⟨z', hz'⟩ := first_order T hs ν hr hw hu' y
    obtain ⟨q, hq⟩ := second_order T hs ν hr hw hu y (z := (2 : ℝ) • z) (by rw [mulVec_smul, hz])
    have h5 : (T w w).mulVec q ⬝ᵥ u' = 0 := by rw [sym_dot (ht w w), hu', dotProduct_zero]
    rw [hq, sub_dotProduct, mulVec_smul, smul_smul, smul_dotProduct, sym_dot (ht w y), smul_eq_mul,
      hp y y u u', par z] at h5
    have h6 : ∀ v z, (T w w).mulVec z = (T w y).mulVec v → ∀ i,
        x i ⬝ᵥ (T w y).mulVec v = e i * (x i ⬝ᵥ z) := by
      intro v z hz i
      rw [← hz, ← sym_dot (ht w w), h2, smul_dotProduct, smul_eq_mul]
    have h7 : ∑ i, (x i ⬝ᵥ z) * (x i ⬝ᵥ (T w y).mulVec u') =
        ∑ s, (x (σ s) ⬝ᵥ z) * (x (σ s) ⬝ᵥ (T w y).mulVec u') := by
      rw [Equiv.sum_comp σ (fun i : {i // e i ≠ 0} => (x i ⬝ᵥ z) * (x i ⬝ᵥ (T w y).mulVec u'))]
      rw [← Finset.sum_subtype (Finset.univ.filter fun i => e i ≠ 0) (by simp)
        (fun i => (x i ⬝ᵥ z) * (x i ⬝ᵥ (T w y).mulVec u')), Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h0 : e i = 0
      · rw [h6 u' z' hz' i, h0]
        simp
      · simp [h0]
    rw [h7] at h5
    have h8 : ∀ s, 4 / e (σ s) * ((m u).transpose.mulVec y s * (m u').transpose.mulVec y s) =
        2 * 2 * ((x (σ s) ⬝ᵥ z) * (x (σ s) ⬝ᵥ (T w y).mulVec u')) := by
      intro s
      have h0 : e (σ s) ≠ 0 := (σ s).2
      rw [hcol, hcol, h6 u z hz (σ s)]
      field_simp
      ring
    simp only [h8, ← Finset.mul_sum]
    linarith
  have hform : ∀ a b y, (m a * (diagonal fun s => 4 / e (σ s)) * (m b).transpose).mulVec y ⬝ᵥ y =
      ∑ s, 4 / e (σ s) * ((m a).transpose.mulVec y s * (m b).transpose.mulVec y s) := by
    intro a b y
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
      dotProduct]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mulVec_diagonal]
    ring
  refine eq_of_quad ?_ ?_ fun y => ?_
  · rw [transpose_smul, ht]
  · simp only [transpose_add, transpose_mul, transpose_transpose, diagonal_transpose,
      Matrix.mul_assoc]
    rw [add_comm]
  · rw [smul_mulVec, smul_dotProduct, key, add_mulVec, add_dotProduct, hform, hform, smul_eq_mul,
      two_mul]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring

end Curv
end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B
open Matrix Topology Filter

section Glue
variable {n ν : ℕ} (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
  (hs : ∀ u v, T u v = T v u) (ht : ∀ u v, (T u v).transpose = T u v)
  (hp : ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v)
  (hr : ∀ u, u ≠ 0 → (T u u).rank = ν)

/-- A symmetric factorization of full rank: both factors are injective. -/
lemma fac_inj {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.rank = ν) {m : Matrix (Fin n) (Fin ν) ℝ}
    {D : Matrix (Fin ν) (Fin ν) ℝ} (h : A = m * D * m.transpose) :
    ∃ E : Matrix (Fin ν) (Fin n) ℝ, E * m = 1 := by
  refine left_inv fun v hv => inj_of_rank ?_ hv
  refine hA.symm.le.trans ?_
  rw [h, Matrix.mul_assoc]
  exact Matrix.rank_mul_le_left _ _

lemma fac_ker {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.rank = ν) {m : Matrix (Fin n) (Fin ν) ℝ}
    {D : Matrix (Fin ν) (Fin ν) ℝ} (hD : IsUnit D.det) (h : A = m * D * m.transpose)
    {b : Fin n → ℝ} (hb : A.mulVec b = 0) : m.transpose.mulVec b = 0 := by
  obtain ⟨E, hE⟩ := fac_inj hA h
  have h1 : (D⁻¹ * (E * A)).mulVec b = 0 := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hb, mulVec_zero, mulVec_zero]
  rwa [h, Matrix.mul_assoc m, ← Matrix.mul_assoc E, hE, Matrix.one_mul,
    Matrix.nonsing_inv_mul_cancel_left _ _ hD] at h1

/-- The second factor is unique once the first one is fixed. -/
lemma uniq {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.rank = ν) (hB : B.rank = ν)
    (hAB : ∀ v : Fin n → ℝ, ∃ a b, v = a + b ∧ A.mulVec a = 0 ∧ B.mulVec b = 0)
    {C m1 m2 : Matrix (Fin n) (Fin ν) ℝ} {D : Matrix (Fin ν) (Fin ν) ℝ} (hD : IsUnit D.det)
    (h0 : A = C * D * C.transpose) (h1 : B = m1 * D * m1.transpose)
    (h2 : B = m2 * D * m2.transpose)
    (h : C * D * m1.transpose + m1 * D * C.transpose =
      C * D * m2.transpose + m2 * D * C.transpose) : m1 = m2 := by
  have h3 : (m1 - m2) * D * C.transpose = 0 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    obtain ⟨a, b, rfl, ha, hb⟩ := hAB v
    have e1 := fac_ker hA hD h0 ha
    have e2 := fac_ker hB hD h1 hb
    have e3 := fac_ker hB hD h2 hb
    have e4 := congrArg (fun K => K.mulVec b) h
    simp only [add_mulVec, ← mulVec_mulVec, e2, e3, mulVec_zero, zero_add] at e4
    simp only [toLin'_apply, map_zero, LinearMap.zero_apply, mulVec_add, ← mulVec_mulVec, e1,
      mulVec_zero, zero_add, sub_mulVec, e4, sub_self]
  obtain ⟨E, hE⟩ := fac_inj hA h0
  have hE' : C.transpose * E.transpose = 1 := by rw [← transpose_mul, hE, transpose_one]
  have h4 : (m1 - m2) * D * C.transpose * E.transpose * D⁻¹ = 0 := by
    rw [h3, Matrix.zero_mul, Matrix.zero_mul]
  rw [Matrix.mul_assoc _ C.transpose, hE', Matrix.mul_one,
    Matrix.mul_nonsing_inv_cancel_right _ _ hD] at h4
  exact sub_eq_zero.1 h4

include hs ht hp hr

/-- The local factorization with a prescribed value at X. -/
lemma local_norm {X : Fin n → ℝ} (hX : X ≠ 0) {C : Matrix (Fin n) (Fin ν) ℝ}
    {D : Matrix (Fin ν) (Fin ν) ℝ} (hD : IsUnit D.det)
    (h0 : T X X = C * D * C.transpose) {w : Fin n → ℝ} (hw : w ≠ 0)
    (hwX : (T w w).mulVec X = 0) :
    ∃ m : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin ν) ℝ, m X = C ∧
      ∀ u u', (T w w).mulVec u = 0 → (T w w).mulVec u' = 0 →
        (2 : ℝ) • T u u' = m u * D * (m u').transpose + m u' * D * (m u).transpose := by
  obtain ⟨D1, m, x, hD1, hD1', -, hm⟩ := local_factor T hs ht hp hr hw
  have h1 : T X X = m X * D1 * (m X).transpose := by
    have := hm X X hwX hwX
    rw [← two_smul ℝ] at this
    exact smul_right_injective _ (two_ne_zero (α := ℝ)) this
  obtain ⟨E, hE⟩ := fac_inj (hr X hX) h0
  obtain ⟨E1, hE1⟩ := fac_inj (hr X hX) h1
  have hE' : C.transpose * E.transpose = 1 := by rw [← transpose_mul, hE, transpose_one]
  have hE1' : (m X).transpose * E1.transpose = 1 := by rw [← transpose_mul, hE1, transpose_one]
  obtain ⟨G, hG⟩ : ∃ G, G = D1 * (m X).transpose * E.transpose * D⁻¹ := ⟨_, rfl⟩
  have hC : m X * G = C := by
    have : m X * G = (m X * D1 * (m X).transpose) * E.transpose * D⁻¹ := by
      rw [hG]
      simp only [Matrix.mul_assoc]
    rw [this, ← h1, h0, Matrix.mul_assoc _ C.transpose, hE', Matrix.mul_one,
      Matrix.mul_nonsing_inv_cancel_right _ _ hD]
  have hGD : G * D * G.transpose = D1 := by
    have h2 : m X * (G * D * G.transpose) * (m X).transpose = m X * D1 * (m X).transpose := by
      rw [← h1, h0, ← hC, transpose_mul]
      simp only [Matrix.mul_assoc]
    have h3 : ∀ K : Matrix (Fin ν) (Fin ν) ℝ,
        E1 * (m X * K * (m X).transpose) * E1.transpose = K := by
      intro K
      rw [Matrix.mul_assoc (m X), ← Matrix.mul_assoc E1, hE1, Matrix.one_mul, Matrix.mul_assoc K,
        hE1', Matrix.mul_one]
    rw [← h3 (G * D * G.transpose), h2, h3]
  refine ⟨{ toFun := fun u => m u * G
            map_add' := fun a b => by rw [map_add, Matrix.add_mul]
            map_smul' := fun r a => by rw [map_smul, Matrix.smul_mul, RingHom.id_apply] }, hC, ?_⟩
  intro u u' hu hu'
  have e : ∀ a b, m a * G * D * (m b * G).transpose = m a * D1 * (m b).transpose := by
    intro a b
    rw [← hGD, transpose_mul]
    simp only [Matrix.mul_assoc]
  show _ = m u * G * D * (m u' * G).transpose + m u' * G * D * (m u * G).transpose
  rw [e, e, hm u u' hu hu']

end Glue
end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K

lemma rank_proj {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (h1 : W.transpose = W) (h2 : W * W = W) :
    (W.rank : ℝ) = W.trace := by
  have h : W.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, h1]
  have he : ∀ i, h.eigenvalues i = 0 ∨ h.eigenvalues i = 1 := by
    intro i
    have a1 := h.mulVec_eigenvectorBasis i
    have a2 : W.mulVec (W.mulVec (h.eigenvectorBasis i).ofLp) =
        W.mulVec (h.eigenvectorBasis i).ofLp := by rw [Matrix.mulVec_mulVec, h2]
    rw [a1, Matrix.mulVec_smul, a1, smul_smul] at a2
    have a3 : (h.eigenvectorBasis i).ofLp ≠ 0 := by
      intro h0
      have := h.eigenvectorBasis.orthonormal.ne_zero i
      exact this (by ext j; exact congrFun h0 j)
    have a4 := smul_left_injective ℝ a3 a2
    have a5 : h.eigenvalues i * (h.eigenvalues i - 1) = 0 := by linear_combination a4
    rcases mul_eq_zero.1 a5 with h5 | h5
    · exact Or.inl h5
    · exact Or.inr (sub_eq_zero.1 h5)
  rw [h.rank_eq_card_non_zero_eigs, h.trace_eq_sum_eigenvalues, Fintype.card_subtype,
    Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases he i with h5 | h5 <;> simp [h5]

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.Alg
open Matrix

lemma adj {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) (x : Fin p → ℝ) (y : Fin n → ℝ) :
    M.mulVec x ⬝ᵥ y = x ⬝ᵥ M.transpose.mulVec y := by
  rw [dotProduct_mulVec, vecMul_transpose]

lemma skd {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.transpose = -S) (u z : Fin p → ℝ) :
    u ⬝ᵥ S.mulVec z = -(z ⬝ᵥ S.mulVec u) := by
  rw [dotProduct_comm, adj, hS, neg_mulVec, dotProduct_neg]

lemma skd0 {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.transpose = -S) (u : Fin p → ℝ) :
    u ⬝ᵥ S.mulVec u = 0 := by
  have := skd hS u u
  linarith

/-- Two skew matrices that vanish on a common subspace of codimension two are proportional. -/
lemma prop_of_codim_two {p : ℕ} {S ω : Matrix (Fin p) (Fin p) ℝ} (hS : S.transpose = -S)
    (hω : ω.transpose = -ω) (W : Submodule ℝ (Fin p → ℝ)) (hW : p ≤ Module.finrank ℝ W + 2)
    (h1 : ∀ w ∈ W, S.mulVec w = 0) (h2 : ∀ w ∈ W, ω.mulVec w = 0) (h0 : ω ≠ 0) :
    ∃ s : ℝ, S = s • ω := by
  obtain ⟨x, y, hxy⟩ : ∃ x y : Fin p → ℝ, x ⬝ᵥ ω.mulVec y ≠ 0 := by
    by_contra h
    push Not at h
    refine h0 (Matrix.ext fun i j => ?_)
    have := h (Pi.single i 1) (Pi.single j 1)
    simpa using this
  have hyx : y ⬝ᵥ ω.mulVec x = -(x ⬝ᵥ ω.mulVec y) := skd hω y x
  let φ : (Fin p → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    LinearMap.pi ![(dotProductBilin ℝ ℝ x).comp ω.mulVecLin, (dotProductBilin ℝ ℝ y).comp ω.mulVecLin]
  have p0 : ∀ z, φ z 0 = x ⬝ᵥ ω.mulVec z := fun z => rfl
  have p1 : ∀ z, φ z 1 = y ⬝ᵥ ω.mulVec z := fun z => rfl
  have hφ : LinearMap.range φ = ⊤ := by
    refine LinearMap.range_eq_top.2 fun r => ⟨(r 1 / (y ⬝ᵥ ω.mulVec x)) • x +
      (r 0 / (x ⬝ᵥ ω.mulVec y)) • y, ?_⟩
    have hyx' : y ⬝ᵥ ω.mulVec x ≠ 0 := by rw [hyx]; exact neg_ne_zero.2 hxy
    ext i
    fin_cases i
    · show φ _ 0 = r 0
      rw [p0, mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul,
        dotProduct_smul, skd0 hω, smul_eq_mul, smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hxy]
    · show φ _ 1 = r 1
      rw [p1, mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul,
        dotProduct_smul, skd0 hω, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ _ hyx']
  have hker : W = LinearMap.ker φ := by
    refine Submodule.eq_of_le_of_finrank_le (fun w hw => ?_) ?_
    · rw [LinearMap.mem_ker]
      ext i
      fin_cases i
      · show φ w 0 = 0
        rw [p0, h2 w hw, dotProduct_zero]
      · show φ w 1 = 0
        rw [p1, h2 w hw, dotProduct_zero]
    · have h := LinearMap.finrank_range_add_finrank_ker φ
      rw [hφ, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
      omega
  have dec : ∀ z, ∃ w ∈ W, ∃ a b : ℝ, z = w + (a • x + b • y) := by
    intro z
    obtain ⟨d, hd⟩ : ∃ d, d = x ⬝ᵥ ω.mulVec y := ⟨_, rfl⟩
    have hd0 : d ≠ 0 := hd ▸ hxy
    refine ⟨z - ((-(y ⬝ᵥ ω.mulVec z) / d) • x + ((x ⬝ᵥ ω.mulVec z) / d) • y), ?_, _, _,
      (sub_add_cancel _ _).symm⟩
    rw [hker, LinearMap.mem_ker]
    ext i
    fin_cases i
    · show φ _ 0 = 0
      rw [p0, mulVec_sub, mulVec_add, mulVec_smul, mulVec_smul, dotProduct_sub, dotProduct_add,
        dotProduct_smul, dotProduct_smul, skd0 hω, ← hd]
      simp only [smul_eq_mul]
      field_simp
      ring
    · show φ _ 1 = 0
      rw [p1, mulVec_sub, mulVec_add, mulVec_smul, mulVec_smul, dotProduct_sub, dotProduct_add,
        dotProduct_smul, dotProduct_smul, skd0 hω, hyx, ← hd]
      simp only [smul_eq_mul]
      field_simp
      ring
  have form : ∀ {R : Matrix (Fin p) (Fin p) ℝ}, R.transpose = -R → (∀ w ∈ W, R.mulVec w = 0) →
      ∀ w ∈ W, ∀ w' ∈ W, ∀ a b a' b' : ℝ, (w + (a • x + b • y)) ⬝ᵥ
        R.mulVec (w' + (a' • x + b' • y)) = (a * b' - b * a') * (x ⬝ᵥ R.mulVec y) := by
    intro R hR hRW w hw w' hw' a b a' b'
    have e1 : ∀ z, w ⬝ᵥ R.mulVec z = 0 := fun z => by
      rw [skd hR, hRW w hw, dotProduct_zero, neg_zero]
    simp only [mulVec_add, mulVec_smul, hRW w' hw', zero_add, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, e1, skd0 hR, skd hR y x, smul_eq_mul]
    ring
  refine ⟨(x ⬝ᵥ S.mulVec y) / (x ⬝ᵥ ω.mulVec y), Matrix.ext fun i j => ?_⟩
  obtain ⟨w, hw, a, b, h3⟩ := dec (Pi.single i 1)
  obtain ⟨w', hw', a', b', h4⟩ := dec (Pi.single j 1)
  have e1 := form hS h1 w hw w' hw' a b a' b'
  have e2 := form hω h2 w hw w' hw' a b a' b'
  rw [← h3, ← h4] at e1 e2
  have e3 : ∀ R : Matrix (Fin p) (Fin p) ℝ,
      (Pi.single i 1 : Fin p → ℝ) ⬝ᵥ R.mulVec (Pi.single j 1) = R i j := by
    intro R
    simp
  rw [e3] at e1 e2
  rw [Matrix.smul_apply, e1, e2, smul_eq_mul]
  field_simp

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.Alg

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B
open Matrix
/-- Two matrices of small rank have a common kernel vector. -/
lemma common2 {n ν : ℕ} (hn : 2 * ν < n) {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.rank = ν)
    (hB : B.rank = ν) : ∃ w, w ≠ 0 ∧ A.mulVec w = 0 ∧ B.mulVec w = 0 := by
  let G := (A.mulVecLin.rangeRestrict).prod B.mulVecLin.rangeRestrict
  have hlt : Module.finrank ℝ (LinearMap.range A.mulVecLin × LinearMap.range B.mulVecLin) <
      Module.finrank ℝ (Fin n → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun]
    have h1 : Module.finrank ℝ (LinearMap.range A.mulVecLin) = ν := hA
    have h2 : Module.finrank ℝ (LinearMap.range B.mulVecLin) = ν := hB
    omega
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := G) hlt)
  have h : G w = 0 := hw
  exact ⟨w, hw0, congrArg Subtype.val (congrArg Prod.fst h),
    congrArg Subtype.val (congrArg Prod.snd h)⟩

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B
open Matrix

/-- Pair symmetry. -/
lemma pair_symm' {α : Type} {R : α → α → α → α → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (i j k l : α) :
    R i j k l = R k l i j := by
  linarith [h3 i j k l, h3 j k l i, h3 k l i j, h3 l i j k, h1 i j k l, h1 j k i l, h1 k i j l,
    h1 j k l i, h1 k l j i, h1 l j k i, h1 k l i j, h1 l i k j, h1 i k l j, h1 l i j k,
    h1 i j l k, h1 j l i k, h2 i j k l, h2 j k i l, h2 k i j l, h2 j k l i, h2 k l j i,
    h2 l j k i, h2 k l i j, h2 l i k j, h2 i k l j, h2 l i j k, h2 i j l k, h2 j l i k,
    h2 k i l j, h2 l j i k, h2 i k j l, h2 j l k i, h2 k j i l, h2 l i j k]

lemma sum4 {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ l, ∑ i, ∑ j, ∑ k, f i j k l = ∑ k, ∑ j, ∑ i, ∑ l, f i j k l := by
  have h1 : ∀ l, ∑ i, ∑ j, ∑ k, f i j k l = ∑ k, ∑ j, ∑ i, f i j k l := by
    intro l
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := Finset.univ)
      (f := fun i k => f i _ k l)]
    rw [Finset.sum_comm]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

/-- The polarized Jacobi operator. -/
lemma polar {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∃ T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ, ∀ u v l i,
      T u v l i = ∑ j, ∑ k, (1 / 2 : ℝ) * (u j * v k + v j * u k) * R i j k l := by
  refine ⟨LinearMap.mk₂ ℝ (fun u v => Matrix.of fun l i =>
    ∑ j, ∑ k, (1 / 2 : ℝ) * (u j * v k + v j * u k) * R i j k l) ?_ ?_ ?_ ?_, fun _ _ _ _ => rfl⟩
  · intro a b c
    ext l i
    simp only [of_apply, Matrix.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  · intro r a c
    ext l i
    simp only [of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  · intro a b c
    ext l i
    simp only [of_apply, Matrix.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  · intro r a c
    ext l i
    simp only [of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B
open Matrix Topology Filter

/-- The symmetric bilinear pencil |u|^2 N - m M(u)^T M(u). -/
lemma pencil_exists {n p : ℕ} (M : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (N : Matrix (Fin p) (Fin p) ℝ) (m : ℝ) :
    ∃ T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin p) (Fin p) ℝ, ∀ u v,
      T u v = (u ⬝ᵥ v) • N -
        (m / 2) • ((mm M u).transpose * mm M v + (mm M v).transpose * mm M u) := by
  refine ⟨LinearMap.mk₂ ℝ (fun u v => (u ⬝ᵥ v) • N -
        (m / 2) • ((mm M u).transpose * mm M v + (mm M v).transpose * mm M u)) ?_ ?_ ?_ ?_,
      fun u v => rfl⟩
  · intro a b c
    simp only [mm_add, add_dotProduct, transpose_add, Matrix.add_mul, Matrix.mul_add]
    module
  · intro r a c
    simp only [mm_smul, smul_dotProduct, transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_eq_mul]
    module
  · intro a b c
    simp only [mm_add, dotProduct_add, transpose_add, Matrix.add_mul, Matrix.mul_add]
    module
  · intro r a c
    simp only [mm_smul, dotProduct_smul, transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_eq_mul]
    module

/-- One vector of the eigenspace of an extremal eigenvalue does not depend on the point. -/
lemma peel {n p : ℕ} (hp : 0 < p) (hn0 : 0 < n) (hn : (p + 1) ^ 2 < 4 * n)
    (L : Matrix (Fin p) (Fin p) ℝ) (M : Fin p → Matrix (Fin n) (Fin n) ℝ) (P : Polynomial ℝ)
    (hL : L.transpose = L)
    (hrk : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → (mm M u * L * (mm M u).transpose).rank = p)
    (hP : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → (mm M u * L * (mm M u).transpose).charpoly = P) :
    ∃ (l : ℝ) (w : Fin p → ℝ), l ≠ 0 ∧ l * (w ⬝ᵥ L⁻¹.mulVec w) = 1 ∧
      ∀ u : Fin n → ℝ, (mm M u).transpose.mulVec ((mm M u).mulVec w) =
        (l * (u ⬝ᵥ u)) • L⁻¹.mulVec w := by
  have ksym : ∀ u, (mm M u * L * (mm M u).transpose).transpose =
      mm M u * L * (mm M u).transpose := by
    intro u
    rw [transpose_mul, transpose_mul, transpose_transpose, hL, Matrix.mul_assoc]
  obtain ⟨e, he⟩ : ∃ e : Fin n → ℝ, e ⬝ᵥ e = 1 := ⟨Pi.single ⟨0, hn0⟩ 1, by simp⟩
  have hLd : IsUnit L.det := by
    refine det_of_rank ((hrk e he).symm.le.trans ?_)
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hNs : L⁻¹.transpose = L⁻¹ := by rw [transpose_nonsing_inv, hL]
  have hmr : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → p ≤ (mm M u).rank := by
    intro u hu
    refine (hrk u hu).symm.le.trans ?_
    rw [Matrix.mul_assoc]
    exact Matrix.rank_mul_le_left _ _
  -- the extremal eigenvalue
  obtain ⟨l, hl0, hlP, hlm⟩ : ∃ l : ℝ, l ≠ 0 ∧ P.eval l = 0 ∧
      ∀ e, e ≠ 0 → P.eval e = 0 → l⁻¹ ≤ e⁻¹ := by
    have hPm : P ≠ 0 := by
      rw [← hP e he]
      exact (Matrix.charpoly_monic _).ne_zero
    obtain ⟨x, ev, h1, h2, h3, h4⟩ := spec (ksym e)
    rw [hrk e he] at h4
    have : Nonempty {i // ev i ≠ 0} := Fintype.card_pos_iff.1 (h4 ▸ hp)
    obtain ⟨i, hi⟩ := this
    have hroot : P.eval (ev i) = 0 := by
      rw [← hP e he]
      refine (eig_iff _ _).2 ⟨x i, ?_, h2 i⟩
      intro h0
      have := h1 i i
      simp [h0] at this
    obtain ⟨l, hl, hmin⟩ := (P.roots.toFinset.filter (· ≠ 0)).exists_min_image (fun e => e⁻¹)
      ⟨ev i, by simp [hPm, hroot, hi]⟩
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hPm,
      Polynomial.IsRoot.def] at hl hmin
    exact ⟨l, hl.2, hl.1, fun e he he' => hmin e ⟨he', he⟩⟩
  obtain ⟨T, hT⟩ := pencil_exists M L⁻¹ l⁻¹
  have hTu : ∀ u, T u u = (u ⬝ᵥ u) • L⁻¹ - l⁻¹ • ((mm M u).transpose * mm M u) := by
    intro u
    rw [hT]
    module
  have hTsm : ∀ (r : ℝ) u, T (r • u) (r • u) = (r * r) • T u u := by
    intro r u
    simp only [map_smul, LinearMap.smul_apply, smul_smul]
  have hT1 : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → (T u u).rank = (T e e).rank := by
    have h5 : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → (T u u).rank + n =
        (1 - l⁻¹ • (mm M u * L * (mm M u).transpose)).rank + p := by
      intro u hu
      have h6 : T u u = L⁻¹ * (1 - (l⁻¹ • (L * (mm M u).transpose)) * mm M u) := by
        rw [hTu, hu, one_smul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.mul_assoc L, Matrix.nonsing_inv_mul_cancel_left _ _ hLd]
      rw [h6, Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_nonsing_inv_det _ hLd),
        rank_swap, Matrix.mul_smul, Matrix.mul_assoc]
    intro u hu
    have h7 := h5 u hu
    have h8 := h5 e he
    rw [rank_shift (ksym u) (ksym e) ((hP u hu).trans (hP e he).symm)] at h7
    omega
  have hTr : ∀ u : Fin n → ℝ, u ≠ 0 → (T u u).rank = (T e e).rank := by
    intro u hu
    obtain ⟨r, v, hr, hv, rfl⟩ := normalize hu
    rw [hTsm, rank_smul' _ (mul_ne_zero hr hr), hT1 v hv]
  have hrp : (T e e).rank ≤ p := by
    simpa using Matrix.rank_le_width (T e e)
  have hpos1 : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → ∀ w, 0 ≤ (T u u).mulVec w ⬝ᵥ w := by
    intro u hu w
    obtain ⟨E, hE⟩ := left_inv (fun v hv => inj_of_rank (hmr u hu) hv)
    have hE' : (mm M u).transpose * E.transpose = 1 := by
      rw [← transpose_mul, hE, transpose_one]
    obtain ⟨y, hy⟩ : ∃ y, (mm M u).transpose.mulVec y = L⁻¹.mulVec w :=
      ⟨E.transpose.mulVec (L⁻¹.mulVec w), by rw [mulVec_mulVec, hE', one_mulVec]⟩
    have hw : w = L.mulVec ((mm M u).transpose.mulVec y) := by
      rw [hy, mulVec_mulVec, Matrix.mul_nonsing_inv _ hLd, one_mulVec]
    have hK : (mm M u * L * (mm M u).transpose).mulVec y = (mm M u).mulVec w := by
      rw [hw, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    have hd := dom (ksym u) l⁻¹ (fun e he hx => hlm e he (by
      rw [← hP u hu]
      exact (eig_iff _ _).2 hx)) y
    rw [hK] at hd
    rw [hTu, hu, one_smul, sub_mulVec, smul_mulVec, sub_dotProduct, smul_dotProduct, ← mulVec_mulVec,
      smul_eq_mul]
    have a1 : (mm M u).transpose.mulVec ((mm M u).mulVec w) ⬝ᵥ w =
        (mm M u).mulVec w ⬝ᵥ (mm M u).mulVec w := by
      rw [mulVec_transpose, ← dotProduct_mulVec]
    have a2 : L⁻¹.mulVec w ⬝ᵥ w = (mm M u).mulVec w ⬝ᵥ y := by
      rw [← hy, mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm]
    rw [a1, a2]
    linarith
  have hpos : ∀ u w, 0 ≤ (T u u).mulVec w ⬝ᵥ w := by
    intro u w
    by_cases hu : u = 0
    · simp [hu]
    · obtain ⟨r, v, hr, hv, rfl⟩ := normalize hu
      rw [hTsm, smul_mulVec, smul_dotProduct, smul_eq_mul]
      exact mul_nonneg (mul_self_nonneg r) (hpos1 v hv w)
  -- a kernel vector at e
  obtain ⟨x, hx0, hx⟩ := (eig_iff (mm M e * L * (mm M e).transpose) l).1 (by rw [hP e he]; exact hlP)
  let w0 : Fin p → ℝ := l⁻¹ • L.mulVec ((mm M e).transpose.mulVec x)
  have hw0 : (mm M e).mulVec w0 = x := by
    simp only [w0]
    rw [mulVec_smul, mulVec_mulVec, mulVec_mulVec, hx, smul_smul,
      inv_mul_cancel₀ hl0, one_smul]
  have hNw0 : L⁻¹.mulVec w0 = l⁻¹ • (mm M e).transpose.mulVec x := by
    simp only [w0]
    rw [mulVec_smul, mulVec_mulVec, Matrix.nonsing_inv_mul _ hLd, one_mulVec]
  have hker : (T e e).mulVec w0 = 0 := by
    rw [hTu, he, one_smul, sub_mulVec, smul_mulVec, ← mulVec_mulVec, hw0, hNw0, sub_self]
  have he0 : e ≠ 0 := by
    rintro rfl
    simp at he
  have hall : ∀ u : Fin n → ℝ, (T u u).mulVec w0 = 0 := by
    intro u
    by_cases hu : u = 0
    · simp [hu]
    · refine const_kernel T ?_ ?_ (T e e).rank hTr hpos ?_ hu he0 hker
      · intro u v
        rw [hT, hT, dotProduct_comm, add_comm]
      · intro u
        rw [hTu, transpose_sub, transpose_smul, transpose_smul, transpose_mul, transpose_transpose,
          hNs]
      · obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hrp
        generalize (T e e).rank = r at *
        subst ha
        rw [Nat.add_sub_cancel_left]
        zify at hn ⊢
        nlinarith [sq_nonneg ((a : ℤ) + 1 - r)]
  have hall' : ∀ u : Fin n → ℝ, (mm M u).transpose.mulVec ((mm M u).mulVec w0) =
        (l * (u ⬝ᵥ u)) • L⁻¹.mulVec w0 := by
    intro u
    have := hall u
    rw [hTu, sub_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec, sub_eq_zero] at this
    rw [mul_smul, this, smul_smul, mul_inv_cancel₀ hl0, one_smul]
  have hk : l * (w0 ⬝ᵥ L⁻¹.mulVec w0) = x ⬝ᵥ x := by
    have h1 := hall' e
    rw [he, mul_one] at h1
    rw [← smul_eq_mul, ← dotProduct_smul, ← h1, dotProduct_mulVec, vecMul_transpose, hw0]
  have hxp : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    fun h => hx0 (dotProduct_self_eq_zero.1 h.symm)
  refine ⟨l, (Real.sqrt (x ⬝ᵥ x))⁻¹ • w0, hl0, ?_, ?_⟩
  · rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← mul_assoc, mul_assoc l, ← mul_inv, Real.mul_self_sqrt hxp.le, mul_comm l, mul_assoc, hk,
      inv_mul_cancel₀ hxp.ne']
  · intro u
    rw [mulVec_smul, mulVec_smul, hall' u, mulVec_smul L⁻¹ _ w0, smul_comm]

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B
open Matrix Topology Filter

lemma rank_add_le' {n p : ℕ} (A B : Matrix (Fin n) (Fin p) ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  have h : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [mulVecLin_apply, add_mulVec]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- A basis of a hyperplane as a matrix with a left inverse. -/
lemma hyper {ν : ℕ} {q : Fin (ν + 1) → ℝ} (hq : q ≠ 0) :
    ∃ (B : Matrix (Fin (ν + 1)) (Fin ν) ℝ) (C : Matrix (Fin ν) (Fin (ν + 1)) ℝ),
      C * B = 1 ∧ (∀ v, B.mulVec v ⬝ᵥ q = 0) ∧ ∀ w, w ⬝ᵥ q = 0 → B.mulVec (C.mulVec w) = w := by
  let f : (Fin (ν + 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w => w ⬝ᵥ q
      map_add' := fun a b => add_dotProduct a b q
      map_smul' := fun r a => by simp }
  have hr : Module.finrank ℝ (LinearMap.range f) = 1 := by
    have : LinearMap.range f = ⊤ := by
      rw [LinearMap.range_eq_top]
      refine LinearMap.surjective ?_
      intro h0
      have : f q = 0 := by rw [h0]; rfl
      exact hq (dotProduct_self_eq_zero.1 this)
    rw [this, finrank_top, Module.finrank_self]
  have hk : Module.finrank ℝ (LinearMap.ker f) = ν := by
    have := LinearMap.finrank_range_add_finrank_ker f
    rw [hr, Module.finrank_fin_fun] at this
    omega
  let b := Module.finBasisOfFinrankEq ℝ (LinearMap.ker f) hk
  let B : Matrix (Fin (ν + 1)) (Fin ν) ℝ := Matrix.of fun s j => (b j : Fin (ν + 1) → ℝ) s
  have hB : ∀ v, B.mulVec v = ((∑ j, v j • b j : LinearMap.ker f) : Fin (ν + 1) → ℝ) := by
    intro v
    ext s
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      B, mulVec, dotProduct, of_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  obtain ⟨C, hC⟩ := left_inv (A := B) (fun v hv => by
    rw [hB] at hv
    have h1 : (∑ j, v j • b j : LinearMap.ker f) = 0 := Subtype.ext hv
    funext j
    exact Fintype.linearIndependent_iff.1 b.linearIndependent v h1 j)
  refine ⟨B, C, hC, ?_, ?_⟩
  · intro v
    rw [hB]
    exact (∑ j, v j • b j : LinearMap.ker f).2
  · intro w hw
    have h2 : B.mulVec (b.repr ⟨w, hw⟩) = w := by
      rw [hB]
      have := b.sum_repr ⟨w, hw⟩
      exact congrArg Subtype.val this
    obtain ⟨v, hv⟩ : ∃ v, B.mulVec v = w := ⟨_, h2⟩
    rw [← hv, mulVec_mulVec v C B, hC, one_mulVec]

theorem factor {n : ℕ} (hn0 : 0 < n) : ∀ ν : ℕ, (ν + 1) ^ 2 < 4 * n →
    ∀ (L : Matrix (Fin ν) (Fin ν) ℝ) (M : Fin ν → Matrix (Fin n) (Fin n) ℝ) (P : Polynomial ℝ),
    L.transpose = L →
    (∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → (mm M u * L * (mm M u).transpose).rank = ν) →
    (∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → (mm M u * L * (mm M u).transpose).charpoly = P) →
    (∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → (mm M u * L * (mm M u).transpose).mulVec u = 0) →
    ∃ (c : Fin ν → ℝ) (J : Fin ν → Matrix (Fin n) (Fin n) ℝ),
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s t (u : Fin n → ℝ), (J s).mulVec u ⬝ᵥ (J t).mulVec u = if s = t then u ⬝ᵥ u else 0) ∧
      (∀ s, ∃ C : Fin ν → ℝ, ∀ u, (J s).mulVec u = (mm M u).mulVec C) ∧
      ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → mm M u * L * (mm M u).transpose =
          ∑ s, c s • vecMulVec ((J s).mulVec u) ((J s).mulVec u) := by
  intro ν
  induction ν with
  | zero =>
    intro _ L M P _ _ _ _
    refine ⟨Fin.elim0, Fin.elim0, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0, ?_⟩
    intro u _
    ext i j
    simp [mul_apply]
  | succ ν ih =>
    intro hn L M P hL hrk hP hu0
    obtain ⟨l, w, hl0, hw, hall⟩ := peel (Nat.succ_pos ν) hn0 hn L M P hL hrk hP
    obtain ⟨e, he⟩ : ∃ e : Fin n → ℝ, e ⬝ᵥ e = 1 := ⟨Pi.single ⟨0, hn0⟩ 1, by simp⟩
    have hLd : IsUnit L.det := by
      refine det_of_rank ((hrk e he).symm.le.trans ?_)
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    obtain ⟨q, hq⟩ : ∃ q, q = L⁻¹.mulVec w := ⟨_, rfl⟩
    rw [← hq] at hw
    simp only [← hq] at hall
    have hLq : L.mulVec q = w := by
      rw [hq, mulVec_mulVec, Matrix.mul_nonsing_inv _ hLd, one_mulVec]
    have hq0 : q ≠ 0 := by
      rintro rfl
      simp at hw
    obtain ⟨B, C, hCB, hB, hBC⟩ := hyper hq0
    obtain ⟨J0, hJ0⟩ : ∃ J0, J0 = ∑ s, w s • M s := ⟨_, rfl⟩
    have hJm : ∀ u, J0.mulVec u = (mm M u).mulVec w := fun u => by rw [hJ0, mm_mulVec]
    have hJn : ∀ u, J0.mulVec u ⬝ᵥ J0.mulVec u = u ⬝ᵥ u := by
      intro u
      rw [hJm, dotProduct_mulVec, ← mulVec_transpose, hall, smul_dotProduct, dotProduct_comm q,
        smul_eq_mul]
      linear_combination (u ⬝ᵥ u) * hw
    have hKJ : ∀ u, (mm M u * L * (mm M u).transpose).mulVec (J0.mulVec u) =
        (l * (u ⬝ᵥ u)) • J0.mulVec u := by
      intro u
      rw [hJm, ← mulVec_mulVec, hall, ← mulVec_mulVec, mulVec_smul, hLq, mulVec_smul]
    have ksym : ∀ u, (mm M u * L * (mm M u).transpose).transpose =
        mm M u * L * (mm M u).transpose := by
      intro u
      rw [transpose_mul, transpose_mul, transpose_transpose, hL, Matrix.mul_assoc]
    have hJu1 : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → J0.mulVec u ⬝ᵥ u = 0 := by
      intro u hu
      have h1 := sym_dot (ksym u) (J0.mulVec u) u
      rw [hu0 u hu, dotProduct_zero, hKJ, hu, mul_one, smul_dotProduct, smul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left hl0
    have hJu : ∀ u : Fin n → ℝ, J0.mulVec u ⬝ᵥ u = 0 := by
      intro u
      by_cases hu : u = 0
      · simp [hu]
      · obtain ⟨r, v, hr, hv, rfl⟩ := normalize hu
        simp [mulVec_smul, hJu1 v hv]
    -- the complementary block
    obtain ⟨L2, hL2⟩ : ∃ L2, L2 = L - l • vecMulVec w w := ⟨_, rfl⟩
    have hL2s : L2.transpose = L2 := by
      rw [hL2, transpose_sub, transpose_smul, transpose_vecMulVec, hL]
    have hL2q : L2.mulVec q = 0 := by
      rw [hL2, sub_mulVec, hLq, smul_mulVec, vecMulVec_mulVec]
      have : l • MulOpposite.op (w ⬝ᵥ q) • w = (l * (w ⬝ᵥ q)) • w := by
        rw [op_smul_eq_smul, smul_smul]
      rw [this, hw, one_smul, sub_self]
    have hBCL : B * (C * L2) = L2 := by
      refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
      rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, ← mulVec_mulVec]
      exact hBC _ (by rw [sym_dot hL2s, hL2q, dotProduct_zero])
    obtain ⟨L1, hL1⟩ : ∃ L1, L1 = C * L2 * C.transpose := ⟨_, rfl⟩
    have hL1s : L1.transpose = L1 := by
      rw [hL1, transpose_mul, transpose_mul, transpose_transpose, hL2s, Matrix.mul_assoc]
    have hL21 : B * L1 * B.transpose = L2 := by
      have h1 : (L2 * C.transpose) * B.transpose = L2 := by
        have := congrArg transpose hBCL
        rwa [transpose_mul, transpose_mul, hL2s] at this
      calc B * L1 * B.transpose = (B * (C * L2)) * C.transpose * B.transpose := by
            rw [hL1]
            simp only [Matrix.mul_assoc]
        _ = L2 := by rw [hBCL, h1]
    let M' : Fin ν → Matrix (Fin n) (Fin n) ℝ := fun j => ∑ s, B s j • M s
    have hM' : ∀ u, mm M' u = mm M u * B := by
      intro u
      ext i j
      have := congrFun (mm_mulVec M u (fun s => B s j)) i
      simp only [mm, of_apply, M']
      rw [← this]
      rfl
    have hK' : ∀ u, mm M' u * L1 * (mm M' u).transpose = mm M u * L * (mm M u).transpose -
        l • vecMulVec (J0.mulVec u) (J0.mulVec u) := by
      intro u
      have h1 : mm M' u * L1 * (mm M' u).transpose = mm M u * L2 * (mm M u).transpose := by
        rw [hM', transpose_mul, ← hL21]
        simp only [Matrix.mul_assoc]
      rw [h1, hL2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, vecMul_transpose, hJm]
    have hdef : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → ∀ x, x ≠ l →
        (mm M' u * L1 * (mm M' u).transpose).charpoly.eval x * (x - l) = P.eval x * x := by
      intro u hu x hx
      have h1 := deflate_eval (mm M u * L * (mm M u).transpose) (J0.mulVec u)
        ((hJn u).trans hu) l l (by rw [hKJ, hu, mul_one]) x hx
      rw [hK', h1, hP u hu, sub_add_cancel]
    obtain ⟨c, J, h1, h2, h3, h4⟩ := ih (lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 2) hn) L1 M'
      (mm M' e * L1 * (mm M' e).transpose).charpoly hL1s (fun u hu => by
        refine le_antisymm ?_ ?_
        · refine ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans ?_
          simpa using Matrix.rank_le_width L1
        · have h5 : mm M u * L * (mm M u).transpose = mm M' u * L1 * (mm M' u).transpose +
              vecMulVec (l • J0.mulVec u) (J0.mulVec u) := by
            rw [hK', smul_vecMulVec]
            abel
          have h6 := hrk u hu
          rw [h5] at h6
          have h7 := rank_add_le' (mm M' u * L1 * (mm M' u).transpose)
            (vecMulVec (l • J0.mulVec u) (J0.mulVec u))
          have h8 := Matrix.rank_vecMulVec_le (l • J0.mulVec u) (J0.mulVec u)
          omega) (fun u hu => by
        refine poly_eq_of_ne l fun x hx => ?_
        exact mul_right_cancel₀ (sub_ne_zero.2 hx) ((hdef u hu x hx).trans (hdef e he x hx).symm))
      (fun u hu => by
        rw [hK', sub_mulVec, hu0 u hu, smul_mulVec, vecMulVec_mulVec, hJu]
        simp)
    have hcross : ∀ s u, J0.mulVec u ⬝ᵥ (J s).mulVec u = 0 := by
      intro s u
      obtain ⟨D, hD⟩ := h3 s
      rw [hD, hM', ← mulVec_mulVec, hJm, dotProduct_mulVec, ← mulVec_transpose, hall,
        smul_dotProduct, dotProduct_comm q, hB, smul_zero]
    refine ⟨Fin.cons l c, Fin.cons J0 J, ?_, ?_, ?_, ?_⟩
    · refine Fin.cases ?_ (fun s => ?_)
      · exact skew_of hJu
      · exact h1 s
    · intro s t u
      refine Fin.cases ?_ (fun s => ?_) s <;> refine Fin.cases ?_ (fun t => ?_) t
      · simpa using hJn u
      · simpa [(Fin.succ_ne_zero t).symm] using hcross t u
      · rw [dotProduct_comm]
        simpa [Fin.succ_ne_zero s] using hcross s u
      · simpa using h2 s t u
    · refine Fin.cases ?_ (fun s => ?_)
      · exact ⟨w, hJm⟩
      · obtain ⟨D, hD⟩ := h3 s
        exact ⟨B.mulVec D, fun u => by rw [Fin.cons_succ, hD, hM', mulVec_mulVec]⟩
    · intro u hu
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← h4 u hu, hK']
      abel

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B

open OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B in
theorem OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.diagonal :
  ∀ n ν : ℕ, (ν + 1) ^ 2 < 4 * n →
    ∀ (L : Matrix (Fin ν) (Fin ν) ℝ) (M : Fin ν → Matrix (Fin n) (Fin n) ℝ) (P : Polynomial ℝ),
    L.transpose = L → IsUnit L.det →
    (∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (∑ s, ∑ t, L s t • Matrix.vecMulVec ((M s).mulVec u) ((M t).mulVec u)).rank = ν) →
    (∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (∑ s, ∑ t, L s t • Matrix.vecMulVec ((M s).mulVec u) ((M t).mulVec u)).charpoly = P) →
    (∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (∑ s, ∑ t, L s t • Matrix.vecMulVec ((M s).mulVec u) ((M t).mulVec u)).mulVec u = 0) →
    ∃ (c : Fin ν → ℝ) (J : Fin ν → Matrix (Fin n) (Fin n) ℝ),
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s t (u : Fin n → ℝ), ∑ i, (J s).mulVec u i * (J t).mulVec u i =
        if s = t then ∑ i, u i * u i else 0) ∧
      ∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
        (∑ s, ∑ t, L s t • Matrix.vecMulVec ((M s).mulVec u) ((M t).mulVec u)) =
          ∑ s, c s • Matrix.vecMulVec ((J s).mulVec u) ((J s).mulVec u) := by
  intro n ν hν L M P hL _ hrk hP hu
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp at hν
    · exact h
  simp only [mm_eq] at hrk hP hu ⊢
  obtain ⟨c, J, h1, h2, -, h3⟩ := factor hn0 ν hν L M P hL hrk hP hu
  exact ⟨c, J, h1, h2, h3⟩

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.G.Cas

open Polynomial Finset

/-- Rational functions in several variables. -/
private abbrev MvRatFunc (σ R : Type) [CommRing R] : Type := FractionRing (MvPolynomial σ R)

/-- The element x is a sum of m squares. -/
private def IsSumSqOfLength {K : Type*} [Field K] (m : ℕ) (x : K) : Prop := ∃ f : Fin m → K, x = ∑ i, f i * f i

/-- Clear a common denominator for a finite tuple in `FractionRing R`. -/
lemma clear_denom {R : Type*} [CommRing R] [IsDomain R] {m : ℕ}
    (f : Fin m → FractionRing R) :
    ∃ (d : R) (p : Fin m → R), d ≠ 0 ∧
      ∀ i, algebraMap R (FractionRing R) d * f i = algebraMap R (FractionRing R) (p i) := by
  classical
  have hrep : ∀ i : Fin m, ∃ (n : R) (den : nonZeroDivisors R),
      algebraMap R (FractionRing R) (den : R) * f i = algebraMap R (FractionRing R) n := by
    intro i
    obtain ⟨⟨n, den⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) (f i)
    refine ⟨n, den, ?_⟩
    rw [← h]; dsimp only; rw [IsLocalization.mk'_spec' (FractionRing R) n den]
  choose num den hspec using hrep
  refine ⟨∏ j : Fin m, (den j : R),
    fun i => (∏ j ∈ univ.erase i, (den j : R)) * num i, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => nonZeroDivisors.ne_zero (den j).2
  · intro i
    have hprod : (∏ j : Fin m, (den j : R)) =
        (∏ j ∈ univ.erase i, (den j : R)) * (den i : R) := by
      rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun j => (den j : R)) (Finset.mem_univ i)]
    rw [hprod, map_mul, mul_assoc, hspec i, ← map_mul]

/-- A univariate real polynomial vanishing everywhere is zero. -/
lemma real_poly_eq_zero_of_eval_eq_zero (p : ℝ[X]) (h : ∀ x : ℝ, p.eval x = 0) : p = 0 := by
  by_contra hp
  have hcard : (Finset.range (p.natDegree + 1)).card ≤ p.roots.toFinset.card := by
    have hinj : Function.Injective (fun n : ℕ => (n : ℝ)) := Nat.cast_injective
    have hsub : (Finset.range (p.natDegree + 1)).image (fun n : ℕ => (n : ℝ)) ⊆ p.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
      exact h x
    calc (Finset.range (p.natDegree + 1)).card
        = ((Finset.range (p.natDegree + 1)).image (fun n : ℕ => (n : ℝ))).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
  have hle : p.roots.toFinset.card ≤ p.natDegree :=
    le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' p)
  simp only [Finset.card_range] at hcard
  omega

/-- A multivariate real polynomial vanishing everywhere is zero. -/
lemma mvPoly_eq_zero_of_eval_eq_zero :
    ∀ {k : ℕ} (p : MvPolynomial (Fin k) ℝ), (∀ x : Fin k → ℝ, MvPolynomial.eval x p = 0) → p = 0
  | 0, p, h => by
    have h0 : MvPolynomial.eval (fun i : Fin 0 => i.elim0) p = 0 := h _
    have hp : p = MvPolynomial.C (MvPolynomial.eval (fun i : Fin 0 => i.elim0) p) := by
      ext m
      have hm : m = 0 := Finsupp.ext fun i => i.elim0
      subst hm
      rw [MvPolynomial.coeff_C, if_pos rfl, MvPolynomial.eval_eq']
      rw [Finset.sum_eq_single (0 : Fin 0 →₀ ℕ)]
      · simp
      · intro b _ hb
        exact (hb (Finsupp.ext fun i => i.elim0)).elim
      · intro hnot
        simp [MvPolynomial.notMem_support_iff.mp hnot]
    rw [hp, h0, map_zero]
  | k + 1, p, h => by
    let q : Polynomial (MvPolynomial (Fin k) ℝ) := MvPolynomial.finSuccEquiv ℝ k p
    have hq : q = 0 := by
      apply Polynomial.ext
      intro d
      simp only [Polynomial.coeff_zero]
      apply mvPoly_eq_zero_of_eval_eq_zero (q.coeff d)
      intro x
      have hmap : q.map (MvPolynomial.eval x) = 0 := by
        apply real_poly_eq_zero_of_eval_eq_zero
        intro t
        have hev : (q.map (MvPolynomial.eval x)).eval t = MvPolynomial.eval (Fin.cons t x) p := by
          exact (MvPolynomial.eval_eq_eval_mv_eval' x t p).symm
        rw [hev]
        exact h (Fin.cons t x)
      have hc := congr_arg (fun r : ℝ[X] => r.coeff d) hmap
      simpa [Polynomial.coeff_map] using hc
    exact (MvPolynomial.finSuccEquiv ℝ k).injective (by simpa [q] using hq)

/-- Sums of squares in `MvPolynomial (Fin k) ℝ` are anisotropic. -/
lemma anisotropic_mvPoly (k : ℕ) {m : ℕ} (p : Fin m → MvPolynomial (Fin k) ℝ)
    (h : ∑ i, p i ^ 2 = 0) : ∀ i, p i = 0 := by
  intro i
  apply mvPoly_eq_zero_of_eval_eq_zero
  intro x
  have hx : ∑ j : Fin m, (MvPolynomial.eval x (p j)) ^ 2 = 0 := by
    have := congr_arg (MvPolynomial.eval x) h
    simpa [map_sum, map_pow] using this
  have hsq : (MvPolynomial.eval x (p i)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hx i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hsq

/-- Sums of squares in `MvRatFunc (Fin k) ℝ` are anisotropic. -/
lemma anisotropic_mvRatFunc (k : ℕ) {m : ℕ} (f : Fin m → MvRatFunc (Fin k) ℝ)
    (h : ∑ i, f i ^ 2 = 0) : ∀ i, f i = 0 := by
  obtain ⟨d, p, hd, hspec⟩ := clear_denom f
  have hsum : ∑ i, p i ^ 2 = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ)
    rw [map_sum, map_zero]
    have hrewrite :
        ∑ i, algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) (p i ^ 2) =
        algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) d ^ 2 * ∑ i, f i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_pow, ← hspec i, mul_pow]
    rw [hrewrite, h, mul_zero]
  have hp0 := anisotropic_mvPoly k p hsum
  intro i
  have hd_ne : algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) d ≠ 0 := by
    intro h0
    apply hd
    exact IsFractionRing.injective (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) (by simpa using h0)
  have hmul : algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) d * f i = 0 := by
    rw [hspec i, hp0 i, map_zero]
  exact (mul_eq_zero.mp hmul).resolve_left hd_ne

/-- Over an anisotropic field `K`, the `2 * D`-th coefficient of a sum of squares of polynomials
with `natDegree ≤ D` is the sum of squares of their `D`-th coefficients. -/
lemma coeff_two_mul_sq_of_natDegree_le {K : Type*} [Field K] {r : K[X]} {D : ℕ}
    (hr : r.natDegree ≤ D) : (r ^ 2).coeff (2 * D) = (r.coeff D) ^ 2 := by
  rw [sq, sq, Polynomial.coeff_mul, Finset.sum_eq_single (D, D)]
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h1 : D < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr h1), zero_mul]
    · have h2 : D < x.2 := by
        by_contra h2'
        apply hne
        ext <;> omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr h2), mul_zero]
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    omega

/-- Over an anisotropic field, a nontrivial sum of squares of polynomials is nonzero and has
`natDegree = 2 * max_i (p i).natDegree`. -/
lemma sum_sq_ne_zero_and_natDegree {K : Type*} [Field K]
    (haniso : ∀ {m : ℕ} (v : Fin m → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {m : ℕ} (p : Fin m → K[X]) (hne : ∃ i, p i ≠ 0) :
    let D := Finset.univ.sup (fun i => (p i).natDegree)
    (∑ i, p i ^ 2) ≠ 0 ∧ (∑ i, p i ^ 2).natDegree = 2 * D := by
  intro D
  have hle_D : ∀ i, (p i).natDegree ≤ D := fun i => Finset.le_sup (f := fun j => (p j).natDegree) (Finset.mem_univ i)
  have hcoeff : (∑ i, p i ^ 2).coeff (2 * D) = ∑ i, ((p i).coeff D) ^ 2 := by
    rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun i _ => coeff_two_mul_sq_of_natDegree_le (hle_D i)
  have hcoeff_ne : (∑ i, p i ^ 2).coeff (2 * D) ≠ 0 := by
    rw [hcoeff]
    intro hzero
    have hall := haniso (fun i => (p i).coeff D) hzero
    obtain ⟨i₀, hi₀⟩ := hne
    by_cases hD : D = 0
    · have hd0 : (p i₀).natDegree = 0 := Nat.eq_zero_of_le_zero (hD ▸ hle_D i₀)
      have hlc : (p i₀).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hi₀
      rw [Polynomial.leadingCoeff, hd0, ← hD] at hlc
      exact hlc (hall i₀)
    · have huniv : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ huniv (fun i => (p i).natDegree)
      have hj_ne : p j ≠ 0 := by
        intro hpj
        rw [hpj, Polynomial.natDegree_zero] at hj
        exact hD hj
      have hlc : (p j).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hj_ne
      rw [Polynomial.leadingCoeff, ← hj] at hlc
      exact hlc (hall j)
  have hsum_ne : (∑ i, p i ^ 2) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hcoeff_ne
    exact hcoeff_ne rfl
  refine ⟨hsum_ne, le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)⟩
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  calc (p i ^ 2).natDegree ≤ 2 * (p i).natDegree := Polynomial.natDegree_pow_le
    _ ≤ 2 * D := Nat.mul_le_mul_left 2 (hle_D i)

/-- Cassels' Lemma (1964): over an anisotropic field `K`, if `f ∈ K[X]` satisfies
`f * q^2 = ∑ p_i^2` with `q ≠ 0`, then `f = ∑ r_i^2` in `K[X]`. -/
lemma cassels_lemma {K : Type*} [Field K]
    (haniso : ∀ {m : ℕ} (v : Fin m → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {m : ℕ} (f : K[X]) :
    ∀ (d : ℕ) (q : K[X]) (p : Fin m → K[X]),
      q ≠ 0 → q.natDegree ≤ d → f * q ^ 2 = ∑ i, p i ^ 2 →
      ∃ r : Fin m → K[X], f = ∑ i, r i ^ 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro q p hq hqd hfq
    by_cases hdeg0 : q.natDegree = 0
    · set c₀ : K := q.coeff 0
      have hqC : q = Polynomial.C c₀ := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hc0 : c₀ ≠ 0 := by
        intro hc
        apply hq
        rw [hqC, hc, map_zero]
      refine ⟨fun i => Polynomial.C c₀⁻¹ * p i, ?_⟩
      have h1 : ∑ i, (Polynomial.C c₀⁻¹ * p i) ^ 2 =
          Polynomial.C (c₀⁻¹ ^ 2) * ∑ i, p i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow, map_pow]
      rw [h1, ← hfq, hqC, ← map_pow, mul_left_comm, ← map_mul]
      have hinv : c₀⁻¹ ^ 2 * c₀ ^ 2 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hc0, one_pow]
      rw [hinv, map_one, mul_one]
    · have hqpos : 0 < q.natDegree := Nat.pos_of_ne_zero hdeg0
      let g : Fin m → K[X] := fun i => p i / q
      let r : Fin m → K[X] := fun i => p i % q
      have hdiv : ∀ i, p i = q * g i + r i := fun i => (EuclideanDomain.div_add_mod (p i) q).symm
      by_cases hall0 : ∀ i, r i = 0
      · refine ⟨g, ?_⟩
        have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
        apply mul_right_cancel₀ hq2
        rw [hfq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hdiv i, hall0 i, add_zero, mul_comm q (g i), mul_pow]
      · push Not at hall0
        have hr_deg : ∀ i, (r i).natDegree < q.natDegree := by
          intro i
          by_cases hri : r i = 0
          · rw [hri, Polynomial.natDegree_zero]
            exact hqpos
          · have hlt := Polynomial.degree_mod_lt (p i) hq
            rwa [Polynomial.degree_eq_natDegree hri, Polynomial.degree_eq_natDegree hq,
              Nat.cast_lt] at hlt
        obtain ⟨hS_ne, hS_deg⟩ := sum_sq_ne_zero_and_natDegree haniso r hall0
        let D := Finset.univ.sup (fun i => (r i).natDegree)
        have hD_lt : D < q.natDegree := by
          obtain ⟨i₀, _⟩ := hall0
          obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ i₀⟩
            (fun i => (r i).natDegree)
          rw [show D = (r j).natDegree from hj]; exact hr_deg j
        -- Cassels reflection
        let A : K[X] := (∑ i, g i ^ 2) - f
        let B : K[X] := (∑ i, p i * g i) - f * q
        let q₁ : K[X] := q * A - 2 * B
        let p₁ : Fin m → K[X] := fun i => A * p i - 2 * B * g i
        have hS_eq : ∑ i, r i ^ 2 = q * q₁ := by
          have hr_sub : ∀ i, r i = p i - q * g i := fun i => by
            have := hdiv i
            linear_combination -this
          have hexp : ∑ i, r i ^ 2 =
              (∑ i, p i ^ 2) - 2 * q * (∑ i, p i * g i) + q ^ 2 * (∑ i, g i ^ 2) := by
            calc ∑ i, r i ^ 2
                = ∑ i, (p i ^ 2 - 2 * q * (p i * g i) + q ^ 2 * g i ^ 2) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [hr_sub i]; ring
              _ = (∑ i, p i ^ 2) - ∑ i, 2 * q * (p i * g i) + ∑ i, q ^ 2 * g i ^ 2 := by
                  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
              _ = (∑ i, p i ^ 2) - 2 * q * (∑ i, p i * g i) + q ^ 2 * (∑ i, g i ^ 2) := by
                  rw [← Finset.mul_sum, ← Finset.mul_sum]
          rw [hexp, ← hfq]
          simp only [q₁, A, B]
          ring
        have hq₁_ne : q₁ ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hS_eq
          exact hS_ne hS_eq
        have hq₁_deg : q₁.natDegree < q.natDegree := by
          have hmul_deg : (q * q₁).natDegree = q.natDegree + q₁.natDegree :=
            Polynomial.natDegree_mul hq hq₁_ne
          rw [← hS_eq, hS_deg] at hmul_deg
          omega
        have hfq₁ : f * q₁ ^ 2 = ∑ i, p₁ i ^ 2 := by
          have hexp : ∑ i, p₁ i ^ 2 =
              A ^ 2 * (∑ i, p i ^ 2) - 4 * A * B * (∑ i, p i * g i) +
                4 * B ^ 2 * (∑ i, g i ^ 2) := by
            calc ∑ i, p₁ i ^ 2
                = ∑ i, (A ^ 2 * p i ^ 2 - 4 * A * B * (p i * g i) + 4 * B ^ 2 * g i ^ 2) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  simp only [p₁]; ring
              _ = (∑ i, A ^ 2 * p i ^ 2) - (∑ i, 4 * A * B * (p i * g i)) +
                    (∑ i, 4 * B ^ 2 * g i ^ 2) := by
                  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
              _ = A ^ 2 * (∑ i, p i ^ 2) - 4 * A * B * (∑ i, p i * g i) +
                    4 * B ^ 2 * (∑ i, g i ^ 2) := by
                  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
          rw [hexp, ← hfq]
          have hpg : ∑ i, p i * g i = B + f * q := by simp only [B]; ring
          have hgg : ∑ i, g i ^ 2 = A + f := by simp only [A]; ring
          rw [hpg, hgg]
          simp only [q₁]
          ring
        exact ih q₁.natDegree (lt_of_lt_of_le hq₁_deg hqd) q₁ p₁ hq₁_ne le_rfl hfq₁

/-- Variable-adjunction step: if `c` is not a sum of `m` squares in an anisotropic field `K`
of characteristic zero, then `C c + X^2` is not a sum of `m + 1` squares in `K[X]`. -/
lemma not_sum_sq_poly_add_X_sq {K : Type*} [Field K] [CharZero K]
    (haniso : ∀ {m : ℕ} (v : Fin m → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {m : ℕ} {c : K} (hc : ¬ IsSumSqOfLength m c) :
    ¬ ∃ p : Fin (m + 1) → K[X], Polynomial.C c + Polynomial.X ^ 2 = ∑ i, p i ^ 2 := by
  rintro ⟨p, hp⟩
  have hne : ∃ i, p i ≠ 0 := by
    by_contra h0
    push Not at h0
    have hsum0 : (∑ i, p i ^ 2) = 0 := Finset.sum_eq_zero fun i _ => by rw [h0 i]; ring
    rw [hsum0] at hp
    have hcoeff2 := congr_arg (fun r : K[X] => r.coeff 2) hp
    simp [Polynomial.coeff_X_pow] at hcoeff2
  obtain ⟨_, hdeg⟩ := sum_sq_ne_zero_and_natDegree haniso p hne
  have hdeg_lhs : (Polynomial.C c + Polynomial.X ^ 2 : K[X]).natDegree = 2 := by
    have hCdeg : (Polynomial.C c : K[X]).natDegree < (Polynomial.X ^ 2 : K[X]).natDegree := by
      simp [Polynomial.natDegree_C]
    rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt hCdeg,
      Polynomial.natDegree_X_pow]
  rw [← hp, hdeg_lhs] at hdeg
  have hdeg_le : ∀ i, (p i).natDegree ≤ 1 := fun i => by
    have hi : (p i).natDegree ≤ Finset.univ.sup (fun j => (p j).natDegree) :=
      Finset.le_sup (f := fun j => (p j).natDegree) (Finset.mem_univ i)
    omega
  have hp0_lin : p 0 = Polynomial.C ((p 0).coeff 1) * Polynomial.X +
      Polynomial.C ((p 0).coeff 0) := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hdeg_le 0; omega)]
      simp
  set a : K := (p 0).coeff 1
  set b : K := (p 0).coeff 0
  have heval0 : ∃ t : K, ((p 0).eval t) ^ 2 = t ^ 2 := by
    by_cases ha : a = 1
    · refine ⟨-b / 2, ?_⟩
      rw [hp0_lin, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_C, ha]
      have h2 : (2 : K) ≠ 0 := by norm_num
      field_simp [h2]
      ring
    · refine ⟨b / (1 - a), ?_⟩
      rw [hp0_lin, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_C]
      have h1a : (1 - a : K) ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
      field_simp [h1a]
      ring
  obtain ⟨t, ht⟩ := heval0
  have hev : c + t ^ 2 = ((p 0).eval t) ^ 2 + ∑ i : Fin m, ((p i.succ).eval t) ^ 2 := by
    have := congr_arg (Polynomial.eval t) hp
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum] at this
    rw [Fin.sum_univ_succ] at this
    exact this
  rw [ht] at hev
  apply hc
  refine ⟨fun i => (p i.succ).eval t, ?_⟩
  have hcancel : c = ∑ i : Fin m, ((p i.succ).eval t) ^ 2 := by
    linear_combination hev
  simpa [sq] using hcancel

/-- The sum of the squares of k + 1 variables is not a sum of k squares of rational functions. -/
theorem cassels :
    ∀ n : ℕ, ¬ IsSumSqOfLength n (algebraMap (MvPolynomial (Fin (n + 1)) ℝ) (MvRatFunc (Fin (n + 1)) ℝ)
      (∑ i, MvPolynomial.X i * MvPolynomial.X i))
  | 0 => by
    rintro ⟨f, hf⟩
    rw [Fin.sum_univ_zero, Fin.sum_univ_one] at hf
    have h := IsFractionRing.injective (MvPolynomial (Fin 1) ℝ) (MvRatFunc (Fin 1) ℝ)
      (hf.trans (map_zero _).symm)
    exact MvPolynomial.X_ne_zero (R := ℝ) (0 : Fin 1) (mul_self_eq_zero.1 h)
  | k + 1 => by
    intro hsum
    have ih := cassels k
    set K := MvRatFunc (Fin (k + 1)) ℝ
    set ιK : MvPolynomial (Fin (k + 1)) ℝ →+* K :=
      algebraMap (MvPolynomial (Fin (k + 1)) ℝ) (MvRatFunc (Fin (k + 1)) ℝ)
    set ιKX : K[X] →+* FractionRing K[X] := algebraMap K[X] (FractionRing K[X])
    -- Build the injective ring homomorphism MvPolynomial (Fin (k + 1 + 1)) ℝ →+* FractionRing K[X]
    let e := MvPolynomial.finSuccEquiv ℝ (k + 1)
    let φPoly : MvPolynomial (Fin (k + 1 + 1)) ℝ →+* K[X] :=
      (Polynomial.mapRingHom ιK).comp e.toAlgHom.toRingHom
    have hφPoly_inj : Function.Injective φPoly := by
      have hιK_inj : Function.Injective ιK :=
        IsFractionRing.injective (MvPolynomial (Fin (k + 1)) ℝ) K
      exact (Polynomial.map_injective ιK hιK_inj).comp e.injective
    let φ : MvPolynomial (Fin (k + 1 + 1)) ℝ →+* FractionRing K[X] := ιKX.comp φPoly
    have hφ_inj : Function.Injective φ :=
      (IsFractionRing.injective K[X] (FractionRing K[X])).comp hφPoly_inj
    let Φ : MvRatFunc (Fin (k + 1 + 1)) ℝ →+* FractionRing K[X] :=
      IsFractionRing.lift hφ_inj
    -- Compute the image of 1 + ∑ i : Fin (k + 1), X i * X i under φPoly
    set c : K := ιK (∑ i : Fin (k + 1), MvPolynomial.X i * MvPolynomial.X i)
    have himg : φPoly (∑ i : Fin (k + 1 + 1), MvPolynomial.X i * MvPolynomial.X i) =
        Polynomial.C c + Polynomial.X ^ 2 := by
      have hX0 : φPoly (MvPolynomial.X 0) = Polynomial.X := by
        simp [φPoly, e, MvPolynomial.finSuccEquiv_X_zero]
      have hXs : ∀ i : Fin (k + 1), φPoly (MvPolynomial.X i.succ) = Polynomial.C (ιK (MvPolynomial.X i)) := by
        intro i
        simp [φPoly, e, MvPolynomial.finSuccEquiv_X_succ]
      rw [Fin.sum_univ_succ, map_add, map_mul, hX0, map_sum]
      have hsum_eq : ∑ i : Fin (k + 1), φPoly (MvPolynomial.X i.succ * MvPolynomial.X i.succ) =
          Polynomial.C (ιK (∑ i : Fin (k + 1), MvPolynomial.X i * MvPolynomial.X i)) := by
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, hXs i, ← map_mul, ← map_mul]
      rw [hsum_eq]
      simp only [c]
      ring
    obtain ⟨g, hg⟩ := hsum
    have hΦg : ιKX (Polynomial.C c + Polynomial.X ^ 2) = ∑ i : Fin (k + 1), (Φ (g i)) ^ 2 := by
      have := congr_arg Φ hg
      rw [IsFractionRing.lift_algebraMap] at this
      rw [show φ = ιKX.comp φPoly from rfl, RingHom.comp_apply, himg] at this
      simp only [map_sum, map_mul] at this
      simpa [sq] using this
    obtain ⟨q, p, hq, hspec⟩ := clear_denom (fun i => Φ (g i))
    have hpoly_eq : (Polynomial.C c + Polynomial.X ^ 2) * q ^ 2 = ∑ i : Fin (k + 1), p i ^ 2 := by
      apply IsFractionRing.injective K[X] (FractionRing K[X])
      rw [map_mul, map_pow, map_sum, hΦg, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_pow, ← hspec i, mul_comm, mul_pow]
    have hpoly_sum := cassels_lemma (anisotropic_mvRatFunc (k + 1))
      (Polynomial.C c + Polynomial.X ^ 2) q.natDegree q p hq le_rfl hpoly_eq
    exact not_sum_sq_poly_add_X_sq (anisotropic_mvRatFunc (k + 1)) ih hpoly_sum

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.G.Cas

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.OQ

section
open Matrix OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B
section k1
private abbrev R4 := MvPolynomial (Fin 4) ℝ

/-- A definite quadratic form in four variables is not a sum of three squares of rational functions. -/
lemma no3 (f D : R4) (B : Fin 4 → Fin 4 → ℝ) (hB : ∀ x, MvPolynomial.eval x f = ∑ j, ∑ k, x j * x k * B j k)
    (hD : D ≠ 0) (g : Fin 3 → R4) (h : ∑ i, g i * g i = 2 * D ^ 2 * f) : ∃ x, x ≠ 0 ∧ MvPolynomial.eval x f ≤ 0 := by
  by_contra hh
  push Not at hh
  let F : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun j k => (B j k + B k j) / 2
  have Ft : F.transpose = F := by ext j k; simp [F, add_comm]
  have hF : ∀ x, MvPolynomial.eval x f = F *ᵥ x ⬝ᵥ x := by
    intro x
    rw [hB]
    have e1 : F *ᵥ x ⬝ᵥ x = ∑ j, ∑ k, (x j * x k * B j k + x k * x j * B k j) / 2 := by
      simp only [dotProduct, mulVec, F, of_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [e1]
    simp only [add_div, Finset.sum_add_distrib]
    have e2 : ∑ j, ∑ k, x k * x j * B k j / 2 = ∑ j, ∑ k, x j * x k * B j k / 2 := Finset.sum_comm
    rw [e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  obtain ⟨x, e, h1, h2, h3, -⟩ := spec Ft
  have hx : ∀ i, x i ≠ 0 := by
    intro i h0
    have := h1 i i
    simp [h0] at this
  have he : ∀ i, 0 < e i := by
    intro i
    have := hh (x i) (hx i)
    rw [hF, h2, smul_dotProduct, h1, if_pos rfl, smul_eq_mul, mul_one] at this
    exact this
  let c : Fin 4 → ℝ := fun i => (Real.sqrt (e i))⁻¹
  have hc : ∀ i, c i ≠ 0 := fun i => inv_ne_zero (Real.sqrt_pos.2 (he i)).ne'
  have hce : ∀ i, c i * c i * e i = 1 := by
    intro i
    have := Real.mul_self_sqrt (he i).le
    have h0 := (Real.sqrt_pos.2 (he i)).ne'
    simp only [c]
    rw [← mul_inv, this, inv_mul_cancel₀ (he i).ne']
  let L : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun t => ∑ i, (t i * c i) • x i
  let θ : R4 →ₐ[ℝ] R4 := MvPolynomial.aeval fun a => ∑ i, MvPolynomial.C (c i * x i a) * MvPolynomial.X i
  have hθ : ∀ (p : R4) (t : Fin 4 → ℝ), MvPolynomial.eval t (θ p) = MvPolynomial.eval (L t) p := by
    intro p t
    have := MvPolynomial.comp_aeval_apply (R := ℝ) (f := fun a => ∑ i, MvPolynomial.C (c i * x i a) * MvPolynomial.X i)
      (MvPolynomial.aeval t : R4 →ₐ[ℝ] ℝ) p
    rw [show MvPolynomial.eval t (θ p) = MvPolynomial.aeval t (θ p) from rfl, this]
    show MvPolynomial.eval _ p = _
    congr 2
    ext a
    simp only [map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.algHom_C, L, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by simp; ring
  have hLf : ∀ t, MvPolynomial.eval (L t) f = ∑ i, t i * t i := by
    intro t
    rw [hF]
    have e1 : F *ᵥ L t = ∑ i, (t i * c i * e i) • x i := by
      simp only [L, mulVec_sum, mulVec_smul, h2, smul_smul]
    rw [e1, sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [L, dotProduct_sum, smul_dotProduct, dotProduct_smul, h1, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl]; linear_combination (t i * t i) * hce i
    · intro j _ hj; rw [if_neg hj.symm]; ring
    · simp
  have hθf : θ f = ∑ i, MvPolynomial.X i * MvPolynomial.X i := by
    refine MvPolynomial.funext fun t => ?_
    rw [hθ, hLf]; simp
  have hθD : θ D ≠ 0 := by
    intro h0
    apply hD
    refine MvPolynomial.funext fun v => ?_
    have := hθ D (fun i => (c i)⁻¹ * (x i ⬝ᵥ v))
    rw [h0, map_zero] at this
    rw [map_zero, this]
    congr 2
    simp only [L]
    conv_lhs => rw [h3 v]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have := hc i
    field_simp
  let ι := algebraMap R4 (OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.G.Cas.MvRatFunc (Fin 4) ℝ)
  have ιi : Function.Injective ι := IsFractionRing.injective _ _
  have hs : (Real.sqrt 2) ≠ 0 := by positivity
  let G : R4 := MvPolynomial.C (Real.sqrt 2) * θ D
  have hG : ι G ≠ 0 := by
    intro h0
    have := ιi (h0.trans (map_zero ι).symm)
    exact mul_ne_zero (fun h => hs (MvPolynomial.C_injective (Fin 4) ℝ (h.trans (map_zero MvPolynomial.C).symm))) hθD this
  have hG2 : G * G = 2 * θ D ^ 2 := by
    have : (MvPolynomial.C (Real.sqrt 2) : R4) * MvPolynomial.C (Real.sqrt 2) = 2 := by
      rw [← map_mul, Real.mul_self_sqrt (by norm_num)]; exact map_ofNat _ 2
    simp only [G]
    linear_combination (θ D ^ 2) * this
  refine OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.G.Cas.cassels 3 ⟨fun i => ι (θ (g i)) / ι G, ?_⟩
  have k := congrArg (fun p => ι (θ p)) h
  simp only [map_sum, map_mul, map_pow, map_ofNat] at k
  rw [hθf] at k
  have k2 : ι G * ι G = 2 * ι (θ D) ^ 2 := by rw [← map_mul, hG2, map_mul, map_pow, map_ofNat]
  rw [← k2] at k
  have k3 : ∑ i, ι (θ (g i)) / ι G * (ι (θ (g i)) / ι G) = (∑ i, ι (θ (g i)) * ι (θ (g i))) / (ι G * ι G) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [div_mul_div_comm]
  rw [k3, k, mul_div_cancel_left₀ _ (mul_ne_zero hG hG)]

lemma deg_two {n : ℕ} [NeZero n] (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous 2) :
    ∃ B : Fin n → Fin n → ℝ, ∀ u, MvPolynomial.eval u p = ∑ j, ∑ k, u j * u k * B j k := by
  have h : ∀ d ∈ p.support, ∃ j k, d = Finsupp.single j 1 + Finsupp.single k 1 := by
    intro d hd
    have h1 := hp (MvPolynomial.mem_support_iff.1 hd)
    rw [Finsupp.weight_apply] at h1
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at h1
    have h1' : d.degree = 2 := h1
    have hd0 : d ≠ 0 := by
      rintro rfl
      simp at h1'
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hd0
    have e1 : Finsupp.single j 1 ≤ d := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj)
    obtain ⟨c, rfl⟩ := exists_add_of_le e1
    rw [map_add, Finsupp.degree_single] at h1'
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at h1'
    obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 hc0
    have e2 : Finsupp.single k 1 ≤ c := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hk)
    obtain ⟨c', rfl⟩ := exists_add_of_le e2
    rw [map_add, Finsupp.degree_single] at h1'
    have : c' = 0 := (Finsupp.degree_eq_zero_iff c').1 (by omega)
    exact ⟨j, k, by rw [this, add_zero]⟩
  haveI : Nonempty (Fin n) := ⟨0⟩
  choose! f g hfg using h
  refine ⟨fun j k => ∑ d ∈ p.support, if j = f d ∧ k = g d then p.coeff d else 0, fun u => ?_⟩
  rw [MvPolynomial.eval_eq']
  simp only [Finset.mul_sum]
  conv_rhs =>
    enter [2, j]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_eq_single (f d), Finset.sum_eq_single (g d)]
  · rw [if_pos ⟨rfl, rfl⟩, mul_comm]
    congr 1
    conv_lhs => rw [hfg d hd]
    simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, Finsupp.single_apply, pow_ite,
      pow_one, pow_zero, Finset.prod_ite_eq, Finset.mem_univ, if_true]
  · intro k _ hk
    rw [if_neg fun h => hk h.2, mul_zero]
  · simp
  · intro j _ hj
    exact Finset.sum_eq_zero fun k _ => by rw [if_neg fun h => hj h.1, mul_zero]
  · simp

lemma hom_eval {k n : ℕ} {p : MvPolynomial (Fin k) ℝ} (hp : p.IsHomogeneous n) (r : ℝ)
    (u : Fin k → ℝ) : MvPolynomial.eval (r • u) p = r ^ n * MvPolynomial.eval u p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 := hp (MvPolynomial.mem_support_iff.1 hd)
  rw [Finsupp.weight_apply] at h1
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at h1
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [show ∑ i ∈ d.support, d i = n from h1]
  ring

/-- A polynomial function that is homogeneous of degree two is a quadratic form. -/
lemma quad_of_hom {n : ℕ} [NeZero n] (c : MvPolynomial (Fin n) ℝ)
    (hc : ∀ (r : ℝ) u, MvPolynomial.eval (r • u) c = r ^ 2 * MvPolynomial.eval u c) :
    ∃ B : Fin n → Fin n → ℝ, ∀ u, MvPolynomial.eval u c = ∑ j, ∑ k, u j * u k * B j k := by
  obtain ⟨B, hB⟩ := deg_two (MvPolynomial.homogeneousComponent 2 c)
    (MvPolynomial.homogeneousComponent_isHomogeneous 2 c)
  refine ⟨B, fun u => ?_⟩
  rw [← hB]
  let P : Polynomial ℝ := ∑ i ∈ Finset.range (c.totalDegree + 1),
    Polynomial.C (MvPolynomial.eval u (MvPolynomial.homogeneousComponent i c)) * Polynomial.X ^ i
  have hP : P = Polynomial.C (MvPolynomial.eval u c) * Polynomial.X ^ 2 := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.finite_singleton (0 : ℝ)).infinite_compl.mono fun r hr => ?_)
    have _ : r ≠ 0 := hr
    show P.eval r = _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      mul_comm, ← hc r]
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent c]
    rw [map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
    exact (hom_eval (MvPolynomial.homogeneousComponent_isHomogeneous i c) r u).symm
  have h2 := congrArg (fun Q : Polynomial ℝ => Q.coeff 2) hP
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    if_true, mul_one] at h2
  rw [← h2]
  by_cases hd : 2 ∈ Finset.range (c.totalDegree + 1)
  · rw [Finset.sum_eq_single_of_mem 2 hd]
    · simp
    · intro i _ hi
      rw [if_neg (Ne.symm hi), mul_zero]
  · rw [Finset.sum_eq_zero, MvPolynomial.homogeneousComponent_eq_zero, map_zero]
    · simpa using hd
    · intro i hi
      rw [if_neg, mul_zero]
      rintro rfl
      exact hd hi

/-- A fourth root of a form of degree eight is a form of degree two. -/
lemma root_hom {n : ℕ} (τ δ : MvPolynomial (Fin n) ℝ) (h : τ ^ 4 = δ)
    (hδ : ∀ (r : ℝ) x, MvPolynomial.eval (r • x) δ = r ^ 8 * MvPolynomial.eval x δ) (r : ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval (r • x) τ = r ^ 2 * MvPolynomial.eval x τ := by
  let T : Polynomial ℝ := MvPolynomial.aeval (fun i => Polynomial.C (x i) * Polynomial.X) τ
  have hT : ∀ r, T.eval r = MvPolynomial.eval (r • x) τ := by
    intro r
    have := MvPolynomial.comp_aeval_apply (R := ℝ) (f := fun i => Polynomial.C (x i) * Polynomial.X) (Polynomial.aeval (R := ℝ) r) τ
    simp only [Polynomial.coe_aeval_eq_eval] at this
    rw [this]
    show MvPolynomial.eval _ τ = _
    congr 2
    ext i; simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨c, hc⟩ : ∃ c, c = MvPolynomial.eval x τ := ⟨_, rfl⟩
  let S : Polynomial ℝ := Polynomial.C c * Polynomial.X ^ 2
  have h4 : T ^ 4 = S ^ 4 := by
    refine Polynomial.funext fun r => ?_
    rw [Polynomial.eval_pow, hT, ← map_pow, h, hδ, ← h, map_pow, ← hc]
    simp only [S, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  have T1 : T.eval 1 = c := by rw [hT, one_smul, hc]
  have S1 : S.eval 1 = c := by simp [S]
  have main : T = S := by
    have k : (T ^ 2 - S ^ 2) * (T ^ 2 + S ^ 2) = 0 := by linear_combination h4
    have k2 : (T - S) * (T + S) = 0 := by
      rcases mul_eq_zero.1 k with k | k
      · linear_combination k
      · have : T = 0 := by
          refine Polynomial.funext fun r => ?_
          have := congrArg (Polynomial.eval r) k
          simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_zero] at this ⊢
          nlinarith [sq_nonneg (T.eval r), sq_nonneg (S.eval r)]
        rw [this] at k ⊢
        linear_combination -k
    rcases mul_eq_zero.1 k2 with k | k
    · exact sub_eq_zero.1 k
    · have := congrArg (Polynomial.eval 1) k
      rw [Polynomial.eval_add, T1, S1, Polynomial.eval_zero] at this
      have c0 : c = 0 := by linarith
      have : S = 0 := by simp [S, c0]
      rw [this, add_zero] at k
      rw [k, this]
  rw [← hT, main, ← hc]
  simp only [S, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring
end k1
end

section
open Matrix OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B
/-- Rigidity of the kernel. If T(u,u) has the two nonzero eigenvalues a and b with multiplicities p + q = 8, then the
square of T(w,w) for w in the kernel of T(u,u) is the squared norm of w times an explicit quadratic form. -/

lemma bil {n : ℕ} {R : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) :
    ∃ T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ,
      (∀ u, T u u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) ∧
      (∀ u v, T u v = T v u) ∧ (∀ u v, (T u v).transpose = T u v) ∧
      ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v := by
  have h4 := pair_symm' h1 h2 h3
  obtain ⟨T, hT⟩ := polar R
  have hTu : ∀ u, T u u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l := by
    intro u
    ext l i
    rw [hT, of_apply]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hs : ∀ u v, T u v = T v u := by
    intro u v
    ext l i
    rw [hT, hT]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have ht : ∀ u v, (T u v).transpose = T u v := by
    intro u v
    ext l i
    rw [transpose_apply, hT, hT, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have : R l k j i = R i j k l := by rw [h4 l k j i, h1 j i l k, h2 i j l k, neg_neg]
    rw [this]
    ring
  have hdot : ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = ∑ l, ∑ i, ∑ j, ∑ k,
      (1 / 2 : ℝ) * (u j * v k + v j * u k) * R i j k l * x i * y l := by
    intro u v x y
    simp only [mulVec, dotProduct, hT, Finset.sum_mul]
  have hp : ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v := by
    intro u v x y
    have e : ∀ u v x y : Fin n → ℝ, (T u v).mulVec x ⬝ᵥ y = ∑ l, ∑ i, ∑ j, ∑ k,
        (1 / 2 : ℝ) * (u j * v k * x i * y l) * (R i j k l + R i k j l) := by
      intro u v x y
      rw [hdot]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
      have : ∀ g : Fin n → Fin n → ℝ, ∑ j, ∑ k, (1 / 2 : ℝ) * (u j * v k + v j * u k) * g j k *
          x i * y l = ∑ j, ∑ k, (1 / 2 : ℝ) * (u j * v k * x i * y l) * (g j k + g k j) := by
        intro g
        have a1 : ∑ j, ∑ k, (1 / 2 : ℝ) * (v j * u k) * g j k * x i * y l =
            ∑ j, ∑ k, (1 / 2 : ℝ) * (v k * u j) * g k j * x i * y l := Finset.sum_comm
        have a2 : ∑ j, ∑ k, (1 / 2 : ℝ) * (u j * v k + v j * u k) * g j k * x i * y l =
            ∑ j, ∑ k, (1 / 2 : ℝ) * (u j * v k) * g j k * x i * y l +
              ∑ j, ∑ k, (1 / 2 : ℝ) * (v j * u k) * g j k * x i * y l := by
          simp only [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
        rw [a2, a1]
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      exact this fun j k => R i j k l
    rw [e, e, sum4]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    have a1 : R j i l k = R i j k l := by rw [h1 j i l k, h2 i j l k, neg_neg]
    have a2 : R j l i k = R i k j l := h4 j l i k
    rw [a1, a2]
    ring
  exact ⟨T, hTu, hs, ht, hp⟩

/-- Two orthogonal projections. -/
private structure Two (a1 a2 : ℝ) (J P1 P2 : Matrix (Fin 16) (Fin 16) ℝ) : Prop where
  s1 : P1.transpose = P1
  s2 : P2.transpose = P2
  i1 : P1 * P1 = P1
  i2 : P2 * P2 = P2
  o12 : P1 * P2 = 0
  o21 : P2 * P1 = 0
  hJ : J = a1 • P1 + a2 • P2

namespace Two
variable {a1 a2 : ℝ} {J P1 P2 : Matrix (Fin 16) (Fin 16) ℝ}

lemma sq (h : Two a1 a2 J P1 P2) : J * J = (a1 * a1) • P1 + (a2 * a2) • P2 := by
  rw [h.hJ, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, h.i1, h.i2, h.o12, h.o21, smul_zero, add_zero,
    zero_add, smul_smul]

end Two
end

section
open Matrix OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B
namespace Two
variable {a1 a2 : ℝ} {J P1 P2 : Matrix (Fin 16) (Fin 16) ℝ}

lemma cube (h : Two a1 a2 J P1 P2) : J * (J * J) = (a1 + a2) • (J * J) - (a1 * a2) • J := by
  rw [h.sq, h.hJ, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, h.i1, h.i2, h.o12, h.o21, smul_zero, add_zero,
    zero_add, smul_smul]
  module

lemma rank (h : Two a1 a2 J P1 P2) (h1 : a1 ≠ 0) (h2 : a2 ≠ 0) : J.rank = P1.rank + P2.rank := by
  have hQ : (P1 + P2).rank = P1.rank + P2.rank := by
    have e := rank_proj (W := P1 + P2) (by rw [transpose_add, h.s1, h.s2]) (by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h.i1, h.i2, h.o12, h.o21, add_zero, zero_add])
    rw [trace_add, ← rank_proj h.s1 h.i1, ← rank_proj h.s2 h.i2] at e
    exact_mod_cast e
  have e1 : J = J * (P1 + P2) := by
    rw [h.hJ, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.smul_mul, h.i1, h.i2, h.o12, h.o21, smul_zero, add_zero, zero_add]
  have e2 : P1 + P2 = J * (a1⁻¹ • P1 + a2⁻¹ • P2) := by
    rw [h.hJ, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, h.i1, h.i2, h.o12, h.o21, smul_zero, add_zero,
      zero_add, smul_smul, inv_mul_cancel₀ h1, inv_mul_cancel₀ h2, one_smul]
  refine le_antisymm ?_ ?_
  · rw [e1, ← hQ]
    exact Matrix.rank_mul_le_right _ _
  · rw [← hQ, e2]
    exact Matrix.rank_mul_le_left _ _

end Two
section k8
private abbrev M16 := Matrix (Fin 16) (Fin 16) ℝ
private abbrev V16 := Fin 16 → ℝ

lemma mext {M M' : M16} (h : ∀ y, M *ᵥ y = M' *ᵥ y) : M = M' :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by rw [toLin'_apply, toLin'_apply, h])

lemma gramA {L R N G A : M16} {s n : ℝ} (c : L.transpose * G * L * (L.transpose * G * L * (L.transpose * G * L)) =
      s • (L.transpose * G * L * (L.transpose * G * L)) - n • (L.transpose * G * L)) (NL : N * L = L) (AG : A * G = N) (GA : G * A = N)
    (NA : N * A = A) (AN : A * N = A) (Nt : N.transpose = N) (hR : L * R = N) :
    (L * L.transpose) * G * (L * L.transpose) = s • (L * L.transpose) - n • A := by
  have hR' : R.transpose * L.transpose = N := by rw [← transpose_mul, hR, Nt]
  have LN : L.transpose * N = L.transpose := by
    have := congrArg Matrix.transpose NL
    rwa [transpose_mul, Nt] at this
  have l1 : ∀ X : M16, A * (R.transpose * (L.transpose * (G * X))) = N * X := fun X => by
    rw [← Matrix.mul_assoc R.transpose, hR', ← Matrix.mul_assoc A, AN, ← Matrix.mul_assoc, AG]
  have l2 : G * (L * (R * A)) = N := by rw [← Matrix.mul_assoc L, hR, NA, GA]
  have l3 : ∀ X : M16, N * (L * X) = L * X := fun X => by rw [← Matrix.mul_assoc, NL]
  have k := congrArg (fun M => A * (R.transpose * (M * (R * A)))) c
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, l1, l2, l3, LN] at k
  rw [hR', AN] at k
  simpa only [Matrix.mul_assoc] using k

/-- The bilinear data with two eigenvalues. -/
private structure Dat (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (a b : ℝ) (p q : ℕ) (P Q : V16 → M16) : Prop where
  ha : a < 0
  hb : 0 < b
  pq : p + q = 8
  hp3 : 3 ≤ p
  hq3 : 3 ≤ q
  hs : ∀ u v, T u v = T v u
  ht : ∀ u v, (T u v).transpose = T u v
  hp : ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v
  h : ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → (P u).transpose = P u ∧ (Q u).transpose = Q u ∧ P u * P u = P u ∧
      Q u * Q u = Q u ∧ P u * Q u = 0 ∧ Q u * P u = 0 ∧ (P u).trace = (p : ℝ) ∧ (Q u).trace = (q : ℝ) ∧
      T u u = a • P u + b • Q u ∧ (T u u).mulVec u = 0

namespace Dat
variable {T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16} {a b : ℝ} {p q : ℕ} {P Q : V16 → M16} (D : Dat T a b p q P Q)
include D

lemma two {u : V16} (hu : u ⬝ᵥ u = 1) : Two a b (T u u) (P u) (Q u) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -, h9, -⟩ := D.h u hu
  exact ⟨h1, h2, h3, h4, h5, h6, h9⟩

lemma rP {u : V16} (hu : u ⬝ᵥ u = 1) : (P u).rank = p := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := D.h u hu
  have := rank_proj h1 h3
  rw [h7] at this; exact_mod_cast this

lemma rQ {u : V16} (hu : u ⬝ᵥ u = 1) : (Q u).rank = q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := D.h u hu
  have := rank_proj h2 h4
  rw [h8] at this; exact_mod_cast this

omit D in
lemma hTs (r : ℝ) (v : V16) : T (r • v) (r • v) = (r * r) • T v v := by
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul]

omit D in
lemma hnn (r : ℝ) {v : V16} (hv : v ⬝ᵥ v = 1) : (r • v) ⬝ᵥ (r • v) = r * r := by
  rw [smul_dotProduct, dotProduct_smul, hv, smul_eq_mul, smul_eq_mul, mul_one]

lemma hr : ∀ u, u ≠ 0 → (T u u).rank = 8 := by
  intro u hu
  obtain ⟨r, v, hr0, hv, rfl⟩ := normalize hu
  rw [hTs, rank_smul' _ (mul_ne_zero hr0 hr0), (D.two hv).rank D.ha.ne D.hb.ne', D.rP hv, D.rQ hv, D.pq]

lemma hcub : ∀ w, T w w * (T w w * T w w) = ((a + b) * (w ⬝ᵥ w)) • (T w w * T w w) - ((a * b) * (w ⬝ᵥ w) ^ 2) • T w w := by
  intro w
  by_cases hw : w = 0
  · subst hw
    simp
  obtain ⟨r, v, hr0, hv, rfl⟩ := normalize hw
  rw [hTs, hnn r hv]
  simp only [Matrix.smul_mul, Matrix.mul_smul, (D.two hv).cube]
  module

lemma self0 (v : V16) : T v v *ᵥ v = 0 := by
  by_cases hw : v = 0
  · subst hw; simp
  obtain ⟨r, v, hr0, hv, rfl⟩ := normalize hw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := D.h v hv
  rw [hTs, smul_mulVec, mulVec_smul, h10, smul_zero, smul_zero]

/-- The polarized kernel identity. -/
lemma bianchi (u y : V16) : (2 : ℝ) • (T u y *ᵥ u) = -(T u u *ᵥ y) := by
  have e1 := D.self0 (u + (1 : ℝ) • y)
  have e2 := D.self0 (u + (-1 : ℝ) • y)
  rw [pencil_expand T D.hs] at e1 e2
  simp only [add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, D.self0 u, D.self0 y] at e1 e2
  linear_combination (norm := module) (1 / 2 : ℝ) • e1 - (1 / 2 : ℝ) • e2

omit D in
variable (T) in
/-- The derivative of the Jacobi operator applied to a kernel vector. -/
private def Lm (u : V16) : V16 →ₗ[ℝ] M16 where
  toFun w := Matrix.of fun i j => 2 * (T u (Pi.single j 1) *ᵥ w) i
  map_add' w w' := by ext i j; simp only [of_apply, mulVec_add, Pi.add_apply, Matrix.add_apply]; ring
  map_smul' r w := by ext i j; simp only [of_apply, mulVec_smul, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

omit D in
lemma Lspec (u w y : V16) : Lm T u w *ᵥ y = (2 : ℝ) • (T u y *ᵥ w) := by
  have e : T u y = ∑ i, y i • T u (Pi.single i 1) := by
    have : y = ∑ j, y j • (Pi.single j 1 : V16) := by funext a; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [this]
    simp only [map_sum, map_smul]
  rw [e]
  ext i
  simp only [sum_mulVec, Finset.sum_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  simp only [Lm, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct, of_apply]
  exact Finset.sum_congr rfl fun j _ => by ring

variable {u : V16} (hu : u ⬝ᵥ u = 1)
include hu

lemma u0 : u ≠ 0 := by rintro rfl; simp at hu

lemma NA : (P u + Q u) * T u u = T u u := by
  have t := D.two hu
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, t.i1, t.i2, t.o12, t.o21, smul_zero, add_zero, zero_add]

lemma AN : T u u * (P u + Q u) = T u u := by
  have t := D.two hu
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, t.i1, t.i2, t.o12, t.o21, smul_zero, add_zero, zero_add]

lemma AG : T u u * (a⁻¹ • P u + b⁻¹ • Q u) = P u + Q u := by
  have t := D.two hu
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, t.i1, t.i2, t.o12, t.o21, smul_zero, add_zero, zero_add,
    smul_smul, mul_inv_cancel₀ D.ha.ne, mul_inv_cancel₀ D.hb.ne', inv_mul_cancel₀ D.ha.ne, inv_mul_cancel₀ D.hb.ne', one_smul]

lemma GA : (a⁻¹ • P u + b⁻¹ • Q u) * T u u = P u + Q u := by
  have t := D.two hu
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, t.i1, t.i2, t.o12, t.o21, smul_zero, add_zero, zero_add,
    smul_smul, mul_inv_cancel₀ D.ha.ne, mul_inv_cancel₀ D.hb.ne', inv_mul_cancel₀ D.ha.ne, inv_mul_cancel₀ D.hb.ne', one_smul]

lemma Nt : (P u + Q u).transpose = P u + Q u := by
  rw [transpose_add, (D.two hu).s1, (D.two hu).s2]

lemma NN : (P u + Q u) * (P u + Q u) = P u + Q u := by
  have t := D.two hu
  simp only [Matrix.add_mul, Matrix.mul_add, t.i1, t.i2, t.o12, t.o21, add_zero, zero_add]

variable {w : V16} (hw : T u u *ᵥ w = 0)
include hw

lemma NL : (P u + Q u) * Lm T u w = Lm T u w := by
  refine mext fun y => ?_
  obtain ⟨x, hx⟩ := first_order T D.hs 8 D.hr (D.u0 hu) hw y
  rw [← mulVec_mulVec, Lspec, ← hx, mulVec_smul, mulVec_mulVec, D.NA hu]

lemma TL : T w w = (Lm T u w).transpose * (a⁻¹ • P u + b⁻¹ • Q u) * Lm T u w := by
  obtain ⟨G, hG⟩ : ∃ G, G = a⁻¹ • P u + b⁻¹ • Q u := ⟨_, rfl⟩
  have Gt : G.transpose = G := by rw [hG, transpose_add, transpose_smul, transpose_smul, (D.two hu).s1, (D.two hu).s2]
  rw [← hG]
  refine eq_of_quad (D.ht w w) (by simp only [transpose_mul, transpose_transpose, Gt, Matrix.mul_assoc]) fun y => ?_
  obtain ⟨x, hx⟩ := first_order T D.hs 8 D.hr (D.u0 hu) hw y
  obtain ⟨z, hz⟩ := second_order T D.hs 8 D.hr (D.u0 hu) hw y (z := (2 : ℝ) • x) (by rw [mulVec_smul, hx])
  have h1 := congrArg (fun v => v ⬝ᵥ w) hz
  simp only [sub_dotProduct, smul_dotProduct, mulVec_smul] at h1
  rw [sym_dot (D.ht u u), hw, dotProduct_zero, sym_dot (D.ht u y), ← hx] at h1
  have h2 : ((Lm T u w).transpose * G * Lm T u w) *ᵥ y ⬝ᵥ y = 4 * (x ⬝ᵥ T u u *ᵥ x) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec, Lspec, ← hx, mulVec_smul, mulVec_mulVec, hG, D.GA hu,
      smul_dotProduct, dotProduct_smul, sym_dot (D.Nt hu), mulVec_mulVec, D.NA hu, smul_eq_mul, smul_eq_mul]
    ring
  rw [h2, D.hp]
  simp only [smul_eq_mul] at h1
  linarith

lemma Rinv (w0 : w ≠ 0) : ∃ R : M16, Lm T u w * R = P u + Q u := by
  have r1 : 8 ≤ (Lm T u w).rank := by
    rw [← D.hr w w0, D.TL hu hw]; exact Matrix.rank_mul_le_right _ _
  have r2 : (P u + Q u).rank ≤ 8 := by
    rw [← D.hr u (D.u0 hu), ← D.AG hu]; exact Matrix.rank_mul_le_left _ _
  have h1 : LinearMap.range (Lm T u w).mulVecLin ≤ LinearMap.range (P u + Q u).mulVecLin := by
    rintro _ ⟨v, rfl⟩
    exact ⟨Lm T u w *ᵥ v, by simp only [mulVecLin_apply]; rw [mulVec_mulVec, D.NL hu hw]⟩
  have h3 := Submodule.eq_of_le_of_finrank_le h1 (r2.trans r1)
  have h4 : ∀ j, ∃ r, Lm T u w *ᵥ r = (P u + Q u) *ᵥ (Pi.single j 1) := fun j => by
    have : (P u + Q u) *ᵥ (Pi.single j 1) ∈ LinearMap.range (Lm T u w).mulVecLin := by rw [h3]; exact ⟨_, rfl⟩
    obtain ⟨r, hr⟩ := this
    exact ⟨r, hr⟩
  choose r hr using h4
  refine ⟨Matrix.of fun i j => r j i, ?_⟩
  ext i j
  have := congrFun (hr j) i
  rw [mulVec_single_one] at this
  exact this

/-- The quadratic relation of the Gram matrix. -/
lemma gram : (Lm T u w * (Lm T u w).transpose) * (a⁻¹ • P u + b⁻¹ • Q u) * (Lm T u w * (Lm T u w).transpose) =
    ((a + b) * (w ⬝ᵥ w)) • (Lm T u w * (Lm T u w).transpose) - ((a * b) * (w ⬝ᵥ w) ^ 2) • T u u := by
  by_cases w0 : w = 0
  · subst w0; simp
  obtain ⟨R, hR⟩ := D.Rinv hu hw w0
  have c := D.hcub w
  rw [D.TL hu hw] at c
  exact gramA c (D.NL hu hw) (D.AG hu) (D.GA hu) (D.NA hu) (D.AN hu) (D.Nt hu) hR
end Dat
end k8
end

section
open Matrix OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B
section n1

/-- Extension of the bilinear operator to a commutative algebra. -/
private def TR (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (R : Type) [CommRing R] [Algebra ℝ R] :
    (Fin 16 → R) →ₗ[R] (Fin 16 → R) →ₗ[R] Matrix (Fin 16) (Fin 16) R :=
  LinearMap.mk₂ R (fun u v => Matrix.of fun l m => ∑ i, ∑ k, (u i * v k) * algebraMap ℝ R (T (Pi.single i 1) (Pi.single k 1) l m))
    (fun u u' v => by ext l m; simp only [of_apply, Matrix.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c u v => by ext l m; simp only [of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (fun u v v' => by ext l m; simp only [of_apply, Matrix.add_apply, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun c u v => by
      ext l m; simp only [of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring)

variable (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16)

lemma TRa (R : Type) [CommRing R] [Algebra ℝ R] (u v : Fin 16 → R) (l m) :
    TR T R u v l m = ∑ i, ∑ k, (u i * v k) * algebraMap ℝ R (T (Pi.single i 1) (Pi.single k 1) l m) := rfl

lemma TRn {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (u v : Fin 16 → R) (l m) :
    φ (TR T R u v l m) = TR T S (φ ∘ u) (φ ∘ v) l m := by
  simp only [TRa, map_sum, map_mul, AlgHom.commutes, Function.comp_apply]

lemma TRr (u v : V16) : TR T ℝ u v = T u v := by
  ext l m
  have e : ∀ y : V16, y = ∑ j, y j • (Pi.single j 1 : V16) := fun y => by funext a; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [e u, e v]
  simp only [TRa, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring

/-- A polynomial identity extends from the reals to the complex numbers. -/
lemma trans {ι : Type} (f : ∀ (R : Type) [CommRing R] [Algebra ℝ R], (ι → R) → R)
    (nat : ∀ (R S : Type) [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (x : ι → R), φ (f R x) = f S (φ ∘ x))
    (h : ∀ x : ι → ℝ, f ℝ x = 0) (z : ι → ℂ) : f ℂ z = 0 := by
  have h0 : f (MvPolynomial ι ℝ) MvPolynomial.X = 0 := by
    refine MvPolynomial.funext fun x => ?_
    have := nat (MvPolynomial ι ℝ) ℝ (MvPolynomial.aeval x) MvPolynomial.X
    rw [show (MvPolynomial.aeval x : MvPolynomial ι ℝ →ₐ[ℝ] ℝ) ∘ MvPolynomial.X = x from funext fun i => MvPolynomial.aeval_X x i, h] at this
    rw [map_zero]; exact this
  have := nat (MvPolynomial ι ℝ) ℂ (MvPolynomial.aeval z) MvPolynomial.X
  rw [show (MvPolynomial.aeval z : MvPolynomial ι ℝ →ₐ[ℝ] ℂ) ∘ MvPolynomial.X = z from funext fun i => MvPolynomial.aeval_X z i, h0, map_zero] at this
  exact this.symm

private abbrev VC := Fin 16 → ℂ
private abbrev MC := Matrix (Fin 16) (Fin 16) ℂ

/-- The complex extension with the facts that are used on the null cone. -/
private structure CD (TC : VC →ₗ[ℂ] VC →ₗ[ℂ] MC) (a b : ℂ) : Prop where
  a0 : a ≠ 0
  b0 : b ≠ 0
  hs : ∀ u v, TC u v = TC v u
  ht : ∀ u v, (TC u v).transpose = TC u v
  hp : ∀ u v x y, TC u v *ᵥ x ⬝ᵥ y = TC x y *ᵥ u ⬝ᵥ v
  cub : ∀ u, TC u u * (TC u u * TC u u) = ((a + b) * (u ⬝ᵥ u)) • (TC u u * TC u u) - ((a * b) * (u ⬝ᵥ u) ^ 2) • TC u u
  rk : ∀ u, (TC u u).rank ≤ 8
  rg : ∀ u w, u ⬝ᵥ u = 1 → w ⬝ᵥ w = 0 → TC u u *ᵥ w = 0 → TC w w * TC w w = 0
  ea : ∀ u, u ⬝ᵥ u = 1 → 11 ≤ (TC u u - a • 1).rank
  eb : ∀ u, u ⬝ᵥ u = 1 → 11 ≤ (TC u u - b • 1).rank

lemma minor9 (N : MC) (h : 9 ≤ N.rank) :
    ∃ (L : Matrix (Fin 9) (Fin 16) ℂ) (Q : Matrix (Fin 16) (Fin 9) ℂ), (L * N * Q).det ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := ℂ) (M := LinearMap.range N.mulVecLin) h
  choose r hr using fun i => (f i).2
  let Q : Matrix (Fin 16) (Fin 9) ℂ := Matrix.of fun j i => r i j
  have hc : (N * Q).col = fun i => ((f i : LinearMap.range N.mulVecLin) : Fin 16 → ℂ) := by
    ext i a
    rw [← hr i]; rfl
  have li : LinearIndependent ℂ (N * Q).col := by
    rw [hc]
    exact hf.map' (LinearMap.range N.mulVecLin).subtype (Submodule.ker_subtype _)
  have inj : Function.Injective (N * Q).mulVecLin := Matrix.mulVec_injective_iff.2 li
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (N * Q).mulVecLin (LinearMap.ker_eq_bot.2 inj)
  refine ⟨LinearMap.toMatrix' g, Q, ?_⟩
  have : LinearMap.toMatrix' g * N * Q = 1 := by
    rw [Matrix.mul_assoc]
    have := congrArg LinearMap.toMatrix' hg
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] at this
    rw [← this]; congr 1
    exact (LinearMap.toMatrix'_toLin' (N * Q)).symm
  rw [this, det_one]; exact one_ne_zero

/-- The rank of an idempotent complex matrix is its trace. -/
lemma rk_idem {E : MC} (h : E * E = E) {p : ℕ} (ht : E.trace = (p : ℂ)) : E.rank = p := by
  have hi : IsIdempotentElem (Matrix.toLin' E) := by
    show Matrix.toLin' E * Matrix.toLin' E = _
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  have := (LinearMap.IsIdempotentElem.isProj_range _ hi).trace
  rw [Matrix.trace_toLin'_eq, ht] at this
  exact_mod_cast this.symm

/-- Lower bound of the rank after a shift by an eigenvalue. -/
lemma shift_rank {A : MC} {a b : ℂ} (a0 : a ≠ 0) (ab : a - b ≠ 0) (hc : A * (A * A) = (a + b) • (A * A) - (a * b) • A) {p : ℕ} (hp : p ≤ 5)
    (ht : ((a * (a - b))⁻¹ • (A * A - b • A)).trace = (p : ℂ)) : 11 ≤ (A - a • 1).rank := by
  obtain ⟨E, hE⟩ : ∃ E, E = (a * (a - b))⁻¹ • (A * A - b • A) := ⟨_, rfl⟩
  have h4 : A * (A * (A * A)) = (a + b) • ((a + b) • (A * A) - (a * b) • A) - (a * b) • (A * A) := by
    rw [hc, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, hc]
  have hi : E * E = E := by
    rw [hE]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, h4, hc]
    match_scalars <;> field_simp <;> ring
  rw [← hE] at ht
  have r1 := rk_idem hi ht
  have k : (1 : MC) - E = (A - a • 1) * ((-(a * (a - b))⁻¹) • A + (b / (a * (a - b)) - (a - b)⁻¹) • 1) := by
    rw [hE]
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    match_scalars <;> field_simp <;> ring
  have r2 : (1 : MC).rank ≤ ((1 : MC) - E).rank + E.rank := by
    conv_lhs => rw [show (1 : MC) = (1 - E) + E by abel]
    rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [Matrix.rank_one, Fintype.card_fin, r1, k] at r2
  have := Matrix.rank_mul_le_left (A - a • 1) ((-(a * (a - b))⁻¹) • A + (b / (a * (a - b)) - (a - b)⁻¹) • 1)
  omega
end n1
end

section
open Matrix OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B Topology Filter
section n2
/-- Limits of values stay in the range of the limit matrix when the rank does not jump up. -/
lemma lim_rangeC {n p : ℕ} (A : ℝ → Matrix (Fin n) (Fin p) ℂ) (y : ℝ → Fin n → ℂ)
    (hA : Continuous A) (hy : Continuous y)
    (hr : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (A t).rank ≤ (A 0).rank)
    (hx : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∃ x, (A t).mulVec x = y t) : ∃ x, (A 0).mulVec x = y 0 := by
  by_contra hno
  let b := Module.finBasisOfFinrankEq ℂ (LinearMap.range (A 0).mulVecLin) (rfl : _ = (A 0).rank)
  choose c hc using fun i => LinearMap.mem_range.1 (b i).2
  let f : ℝ → Fin ((A 0).rank + 1) → (Fin n → ℂ) :=
    fun t => Fin.cons (y t) (fun i => (A t).mulVec (c i))
  have hf : Continuous f := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [f] using hy
    · simpa [f] using hA.matrix_mulVec continuous_const
  have h0 : LinearIndependent ℂ (f 0) := by
    have hb : (fun i => (A 0).mulVec (c i)) = fun i => ((b i : _) : Fin n → ℂ) := by
      funext i
      exact hc i
    refine linearIndependent_finCons.2 ⟨?_, ?_⟩
    · rw [hb]
      exact b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
    · intro hm
      have : Submodule.span ℂ (Set.range fun i => (A 0).mulVec (c i)) ≤
          LinearMap.range (A 0).mulVecLin := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨c i, rfl⟩
      obtain ⟨x, hx⟩ := this hm
      exact hno ⟨x, hx⟩
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), LinearIndependent ℂ (f t) :=
    (hf.continuousAt.eventually (isOpen_setOfPred_linearIndependent.mem_nhds h0)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t, h1, h2, x, h3⟩ := (hev.and (hr.and hx)).exists
  have h4 : Submodule.span ℂ (Set.range (f t)) ≤ LinearMap.range (A t).mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨x, h3⟩
    · exact ⟨c i, rfl⟩
  have h5 := Submodule.finrank_mono h4
  rw [finrank_span_eq_card h1, Fintype.card_fin] at h5
  have : (A t).rank = Module.finrank ℂ (LinearMap.range (A t).mulVecLin) := rfl
  omega

/-- The rank is lower semicontinuous. -/
lemma rank_lowerC {n p : ℕ} (A : ℝ → Matrix (Fin n) (Fin p) ℂ) (hA : Continuous A) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (A 0).rank ≤ (A t).rank := by
  let b := Module.finBasisOfFinrankEq ℂ (LinearMap.range (A 0).mulVecLin) (rfl : _ = (A 0).rank)
  choose c hc using fun i => LinearMap.mem_range.1 (b i).2
  let f : ℝ → Fin (A 0).rank → (Fin n → ℂ) := fun t i => (A t).mulVec (c i)
  have hf : Continuous f := continuous_pi fun i => hA.matrix_mulVec continuous_const
  have h0 : LinearIndependent ℂ (f 0) := by
    have hb : f 0 = fun i => ((b i : _) : Fin n → ℂ) := by
      funext i
      exact hc i
    rw [hb]
    exact b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  filter_upwards [hf.continuousAt.eventually (isOpen_setOfPred_linearIndependent.mem_nhds h0)]
    with t h1
  have h4 : Submodule.span ℂ (Set.range (f t)) ≤ LinearMap.range (A t).mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨c i, rfl⟩
  have h5 := Submodule.finrank_mono h4
  have h1' : LinearIndependent ℂ (f t) := h1
  rw [finrank_span_eq_card h1', Fintype.card_fin] at h5
  exact h5

private abbrev WC := Fin 16 → ℂ
private abbrev NC := Matrix (Fin 16) (Fin 16) ℂ

lemma sdC {A : NC} (hA : A.transpose = A) (x y : WC) : A *ᵥ x ⬝ᵥ y = x ⬝ᵥ A *ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA]

lemma rn (A : NC) : A.rank + Module.finrank ℂ (LinearMap.ker A.mulVecLin) = 16 := by
  have := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rwa [Module.finrank_fin_fun] at this

/-- An isotropic kernel of dimension at least eight makes the square zero. -/
lemma iso_sq {A : NC} (hA : A.transpose = A) (hr : A.rank ≤ 8) (h : ∀ x, A *ᵥ x = 0 → x ⬝ᵥ x = 0) : A * A = 0 := by
  have h2 : ∀ x y, A *ᵥ x = 0 → A *ᵥ y = 0 → x ⬝ᵥ y = 0 := fun x y hx hy => by
    have := h (x + y) (by rw [mulVec_add, hx, hy, add_zero])
    rw [add_dotProduct, dotProduct_add, dotProduct_add, h x hx, h y hy, dotProduct_comm y x] at this
    linear_combination (1 / 2 : ℂ) * this
  obtain ⟨N, hN⟩ : ∃ N : NC, LinearMap.range N.mulVecLin = LinearMap.ker A.mulVecLin := by
    obtain ⟨f, hf⟩ := (LinearMap.ker A.mulVecLin).exists_isCompl
    refine ⟨LinearMap.toMatrix' ((LinearMap.ker A.mulVecLin).subtype ∘ₗ Submodule.linearProjOfIsCompl _ f hf), ?_⟩
    rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
    refine le_antisymm ?_ fun v hv => ⟨v, ?_⟩
    · rintro _ ⟨x, rfl⟩; exact Subtype.property _
    · have := Submodule.linearProjOfIsCompl_apply_left hf ⟨v, hv⟩
      simp only [LinearMap.comp_apply, Submodule.subtype_apply]
      exact congrArg Subtype.val this
  have rN : N.rank = Module.finrank ℂ (LinearMap.ker A.mulVecLin) := by rw [← hN]; rfl
  have r1 := rn A
  have r2 := rn N.transpose
  rw [Matrix.rank_transpose] at r2
  have ker : ∀ v, A *ᵥ (N *ᵥ v) = 0 := fun v => by
    have : N *ᵥ v ∈ LinearMap.ker A.mulVecLin := by rw [← hN]; exact ⟨v, rfl⟩
    exact this
  have o : ∀ z, (∀ v, N *ᵥ v ⬝ᵥ z = 0) → z ∈ LinearMap.ker N.transpose.mulVecLin := fun z hz => by
    show N.transpose *ᵥ z = 0
    refine dotProduct_eq_zero _ fun v => ?_
    rw [mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm]; exact hz v
  have i1 : LinearMap.range A.mulVecLin ≤ LinearMap.ker N.transpose.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    refine o _ fun v => ?_
    show N *ᵥ v ⬝ᵥ A *ᵥ x = 0
    rw [← sdC hA, ker, zero_dotProduct]
  have e1 := Submodule.eq_of_le_of_finrank_le i1 (by show _ ≤ A.rank; omega)
  have i2 : LinearMap.range N.mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rw [e1]
    rintro _ ⟨x, rfl⟩
    exact o _ fun v => h2 _ _ (ker v) (ker x)
  have e2 := Submodule.eq_of_le_of_finrank_le i2 (by show A.rank ≤ N.rank; omega)
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  rw [toLin'_apply, map_zero, LinearMap.zero_apply, ← mulVec_mulVec]
  have : A *ᵥ v ∈ LinearMap.ker A.mulVecLin := by rw [← hN, e2]; exact ⟨v, rfl⟩
  exact this

variable {TC : WC →ₗ[ℂ] WC →ₗ[ℂ] NC}

/-- The expansion of the Jacobi operator along a curve of degree two. -/
lemma cexp (hs : ∀ u v, TC u v = TC v u) (w y z : WC) (t : ℂ) : TC (w + t • y + (t * t) • z) (w + t • y + (t * t) • z) =
    TC w w + (2 * t) • TC w y + (t * t) • (TC y y + (2 : ℂ) • TC w z) + (2 * (t * t * t)) • TC y z + (t * t * t * t) • TC z z := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hs y w, hs z w, hs z y]
  module

/-- First and second order on the null cone at a vector of maximal rank. -/
lemma cone2 (hs : ∀ u v, TC u v = TC v u) (ht : ∀ u v, (TC u v).transpose = TC u v) (hp : ∀ u v x y, TC u v *ᵥ x ⬝ᵥ y = TC x y *ᵥ u ⬝ᵥ v)
    {w : WC} (hw : w ⬝ᵥ w = 0) (hmax : ∀ v, v ⬝ᵥ v = 0 → (TC v v).rank ≤ (TC w w).rank) {u : WC} (hu : TC w w *ᵥ u = 0) {y z : WC}
    (hwy : w ⬝ᵥ y = 0) (hyz : y ⬝ᵥ z = 0) (hzz : z ⬝ᵥ z = 0) (hq : y ⬝ᵥ y + 2 * (w ⬝ᵥ z) = 0) :
    ∃ x, TC w w *ᵥ x = (2 : ℂ) • (TC w y *ᵥ u) ∧ TC u u *ᵥ y ⬝ᵥ y + 2 * (TC u u *ᵥ w ⬝ᵥ z) = x ⬝ᵥ TC w w *ᵥ x := by
  let γ : ℝ → WC := fun t => w + (t : ℂ) • y + ((t : ℂ) * t) • z
  have g0 : ∀ t, γ t ⬝ᵥ γ t = 0 := fun t => by
    simp only [γ, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hw, hwy, hyz, hzz, dotProduct_comm y w, dotProduct_comm z w, dotProduct_comm z y,
      smul_eq_mul]
    linear_combination ((t : ℂ) * t) * hq
  have hc : Continuous fun t : ℝ => TC (γ t) (γ t) := by
    simp only [γ, cexp hs]
    fun_prop
  have A0 : TC (γ 0) (γ 0) = TC w w := by simp [γ]
  have rkk : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (TC (γ t) (γ t)).rank ≤ (TC (γ 0) (γ 0)).rank := Eventually.of_forall fun t => by rw [A0]; exact hmax _ (g0 t)
  have ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := eventually_mem_nhdsWithin
  obtain ⟨x, hx⟩ := lim_rangeC (fun t => TC (γ t) (γ t)) (fun t => (2 : ℂ) • (TC w y *ᵥ u) + (t : ℂ) • ((TC y y + (2 : ℂ) • TC w z) *ᵥ u) +
      (2 * ((t : ℂ) * t)) • (TC y z *ᵥ u) + ((t : ℂ) * t * t) • (TC z z *ᵥ u)) hc (by fun_prop) rkk (by
    filter_upwards [ev] with t ht0
    have t0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht0
    refine ⟨(t : ℂ)⁻¹ • u, ?_⟩
    simp only [γ, cexp hs, mulVec_smul, add_mulVec, smul_mulVec, hu]
    match_scalars <;> field_simp)
  simp only [A0, Complex.ofReal_zero, zero_smul, mul_zero, zero_mul, add_zero] at hx
  obtain ⟨x', hx'⟩ := lim_rangeC (fun t => TC (γ t) (γ t)) (fun t => (TC y y + (2 : ℂ) • TC w z) *ᵥ u +
      (2 * (t : ℂ)) • (TC y z *ᵥ u) + ((t : ℂ) * t) • (TC z z *ᵥ u) - ((2 : ℂ) • (TC w y *ᵥ x) + (t : ℂ) • ((TC y y + (2 : ℂ) • TC w z) *ᵥ x) +
      (2 * ((t : ℂ) * t)) • (TC y z *ᵥ x) + ((t : ℂ) * t * t) • (TC z z *ᵥ x))) hc (by fun_prop) rkk (by
    filter_upwards [ev] with t ht0
    have t0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht0
    refine ⟨((t : ℂ)⁻¹ * (t : ℂ)⁻¹) • u - (t : ℂ)⁻¹ • x, ?_⟩
    simp only [γ, cexp hs, mulVec_sub, mulVec_smul, add_mulVec, smul_mulVec, hu, hx]
    match_scalars <;> field_simp <;> ring)
  simp only [A0, Complex.ofReal_zero, zero_smul, mul_zero, zero_mul, add_zero] at hx'
  refine ⟨x, hx, ?_⟩
  have k := congrArg (fun v => v ⬝ᵥ u) hx'
  simp only [sub_dotProduct, add_mulVec, add_dotProduct, smul_mulVec, smul_dotProduct, smul_eq_mul] at k
  rw [sdC (ht w w), hu, dotProduct_zero, hp y y, hp w z, sdC (ht w y) x u] at k
  have k2 : x ⬝ᵥ TC w w *ᵥ x = 2 * (x ⬝ᵥ TC w y *ᵥ u) := by rw [hx, dotProduct_smul, smul_eq_mul]
  rw [k2]
  linear_combination -k
end n2
end

section
open Matrix OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B
section n3
private abbrev R16 := MvPolynomial (Fin 16) ℝ
private noncomputable def q16 : R16 := ∑ i, MvPolynomial.X i * MvPolynomial.X i
private noncomputable def d15 : MvPolynomial (Fin 15) ℝ := ∑ i, MvPolynomial.X i * MvPolynomial.X i

/-- A real polynomial that vanishes at the complex null vectors is a multiple of the squared norm. -/
lemma null_dvd (p : R16) (h : ∀ z : Fin 16 → ℂ, z ⬝ᵥ z = 0 → MvPolynomial.aeval z p = 0) : ∃ c, p = q16 * c := by
  let e := MvPolynomial.finSuccEquiv ℝ 15
  let g : Polynomial (MvPolynomial (Fin 15) ℝ) := Polynomial.X ^ 2 + Polynomial.C d15
  have hg : g.Monic := Polynomial.monic_X_pow_add_C _ two_ne_zero
  have hq : e q16 = g := by
    simp only [q16, Fin.sum_univ_succ (n := 15), map_add, map_mul, map_sum, e, MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ, g, d15, sq]
  let ψ : (Fin 15 → ℝ) → Polynomial (MvPolynomial (Fin 15) ℝ) →+* ℂ := fun x =>
    Polynomial.eval₂RingHom (Complex.ofRealHom.comp (MvPolynomial.eval x)) (Complex.I * (Real.sqrt (x ⬝ᵥ x) : ℝ))
  have hψ : ∀ x r, ψ x (e r) = MvPolynomial.aeval (Fin.cons (Complex.I * (Real.sqrt (x ⬝ᵥ x) : ℝ)) fun i => (x i : ℂ) : Fin 16 → ℂ) r := by
    intro x r
    have : (ψ x).comp e.toAlgHom.toRingHom = (MvPolynomial.aeval (R := ℝ) (Fin.cons (Complex.I * (Real.sqrt (x ⬝ᵥ x) : ℝ)) fun i => (x i : ℂ) : Fin 16 → ℂ)).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
      · have h1 : e (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := e.commutes r
        change ψ x (e (MvPolynomial.C r)) = MvPolynomial.aeval _ (MvPolynomial.C r)
        rw [h1]
        simp [ψ, MvPolynomial.algHom_C]
      · refine Fin.cases ?_ (fun i => ?_) i
        · simp [ψ, e, MvPolynomial.finSuccEquiv_X_zero]
        · simp [ψ, e, MvPolynomial.finSuccEquiv_X_succ]
    exact DFunLike.congr_fun this r
  have nul : ∀ x : Fin 15 → ℝ, (Fin.cons (Complex.I * (Real.sqrt (x ⬝ᵥ x) : ℝ)) fun i => (x i : ℂ) : Fin 16 → ℂ) ⬝ᵥ
      (Fin.cons (Complex.I * (Real.sqrt (x ⬝ᵥ x) : ℝ)) fun i => (x i : ℂ) : Fin 16 → ℂ) = 0 := by
    intro x
    have hs : Real.sqrt (x ⬝ᵥ x) * Real.sqrt (x ⬝ᵥ x) = x ⬝ᵥ x := Real.mul_self_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    have hs' : ((Real.sqrt (x ⬝ᵥ x) : ℝ) : ℂ) * (Real.sqrt (x ⬝ᵥ x) : ℝ) = ∑ i, (x i : ℂ) * x i := by
      rw [← Complex.ofReal_mul, hs]; simp [dotProduct]
    rw [dotProduct, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← hs']
    linear_combination ((Real.sqrt (x ⬝ᵥ x) : ℝ) : ℂ) * (Real.sqrt (x ⬝ᵥ x) : ℝ) * Complex.I_mul_I
  have hd := Polynomial.modByMonic_add_div (e p) g
  obtain ⟨r, hr⟩ : ∃ r, r = e p %ₘ g := ⟨_, rfl⟩
  rw [← hr] at hd
  have hdeg : r.natDegree < 2 := by
    rw [hr]
    have := Polynomial.natDegree_modByMonic_lt (e p) hg (by
      intro h1
      have := congrArg Polynomial.natDegree h1
      simp [g] at this)
    simpa [g] using this
  have hr0 : ∀ x, ψ x r = 0 := by
    intro x
    have h1 := congrArg (ψ x) hd
    rw [map_add, map_mul, hψ x p, h _ (nul x), ← hq, hψ] at h1
    have : MvPolynomial.aeval (Fin.cons (Complex.I * (Real.sqrt (x ⬝ᵥ x) : ℝ)) fun i => (x i : ℂ) : Fin 16 → ℂ) q16 = 0 := by
      rw [← nul x]; simp only [q16, map_sum, map_mul, MvPolynomial.aeval_X, dotProduct]
    rw [this, zero_mul, add_zero] at h1
    exact h1
  have hr1 : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
    conv_lhs => rw [Polynomial.as_sum_range' r 2 hdeg]
    simp [Finset.sum_range_succ, ← Polynomial.C_mul_X_pow_eq_monomial]
  have hr2 : ∀ x, MvPolynomial.eval x (r.coeff 0) = 0 ∧ MvPolynomial.eval x (r.coeff 1) * Real.sqrt (x ⬝ᵥ x) = 0 := by
    intro x
    have h1 := hr0 x
    rw [hr1] at h1
    simp only [ψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.comp_apply,
      Complex.ofRealHom_eq_coe] at h1
    have a1 := congrArg Complex.re h1
    have a2 := congrArg Complex.im h1
    simp at a1 a2
    refine ⟨a1, ?_⟩
    rcases a2 with a2 | a2
    · rw [a2, zero_mul]
    · rw [a2, mul_zero]
  have k0 : r.coeff 0 = 0 := MvPolynomial.funext fun x => by rw [(hr2 x).1, map_zero]
  have k1 : r.coeff 1 = 0 := by
    have : r.coeff 1 * d15 = 0 := MvPolynomial.funext fun x => by
      have nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have nm := Real.mul_self_sqrt nn
      have ed : MvPolynomial.eval x d15 = x ⬝ᵥ x := by simp [d15, dotProduct]
      rw [map_mul, map_zero, ed]
      linear_combination (-(MvPolynomial.eval x (r.coeff 1))) * nm + Real.sqrt (x ⬝ᵥ x) * (hr2 x).2
    refine (mul_eq_zero.1 this).resolve_right fun h0 => ?_
    have := congrArg (MvPolynomial.eval fun _ => (1 : ℝ)) h0
    simp [d15] at this
  rw [k0, k1, map_zero, zero_mul, add_zero] at hr1
  refine ⟨e.symm (e p /ₘ g), e.injective ?_⟩
  rw [map_mul, hq, AlgEquiv.apply_symm_apply]
  rw [hr1, zero_add] at hd
  exact hd.symm

/-- Exact division by the squared norm. -/
lemma quartic (p c : MvPolynomial (Fin 16) ℝ) (h : p = q16 * c)
    (h4 : ∀ (r : ℝ) u, MvPolynomial.eval (r • u) p = r ^ 4 * MvPolynomial.eval u p) :
    ∃ B : Fin 16 → Fin 16 → ℝ, ∀ u,
      MvPolynomial.eval u p = (u ⬝ᵥ u) * ∑ j, ∑ k, u j * u k * B j k := by
  have hq : ∀ u : Fin 16 → ℝ, MvPolynomial.eval u q16 = u ⬝ᵥ u := by
    intro u
    simp [q16, dotProduct]
  obtain ⟨B, hB⟩ := deg_two (MvPolynomial.homogeneousComponent 2 c)
    (MvPolynomial.homogeneousComponent_isHomogeneous 2 c)
  refine ⟨B, fun u => ?_⟩
  rw [h, map_mul, hq, ← hB]
  by_cases hu : u ⬝ᵥ u = 0
  · rw [hu, zero_mul, zero_mul]
  congr 1
  have hc : ∀ r : ℝ, r ≠ 0 → MvPolynomial.eval (r • u) c = r ^ 2 * MvPolynomial.eval u c := by
    intro r hr
    have h1 := h4 r u
    rw [h, map_mul, map_mul, hq, hq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hr hr) hu) ?_
    linear_combination h1
  let P : Polynomial ℝ := ∑ i ∈ Finset.range (c.totalDegree + 1),
    Polynomial.C (MvPolynomial.eval u (MvPolynomial.homogeneousComponent i c)) * Polynomial.X ^ i
  have hP : P = Polynomial.C (MvPolynomial.eval u c) * Polynomial.X ^ 2 := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.finite_singleton (0 : ℝ)).infinite_compl.mono fun r hr => ?_)
    have hr0 : r ≠ 0 := hr
    show P.eval r = _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      mul_comm, ← hc r hr0]
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent c]
    rw [map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
    exact (hom_eval (MvPolynomial.homogeneousComponent_isHomogeneous i c) r u).symm
  have h2 := congrArg (fun Q : Polynomial ℝ => Q.coeff 2) hP
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    if_true, mul_one] at h2
  rw [← h2]
  by_cases hd : 2 ∈ Finset.range (c.totalDegree + 1)
  · rw [Finset.sum_eq_single_of_mem 2 hd]
    · simp
    · intro i _ hi
      rw [if_neg (Ne.symm hi), mul_zero]
  · rw [Finset.sum_eq_zero, MvPolynomial.homogeneousComponent_eq_zero, map_zero]
    · simpa using hd
    · intro i hi
      rw [if_neg, mul_zero]
      rintro rfl
      exact hd hi

end n3
end

section
open Matrix OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B Topology Filter
open scoped ComplexOrder
section n4

/-- A vector orthogonal to a hyperbolic complement. -/
lemma dec {v w z : VC} (hw : w ⬝ᵥ w = 0) (hz : z ⬝ᵥ z = 0) (hd : w ⬝ᵥ z ≠ 0) (h : ∀ y, w ⬝ᵥ y = 0 → z ⬝ᵥ y = 0 → v ⬝ᵥ y = 0) (hv : v ⬝ᵥ w = 0) :
    v = ((v ⬝ᵥ z) / (w ⬝ᵥ z)) • w := by
  refine sub_eq_zero.1 (dotProduct_eq_zero _ fun y => ?_)
  have hzw : z ⬝ᵥ w = w ⬝ᵥ z := dotProduct_comm _ _
  have k := h (y - ((z ⬝ᵥ y) / (w ⬝ᵥ z)) • w - ((w ⬝ᵥ y) / (w ⬝ᵥ z)) • z)
    (by simp only [dotProduct_sub, dotProduct_smul, hw, smul_eq_mul]; field_simp; ring)
    (by simp only [dotProduct_sub, dotProduct_smul, hz, hzw, smul_eq_mul]; field_simp; ring)
  simp only [dotProduct_sub, dotProduct_smul, hv, smul_eq_mul, mul_zero, sub_zero] at k
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  linear_combination k

lemma two_ker (w z : VC) : 14 ≤ Module.finrank ℂ (LinearMap.ker (Matrix.of ![w, z]).mulVecLin) := by
  have := LinearMap.finrank_range_add_finrank_ker (Matrix.of ![w, z]).mulVecLin
  rw [Module.finrank_fin_fun] at this
  have h2 : (Matrix.of ![w, z]).rank ≤ 2 := Matrix.rank_le_height _
  have h3 : Module.finrank ℂ (LinearMap.range (Matrix.of ![w, z]).mulVecLin) = (Matrix.of ![w, z]).rank := rfl
  omega

lemma mem_two {w z y : VC} : y ∈ LinearMap.ker (Matrix.of ![w, z]).mulVecLin ↔ w ⬝ᵥ y = 0 ∧ z ⬝ᵥ y = 0 := by
  constructor
  · intro h
    have h' : (Matrix.of ![w, z]) *ᵥ y = 0 := h
    exact ⟨congrFun h' 0, congrFun h' 1⟩
  · rintro ⟨h1, h2⟩
    show (Matrix.of ![w, z]) *ᵥ y = 0
    ext i
    fin_cases i
    · exact h1
    · exact h2

namespace CD
variable {TC : VC →ₗ[ℂ] VC →ₗ[ℂ] MC} {a b : ℂ} (C : CD TC a b)
include C

/-- The eigenvalue of w under the operator at u cannot be a nonzero eigenvalue. -/
lemma nope {w u z : VC} (hw : w ⬝ᵥ w = 0) (hmax : ∀ v, v ⬝ᵥ v = 0 → (TC v v).rank ≤ (TC w w).rank) (hu1 : u ⬝ᵥ u = 1) (hu : TC w w *ᵥ u = 0)
    (hz : z ⬝ᵥ z = 0) (hd : w ⬝ᵥ z ≠ 0) {μ : ℂ} (m0 : μ ≠ 0) (m1 : 2 * μ - a - b ≠ 0) (m2 : μ * (a + b - μ) = a * b) (hμ : TC u u *ᵥ w = μ • w)
    (hr : 11 ≤ (TC u u - μ • 1).rank) : False := by
  let W := LinearMap.ker (Matrix.of ![w, z]).mulVecLin
  let M : VC →ₗ[ℂ] VC :=
    { toFun := fun y => (2 : ℂ) • (TC w y *ᵥ u)
      map_add' := fun y y' => by rw [map_add, add_mulVec, smul_add]
      map_smul' := fun c y => by rw [map_smul, smul_mulVec, smul_comm]; rfl }
  have hx : ∀ y ∈ W, ∃ x, TC w w *ᵥ x = M y ∧ TC u u *ᵥ y ⬝ᵥ y - μ * (y ⬝ᵥ y) = x ⬝ᵥ TC w w *ᵥ x := by
    intro y hy
    obtain ⟨y1, y2⟩ := mem_two.1 hy
    obtain ⟨x, h1, h2⟩ := cone2 C.hs C.ht C.hp hw hmax hu (y := y) (z := (-(y ⬝ᵥ y) / (2 * (w ⬝ᵥ z))) • z) y1
      (by rw [dotProduct_smul, dotProduct_comm y z, y2, smul_zero]) (by rw [dotProduct_smul, smul_dotProduct, hz, smul_zero, smul_zero])
      (by rw [dotProduct_smul, smul_eq_mul]; field_simp; ring)
    refine ⟨x, h1, ?_⟩
    rw [← h2, hμ, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; field_simp; ring
  let g : W →ₗ[ℂ] LinearMap.range (TC w w).mulVecLin := (M ∘ₗ W.subtype).codRestrict _ fun y => by
    obtain ⟨x, h1, -⟩ := hx y y.2
    exact ⟨x, h1⟩
  have d1 := LinearMap.finrank_range_add_finrank_ker g
  have d2 : Module.finrank ℂ (LinearMap.range g) ≤ (TC w w).rank := Submodule.finrank_le _
  have d3 := C.rk w
  have d4 : 14 ≤ Module.finrank ℂ W := two_ker w z
  have d5 : (LinearMap.ker g).map W.subtype ≤ LinearMap.ker (TC u u - μ • 1).mulVecLin := by
    rintro _ ⟨⟨y, hy⟩, hy0, rfl⟩
    have My : M y = 0 := congrArg Subtype.val (show g ⟨y, hy⟩ = 0 from hy0)
    show (TC u u - μ • 1) *ᵥ y = 0
    obtain ⟨x0, k1, k2⟩ := hx y hy
    rw [k1, My, dotProduct_zero] at k2
    obtain ⟨y1, y2⟩ := mem_two.1 hy
    have St : ∀ x y : VC, TC u u *ᵥ x ⬝ᵥ y = x ⬝ᵥ TC u u *ᵥ y := sdC (C.ht u u)
    have o : ∀ y', w ⬝ᵥ y' = 0 → z ⬝ᵥ y' = 0 → ((TC u u - μ • 1) *ᵥ y) ⬝ᵥ y' = 0 := by
      intro y' h1 h2
      have hy' : y' ∈ W := mem_two.2 ⟨h1, h2⟩
      obtain ⟨x1, l1, l2⟩ := hx y' hy'
      obtain ⟨x2, l3, l4⟩ := hx (y + y') (W.add_mem hy hy')
      have e : TC w w *ᵥ x2 = TC w w *ᵥ x1 := by rw [l3, map_add, My, zero_add, l1]
      have e2 : x2 ⬝ᵥ TC w w *ᵥ x2 = x1 ⬝ᵥ TC w w *ᵥ x1 := by
        rw [e, ← sdC (C.ht w w), e, dotProduct_comm]
      rw [e2, ← l2] at l4
      simp only [mulVec_add, add_dotProduct, dotProduct_add] at l4
      rw [show TC u u *ᵥ y' ⬝ᵥ y = TC u u *ᵥ y ⬝ᵥ y' by rw [St, dotProduct_comm], dotProduct_comm y' y] at l4
      simp only [sub_mulVec, smul_mulVec, one_mulVec, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      linear_combination (1 / 2 : ℂ) * l4 - (1 / 2 : ℂ) * k2
    obtain ⟨d, hd'⟩ : ∃ d, d = (TC u u - μ • 1) *ᵥ y := ⟨_, rfl⟩
    rw [← hd'] at o ⊢
    have dd : d = TC u u *ᵥ y - μ • y := by rw [hd', sub_mulVec, smul_mulVec, one_mulVec]
    have dw : d ⬝ᵥ w = 0 := by
      rw [dd, sub_dotProduct, St, hμ, dotProduct_smul, smul_dotProduct, sub_self]
    have e := dec hw hz hd o dw
    have Ad : TC u u *ᵥ d = μ • d := by rw [e, mulVec_smul, hμ, smul_comm]
    have cb := congrArg (fun Q => Q *ᵥ y) (C.cub u)
    simp only [hu1, mul_one, one_pow, sub_mulVec, smul_mulVec, ← mulVec_mulVec] at cb
    have a1 : TC u u *ᵥ y = d + μ • y := by rw [dd]; abel
    simp only [a1, mulVec_add, mulVec_smul, Ad] at cb
    have : (μ * (2 * μ - a - b)) • d = 0 := by
      have m2' := congrArg (fun c => c • d) m2
      have m3 := congrArg (fun c => (c * μ) • y) m2
      linear_combination (norm := module) cb + m2' + m3
    exact (smul_eq_zero.1 this).resolve_left (mul_ne_zero m0 m1)
  have d6 := Submodule.finrank_mono d5
  rw [Submodule.finrank_map_subtype_eq] at d6
  have d7 := rn (TC u u - μ • 1)
  omega

lemma max_case (hab : a ≠ b) {w : VC} (hw : w ⬝ᵥ w = 0) (hmax : ∀ v, v ⬝ᵥ v = 0 → (TC v v).rank ≤ (TC w w).rank) : TC w w * TC w w = 0 := by
  by_cases hiso : ∀ x, TC w w *ᵥ x = 0 → x ⬝ᵥ x = 0
  · exact iso_sq (C.ht w w) (C.rk w) hiso
  push Not at hiso
  obtain ⟨x, hx, hxx⟩ := hiso
  by_cases w0 : w = 0
  · subst w0; simp
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (x ⬝ᵥ x) (n := 2) (by norm_num)
  have s0 : s ≠ 0 := by rintro rfl; exact hxx (by rw [← hs]; simp)
  obtain ⟨u, hu⟩ : ∃ u, u = s⁻¹ • x := ⟨_, rfl⟩
  have u1 : u ⬝ᵥ u = 1 := by
    rw [hu, smul_dotProduct, dotProduct_smul, ← hs, smul_eq_mul, smul_eq_mul]; field_simp
  have wu : TC w w *ᵥ u = 0 := by rw [hu, mulVec_smul, hx, smul_zero]
  obtain ⟨z, hz⟩ : ∃ z : VC, z = star w := ⟨_, rfl⟩
  have zz : z ⬝ᵥ z = 0 := by
    have := congrArg star hw
    rw [star_zero] at this
    rw [hz, ← this]; simp [dotProduct]
  have hd : w ⬝ᵥ z ≠ 0 := by
    rw [hz]; exact fun h => w0 (dotProduct_star_self_eq_zero.1 ((dotProduct_comm _ _).trans h))
  obtain ⟨v, hv⟩ : ∃ v, v = TC u u *ᵥ w := ⟨_, rfl⟩
  have e := dec (v := v) hw zz hd (fun y y1 y2 => by
      obtain ⟨x, h1, -⟩ := cone2 C.hs C.ht C.hp hw hmax wu (y := y) (z := (-(y ⬝ᵥ y) / (2 * (w ⬝ᵥ z))) • z) y1
        (by rw [dotProduct_smul, dotProduct_comm y z, y2, smul_zero]) (by rw [dotProduct_smul, smul_dotProduct, zz, smul_zero, smul_zero])
        (by rw [dotProduct_smul, smul_eq_mul]; field_simp; ring)
      have k := congrArg (fun q => q ⬝ᵥ u) h1
      simp only [smul_dotProduct, smul_eq_mul] at k
      rw [sdC (C.ht w w), wu, dotProduct_zero, C.hp w y u u] at k
      rw [hv]; linear_combination (-1 / 2 : ℂ) * k) (by rw [hv, C.hp u u w w, wu, zero_dotProduct])
  obtain ⟨l, hl⟩ : ∃ l, l = (v ⬝ᵥ z) / (w ⬝ᵥ z) := ⟨_, rfl⟩
  rw [← hl, hv] at e
  have cb := congrArg (fun Q => Q *ᵥ w) (C.cub u)
  simp only [u1, mul_one, one_pow, sub_mulVec, smul_mulVec, ← mulVec_mulVec, e, mulVec_smul] at cb
  have cb2 : (l * ((l - a) * (l - b))) • w = 0 := by linear_combination (norm := module) cb
  have ab : a - b ≠ 0 := sub_ne_zero.2 hab
  rcases mul_eq_zero.1 ((smul_eq_zero.1 cb2).resolve_right w0) with h | h
  · rw [h, zero_smul] at e
    exact C.rg u w u1 hw e
  exfalso
  rcases mul_eq_zero.1 h with h | h
  · rw [sub_eq_zero.1 h] at e
    exact C.nope hw hmax u1 wu zz hd C.a0 (fun h => ab (by linear_combination h)) (by ring) e (C.ea u u1)
  · rw [sub_eq_zero.1 h] at e
    exact C.nope hw hmax u1 wu zz hd C.b0 (fun h => ab (by linear_combination -h)) (by ring) e (C.eb u u1)

/-- The square of the operator vanishes on the null cone. -/
lemma null (hab : a ≠ b) (w0 : VC) (h0 : w0 ⬝ᵥ w0 = 0) : TC w0 w0 * TC w0 w0 = 0 := by
  obtain ⟨⟨w, hw⟩, -, hm⟩ := (measure fun v : {v : VC // v ⬝ᵥ v = 0} => 16 - (TC v v).rank).wf.has_min Set.univ ⟨⟨0, by simp⟩, trivial⟩
  have hmax : ∀ v, v ⬝ᵥ v = 0 → (TC v v).rank ≤ (TC w w).rank := fun v hv => by
    have h1 : ¬ (16 - (TC v v).rank < 16 - (TC w w).rank) := hm ⟨v, hv⟩ trivial
    have := C.rk v
    have := C.rk w
    omega
  obtain ⟨e, e1, e2, e3⟩ : ∃ e, w ⬝ᵥ e = 0 ∧ e ⬝ᵥ w0 = 0 ∧ e ⬝ᵥ e + 2 * (w ⬝ᵥ w0) = 0 := by
    by_cases hd : w ⬝ᵥ w0 = 0
    · exact ⟨0, by simp, by simp, by simp [hd]⟩
    obtain ⟨y, y1, y2, y3⟩ : ∃ y, w ⬝ᵥ y = 0 ∧ w0 ⬝ᵥ y = 0 ∧ y ⬝ᵥ y ≠ 0 := by
      by_contra hh
      push Not at hh
      obtain ⟨y, hy, yn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker (Matrix.of ![w, w0]).mulVecLin) (by
        intro h
        have := two_ker w w0
        rw [h, finrank_bot] at this; omega)
      obtain ⟨y1, y2⟩ := mem_two.1 hy
      have := dec (v := y) hw h0 hd (fun y' h1 h2 => by
        have k := hh (y + y') (by rw [dotProduct_add, y1, h1, add_zero]) (by rw [dotProduct_add, y2, h2, add_zero])
        rw [add_dotProduct, dotProduct_add, dotProduct_add, hh y y1 y2, hh y' h1 h2, dotProduct_comm y' y] at k
        linear_combination (1 / 2 : ℂ) * k) (by rw [dotProduct_comm]; exact y1)
      rw [dotProduct_comm y w0, y2, zero_div, zero_smul] at this
      exact yn this
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-(2 * (w ⬝ᵥ w0)) / (y ⬝ᵥ y)) (n := 2) (by norm_num)
    refine ⟨s • y, by rw [dotProduct_smul, y1, smul_zero], by rw [smul_dotProduct, dotProduct_comm, y2, smul_zero], ?_⟩
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, hs]; field_simp; ring
  let γ : ℝ → VC := fun t => w + (t : ℂ) • e + ((t : ℂ) * t) • w0
  have g0 : ∀ t, γ t ⬝ᵥ γ t = 0 := fun t => by
    simp only [γ, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hw, e1, e2, h0, dotProduct_comm e w, dotProduct_comm w0 w, dotProduct_comm w0 e,
      smul_eq_mul]
    linear_combination ((t : ℂ) * t) * e3
  have hc : Continuous fun t : ℝ => TC (γ t) (γ t) := by
    simp only [γ, cexp C.hs]
    fun_prop
  have ev := rank_lowerC (fun t => TC (γ t) (γ t)) hc
  have A0 : TC (γ 0) (γ 0) = TC w w := by simp [γ]
  have van : ∀ᶠ t in 𝓝 (0 : ℝ), TC (γ t) (γ t) * TC (γ t) (γ t) = 0 := by
    filter_upwards [ev] with t ht
    rw [A0] at ht
    exact C.max_case hab (g0 t) fun v hv => (hmax v hv).trans ht
  let p : Fin 16 → Fin 16 → Polynomial ℂ := fun i j => Polynomial.C (TC w w i j) + Polynomial.C (2 * TC w e i j) * Polynomial.X +
    Polynomial.C (TC e e i j + 2 * TC w w0 i j) * Polynomial.X ^ 2 + Polynomial.C (2 * TC e w0 i j) * Polynomial.X ^ 3 + Polynomial.C (TC w0 w0 i j) * Polynomial.X ^ 4
  have pe : ∀ (t : ℝ) i j, (p i j).eval (t : ℂ) = TC (γ t) (γ t) i j := fun t i j => by
    simp only [γ, cexp C.hs, p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have pd : ∀ i j, (p i j).natDegree ≤ 4 := fun i j => by simp only [p]; compute_degree
  have pc : ∀ i j, (p i j).coeff 4 = TC w0 w0 i j := fun i j => by
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  ext i j
  have z : ∑ l, p i l * p l j = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (((infinite_of_mem_nhds (0 : ℝ) van).image Complex.ofReal_injective.injOn).mono ?_)
    rintro _ ⟨t, ht, rfl⟩
    show Polynomial.eval _ _ = 0
    rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, pe]
    exact congrFun (congrFun ht i) j
  have := congrArg (fun q => Polynomial.coeff q (4 + 4)) z
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_mul_add_eq_of_natDegree_le (pd _ _) (pd _ _), pc, Polynomial.coeff_zero] at this
  exact this
end CD
end n4
end

section
open Matrix OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B
section n5
variable (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16)

/-- The kernel component of a vector. -/
private def wv (R : Type) [CommRing R] [Algebra ℝ R] (s r : ℝ) (u z : Fin 16 → R) : Fin 16 → R := fun i =>
  (TR T R u u *ᵥ (TR T R u u *ᵥ z)) i - algebraMap ℝ R s * (u ⬝ᵥ u) * (TR T R u u *ᵥ z) i + algebraMap ℝ R r * (u ⬝ᵥ u) ^ 2 * z i

lemma mvn {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (u v z : Fin 16 → R) :
    φ ∘ (TR T R u v *ᵥ z) = TR T S (φ ∘ u) (φ ∘ v) *ᵥ (φ ∘ z) := by
  ext i; simp only [Function.comp_apply, mulVec, dotProduct, map_sum, map_mul, TRn]

lemma dpn {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (u v : Fin 16 → R) :
    φ (u ⬝ᵥ v) = (φ ∘ u) ⬝ᵥ (φ ∘ v) := by
  simp only [dotProduct, map_sum, map_mul, Function.comp_apply]

lemma wvn {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (s r : ℝ) (u z : Fin 16 → R) :
    φ ∘ wv T R s r u z = wv T S s r (φ ∘ u) (φ ∘ z) := by
  ext i
  have h1 := congrFun (mvn T φ u u z) i
  have h2 := congrFun (mvn T φ u u (TR T R u u *ᵥ z)) i
  rw [show φ ∘ (TR T R u u *ᵥ z) = _ from mvn T φ u u z] at h2
  simp only [Function.comp_apply] at h1 h2
  simp only [Function.comp_apply, wv, map_add, map_sub, map_mul, map_pow, AlgHom.commutes, h1, h2, dpn]

variable {T} {a b : ℝ} {p q : ℕ} {P Q : V16 → M16} (D : Dat T a b p q P Q)
include D

lemma trA (u : V16) : (T u u).trace = (a * p + b * q) * (u ⬝ᵥ u) := by
  by_cases hw : u = 0
  · subst hw; simp
  obtain ⟨r, v, hr0, hv, rfl⟩ := normalize hw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := D.h v hv
  rw [Dat.hTs, Dat.hnn r hv, h9, trace_smul, trace_add, trace_smul, trace_smul, h7, h8]; simp only [smul_eq_mul]; ring

lemma trA2 (u : V16) : (T u u * T u u).trace = (a ^ 2 * p + b ^ 2 * q) * (u ⬝ᵥ u) ^ 2 := by
  by_cases hw : u = 0
  · subst hw; simp
  obtain ⟨r, v, hr0, hv, rfl⟩ := normalize hw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := D.h v hv
  rw [Dat.hTs, Dat.hnn r hv, Matrix.smul_mul, Matrix.mul_smul, (D.two hv).sq, trace_smul, trace_smul, trace_add, trace_smul, trace_smul, h7, h8]
  simp only [smul_eq_mul]; ring

lemma rgR (rig : ∀ u w y : V16, u ⬝ᵥ u = 1 → (T u u).mulVec w = 0 →
      (T w w).mulVec y ⬝ᵥ (T w w).mulVec y = 4 * (w ⬝ᵥ w) * ((T u y).mulVec w ⬝ᵥ (P u + Q u).mulVec ((T u y).mulVec w))) (u z y : V16) :
    (u ⬝ᵥ u) * ((T (wv T ℝ (a + b) (a * b) u z) (wv T ℝ (a + b) (a * b) u z) *ᵥ y) ⬝ᵥ (T (wv T ℝ (a + b) (a * b) u z) (wv T ℝ (a + b) (a * b) u z) *ᵥ y)) -
      4 * (wv T ℝ (a + b) (a * b) u z ⬝ᵥ wv T ℝ (a + b) (a * b) u z) * ((T u y *ᵥ wv T ℝ (a + b) (a * b) u z) ⬝ᵥ (T u y *ᵥ wv T ℝ (a + b) (a * b) u z)) = 0 := by
  obtain ⟨w, hw⟩ : ∃ w, w = wv T ℝ (a + b) (a * b) u z := ⟨_, rfl⟩
  have we : w = T u u *ᵥ (T u u *ᵥ z) - ((a + b) * (u ⬝ᵥ u)) • (T u u *ᵥ z) + (a * b * (u ⬝ᵥ u) ^ 2) • z := by
    rw [hw]; ext i
    simp only [wv, TRr, Algebra.algebraMap_self, RingHom.id_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [← hw]
  by_cases h0 : u = 0
  · have : w = 0 := by rw [we, h0]; simp
    rw [this, h0]; simp
  have kw : T u u *ᵥ w = 0 := by
    have cb := congrArg (fun M => M *ᵥ z) (D.hcub u)
    simp only [sub_mulVec, smul_mulVec, ← mulVec_mulVec] at cb
    rw [we, mulVec_add, mulVec_sub, mulVec_smul, mulVec_smul, cb]; module
  obtain ⟨r, v, hr0, hv, rfl⟩ := normalize h0
  have kv : T v v *ᵥ w = 0 := by
    rw [Dat.hTs, smul_mulVec] at kw
    exact (smul_eq_zero.1 kw).resolve_left (mul_ne_zero hr0 hr0)
  have nl : (P v + Q v) *ᵥ (T v y *ᵥ w) = T v y *ᵥ w := by
    have := congrArg (fun M => M *ᵥ y) (D.NL hv kv)
    simp only [← mulVec_mulVec, Dat.Lspec, mulVec_smul] at this
    exact smul_right_injective _ (two_ne_zero (α := ℝ)) this
  have k := rig v w y hv kv
  rw [nl] at k
  rw [k, Dat.hnn r hv, map_smul, LinearMap.smul_apply, smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

lemma mkCD (rig : ∀ u w y : V16, u ⬝ᵥ u = 1 → (T u u).mulVec w = 0 →
      (T w w).mulVec y ⬝ᵥ (T w w).mulVec y = 4 * (w ⬝ᵥ w) * ((T u y).mulVec w ⬝ᵥ (P u + Q u).mulVec ((T u y).mulVec w))) :
    CD (TR T ℂ) (a : ℂ) (b : ℂ) := by
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast D.ha.ne
  have hb : (b : ℂ) ≠ 0 := by exact_mod_cast D.hb.ne'
  have hab : (a : ℂ) - b ≠ 0 := by
    have : a - b ≠ 0 := by have := D.ha; have := D.hb; intro h; linarith
    exact_mod_cast this
  have ht : ∀ u v, (TR T ℂ u v).transpose = TR T ℂ u v := fun u v => by
    ext l m
    simp only [transpose_apply, TRa]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← congrFun (congrFun (D.ht (Pi.single i 1) (Pi.single k 1)) l) m, transpose_apply]
  have cub : ∀ u, TR T ℂ u u * (TR T ℂ u u * TR T ℂ u u) = (((a : ℂ) + b) * (u ⬝ᵥ u)) • (TR T ℂ u u * TR T ℂ u u) - (((a : ℂ) * b) * (u ⬝ᵥ u) ^ 2) • TR T ℂ u u := by
    intro u
    ext l m
    have := trans (ι := Fin 16) (fun R _ _ x => (TR T R x x * (TR T R x x * TR T R x x)) l m -
        ((algebraMap ℝ R (a + b) * (x ⬝ᵥ x)) * (TR T R x x * TR T R x x) l m - (algebraMap ℝ R (a * b) * (x ⬝ᵥ x) ^ 2) * TR T R x x l m))
      (fun R S _ _ _ _ φ x => by simp only [Matrix.mul_apply, map_sub, map_mul, map_sum, map_pow, TRn, dpn, AlgHom.commutes])
      (fun x => by
        have := congrFun (congrFun (D.hcub x) l) m
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
        simp only [TRr, Algebra.algebraMap_self, RingHom.id_apply]
        rw [this]; ring) u
    simp only [Complex.coe_algebraMap, Complex.ofReal_add, Complex.ofReal_mul] at this
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination this
  have t1 : ∀ u, (TR T ℂ u u).trace = ((a : ℂ) * p + b * q) * (u ⬝ᵥ u) := fun u => by
    have := trans (ι := Fin 16) (fun R _ _ x => (TR T R x x).trace - algebraMap ℝ R (a * p + b * q) * (x ⬝ᵥ x))
      (fun R S _ _ _ _ φ x => by simp only [Matrix.trace, Matrix.diag, map_sub, map_mul, map_sum, TRn, dpn, AlgHom.commutes])
      (fun x => by simp only [TRr, Algebra.algebraMap_self, RingHom.id_apply]; rw [trA D]; ring) u
    simp only [Complex.coe_algebraMap] at this
    push_cast at this
    linear_combination this
  have t2 : ∀ u, (TR T ℂ u u * TR T ℂ u u).trace = ((a : ℂ) ^ 2 * p + b ^ 2 * q) * (u ⬝ᵥ u) ^ 2 := fun u => by
    have := trans (ι := Fin 16) (fun R _ _ x => (TR T R x x * TR T R x x).trace - algebraMap ℝ R (a ^ 2 * p + b ^ 2 * q) * (x ⬝ᵥ x) ^ 2)
      (fun R S _ _ _ _ φ x => by simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, map_sub, map_mul, map_sum, map_pow, TRn, dpn, AlgHom.commutes])
      (fun x => by simp only [TRr, Algebra.algebraMap_self, RingHom.id_apply]; rw [trA2 D]; ring) u
    simp only [Complex.coe_algebraMap] at this
    push_cast at this
    linear_combination this
  have pq := D.pq
  have hp3 := D.hp3
  have hq3 := D.hq3
  refine ⟨ha, hb, fun u v => ?_, ht, fun u v x y => ?_, cub, fun u => ?_, fun u w hu hw hk => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · ext l m
    rw [TRa, TRa, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [D.hs (Pi.single k 1) (Pi.single i 1), mul_comm (u k)]
  · have := trans (ι := Fin 4 × Fin 16) (fun R _ _ x => (TR T R (fun i => x (0, i)) (fun i => x (1, i)) *ᵥ fun i => x (2, i)) ⬝ᵥ (fun i => x (3, i)) -
        (TR T R (fun i => x (2, i)) (fun i => x (3, i)) *ᵥ fun i => x (0, i)) ⬝ᵥ (fun i => x (1, i)))
      (fun R S _ _ _ _ φ x => by simp only [map_sub, dpn, mvn]; rfl)
      (fun x => by simp only [TRr]; rw [D.hp, sub_self]) (fun i => (![u, v, x, y] : Fin 4 → VC) i.1 i.2)
    exact sub_eq_zero.1 this
  · by_contra hh
    obtain ⟨L, K, hLK⟩ := minor9 (TR T ℂ u u) (by omega)
    apply hLK
    exact trans (ι := Fin 16 ⊕ ((Fin 9 × Fin 16) ⊕ (Fin 16 × Fin 9))) (fun R _ _ x =>
        ((Matrix.of fun i j => x (Sum.inr (Sum.inl (i, j)))) * TR T R (fun i => x (Sum.inl i)) (fun i => x (Sum.inl i)) *
          (Matrix.of fun i j => x (Sum.inr (Sum.inr (i, j)))) : Matrix (Fin 9) (Fin 9) R).det)
      (fun R S _ _ _ _ φ x => by
        rw [AlgHom.map_det]
        congr 1
        ext i j
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, TRn, of_apply]
        rfl)
      (fun x => by
        simp only [TRr]
        by_contra hd
        have h1 := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd))
        rw [Fintype.card_fin] at h1
        have h2 := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right (Matrix.of fun i j => x (Sum.inr (Sum.inl (i, j))) : Matrix (Fin 9) (Fin 16) ℝ)
          (T (fun i => x (Sum.inl i)) (fun i => x (Sum.inl i)))) |> (h1.symm.le.trans ·)
        by_cases h0 : (fun i => x (Sum.inl i) : V16) = 0
        · rw [h0] at h2; simp at h2
        · rw [D.hr _ h0] at h2; omega)
      (Sum.elim u (Sum.elim (fun i => L i.1 i.2) fun i => K i.1 i.2))
  · have ab0 : (a : ℂ) * b ≠ 0 := mul_ne_zero ha hb
    obtain ⟨z, hz⟩ : ∃ z, z = ((a : ℂ) * b)⁻¹ • w := ⟨_, rfl⟩
    have wz : wv T ℂ (a + b) (a * b) u z = w := by
      have : TR T ℂ u u *ᵥ z = 0 := by rw [hz, mulVec_smul, hk, smul_zero]
      ext i
      simp only [wv, this, mulVec_zero, Pi.zero_apply, hu, Complex.coe_algebraMap]
      rw [hz, Pi.smul_apply, smul_eq_mul]
      push_cast; field_simp; ring
    have k : ∀ y, (TR T ℂ w w *ᵥ y) ⬝ᵥ (TR T ℂ w w *ᵥ y) = 0 := by
      intro y
      have := trans (ι := Fin 3 × Fin 16) (fun R _ _ x => ((fun i => x (0, i)) ⬝ᵥ (fun i => x (0, i))) *
          ((TR T R (wv T R (a + b) (a * b) (fun i => x (0, i)) (fun i => x (1, i))) (wv T R (a + b) (a * b) (fun i => x (0, i)) (fun i => x (1, i))) *ᵥ (fun i => x (2, i))) ⬝ᵥ
           (TR T R (wv T R (a + b) (a * b) (fun i => x (0, i)) (fun i => x (1, i))) (wv T R (a + b) (a * b) (fun i => x (0, i)) (fun i => x (1, i))) *ᵥ (fun i => x (2, i)))) -
          4 * (wv T R (a + b) (a * b) (fun i => x (0, i)) (fun i => x (1, i)) ⬝ᵥ wv T R (a + b) (a * b) (fun i => x (0, i)) (fun i => x (1, i))) *
          ((TR T R (fun i => x (0, i)) (fun i => x (2, i)) *ᵥ wv T R (a + b) (a * b) (fun i => x (0, i)) (fun i => x (1, i))) ⬝ᵥ
           (TR T R (fun i => x (0, i)) (fun i => x (2, i)) *ᵥ wv T R (a + b) (a * b) (fun i => x (0, i)) (fun i => x (1, i)))))
        (fun R S _ _ _ _ φ x => by simp only [map_sub, map_mul, map_ofNat, dpn, mvn, wvn]; rfl)
        (fun x => by simp only [TRr]; exact rgR D rig _ _ _) (fun i => (![u, z, y] : Fin 3 → VC) i.1 i.2)
      have e0 : (fun i => (![u, z, y] : Fin 3 → VC) 0 i) = u := rfl
      have e1 : (fun i => (![u, z, y] : Fin 3 → VC) 1 i) = z := rfl
      have e2 : (fun i => (![u, z, y] : Fin 3 → VC) 2 i) = y := rfl
      simp only [e0, e1, e2, wz, hu, hw] at this
      linear_combination this
    have sq : ∀ y y', (TR T ℂ w w *ᵥ y) ⬝ᵥ (TR T ℂ w w *ᵥ y') = 0 := fun y y' => by
      have := k (y + y')
      rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, k y, k y', dotProduct_comm (TR T ℂ w w *ᵥ y')] at this
      linear_combination (1 / 2 : ℂ) * this
    refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
    rw [toLin'_apply, map_zero, LinearMap.zero_apply, ← mulVec_mulVec]
    refine dotProduct_eq_zero _ fun y' => ?_
    have := sq y y'
    rwa [dotProduct_mulVec, ← mulVec_transpose, ht] at this
  · refine shift_rank ha hab ?_ (p := p) (by omega) ?_
    · have := cub u; rw [hu] at this; simpa using this
    · rw [trace_smul, trace_sub, trace_smul, t1, t2, hu]; simp only [smul_eq_mul]; field_simp; ring
  · have hba : (b : ℂ) - a ≠ 0 := fun h => hab (by linear_combination -h)
    refine shift_rank hb hba (b := (a : ℂ)) ?_ (p := q) (by omega) ?_
    · have := cub u; rw [hu, add_comm (a : ℂ) b, mul_comm (a : ℂ) b] at this; simpa using this
    · rw [trace_smul, trace_sub, trace_smul, t1, t2, hu]; simp only [smul_eq_mul]; field_simp; ring
end n5
end

section
open Matrix OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B
section m1

/-- Three orthogonal projections. -/
private structure Tr (a b c : ℝ) (J P Q R : M16) : Prop where
  s1 : P.transpose = P
  s2 : Q.transpose = Q
  s3 : R.transpose = R
  i1 : P * P = P
  i2 : Q * Q = Q
  i3 : R * R = R
  o12 : P * Q = 0
  o21 : Q * P = 0
  o13 : P * R = 0
  o31 : R * P = 0
  o23 : Q * R = 0
  o32 : R * Q = 0
  hJ : J = a • P + b • Q + c • R

/-- The bilinear data with three eigenvalues; the negative one is a. -/
private structure D3 (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (a b c : ℝ) (p q r : ℕ) (P Q R : V16 → M16) : Prop where
  ha : a < 0
  hb : 0 < b
  hc : 0 < c
  bc : b ≠ c
  pq : p + q + r = 7
  hp5 : p ≤ 5
  qr : q + r ≤ 4
  hs : ∀ u v, T u v = T v u
  ht : ∀ u v, (T u v).transpose = T u v
  hp : ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v
  tr : ∀ u : V16, u ⬝ᵥ u = 1 → Tr a b c (T u u) (P u) (Q u) (R u)
  t1 : ∀ u : V16, u ⬝ᵥ u = 1 → (P u).trace = (p : ℝ)
  t2 : ∀ u : V16, u ⬝ᵥ u = 1 → (Q u).trace = (q : ℝ)
  t3 : ∀ u : V16, u ⬝ᵥ u = 1 → (R u).trace = (r : ℝ)
  k0 : ∀ u : V16, u ⬝ᵥ u = 1 → (T u u).mulVec u = 0

namespace Tr
variable {a b c : ℝ} {J P Q R : M16} (t : Tr a b c J P Q R)
include t

lemma NA : (P + Q + R) * J = J := by
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, t.i1, t.i2, t.i3, t.o12, t.o21, t.o13, t.o31, t.o23, t.o32, smul_zero, add_zero, zero_add]
lemma AN : J * (P + Q + R) = J := by
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, t.i1, t.i2, t.i3, t.o12, t.o21, t.o13, t.o31, t.o23, t.o32, smul_zero, add_zero, zero_add]
lemma AG (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : J * (a⁻¹ • P + b⁻¹ • Q + c⁻¹ • R) = P + Q + R := by
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, t.i1, t.i2, t.i3, t.o12, t.o21, t.o13, t.o31, t.o23, t.o32, smul_zero, add_zero, zero_add,
    smul_smul, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, mul_inv_cancel₀ hc, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb, inv_mul_cancel₀ hc, one_smul]
lemma GA (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : (a⁻¹ • P + b⁻¹ • Q + c⁻¹ • R) * J = P + Q + R := by
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, t.i1, t.i2, t.i3, t.o12, t.o21, t.o13, t.o31, t.o23, t.o32, smul_zero, add_zero, zero_add,
    smul_smul, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, mul_inv_cancel₀ hc, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb, inv_mul_cancel₀ hc, one_smul]
lemma Nt : (P + Q + R).transpose = P + Q + R := by rw [transpose_add, transpose_add, t.s1, t.s2, t.s3]
lemma NN : (P + Q + R) * (P + Q + R) = P + Q + R := by
  simp only [Matrix.add_mul, Matrix.mul_add, t.i1, t.i2, t.i3, t.o12, t.o21, t.o13, t.o31, t.o23, t.o32, add_zero, zero_add]
lemma PJ : P * J = a • P := by
  rw [t.hJ]; simp only [Matrix.mul_add, Matrix.mul_smul, t.i1, t.o12, t.o13, smul_zero, add_zero]
lemma JP : J * P = a • P := by
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.smul_mul, t.i1, t.o21, t.o31, smul_zero, add_zero]
/-- The spectral gap. -/
lemma gap : J * J - a • J = (b * (b - a)) • Q + (c * (c - a)) • R := by
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, t.i1, t.i2, t.i3, t.o12, t.o21, t.o13, t.o31, t.o23, t.o32, smul_zero, add_zero, zero_add]
  module
lemma cub : J * ((J - b • 1) * (J - c • 1)) = (a * (a - b) * (a - c)) • P := by
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, t.i1, t.i2, t.i3, t.o12, t.o21, t.o13, t.o31, t.o23, t.o32, smul_zero, add_zero, zero_add]
  module
omit t in
lemma sqf {X : M16} (h1 : X.transpose = X) (h2 : X * X = X) (z : V16) : X *ᵥ z ⬝ᵥ z = X *ᵥ z ⬝ᵥ X *ᵥ z := by
  conv_lhs => rw [← h2, ← mulVec_mulVec, sym_dot h1]
lemma split (z : V16) : J *ᵥ z ⬝ᵥ z = a * (P *ᵥ z ⬝ᵥ P *ᵥ z) + b * (Q *ᵥ z ⬝ᵥ Q *ᵥ z) + c * (R *ᵥ z ⬝ᵥ R *ᵥ z) := by
  rw [t.hJ]; simp only [add_mulVec, smul_mulVec, add_dotProduct, smul_dotProduct, smul_eq_mul, sqf t.s1 t.i1, sqf t.s2 t.i2, sqf t.s3 t.i3]
lemma rk (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) {n : ℕ} (hn : (P + Q + R).trace = n) : J.rank = n := by
  have h1 := rank_proj t.Nt t.NN
  rw [hn] at h1
  have h2 : (P + Q + R).rank = n := by exact_mod_cast h1
  refine le_antisymm ?_ ?_
  · rw [← h2]; conv_lhs => rw [← t.NA]
    exact Matrix.rank_mul_le_left _ _
  · rw [← h2, ← t.AG ha hb hc]; exact Matrix.rank_mul_le_left _ _
end Tr

namespace D3
variable {T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16} {a b c : ℝ} {p q r : ℕ} {P Q R : V16 → M16} (D : D3 T a b c p q r P Q R)
include D

lemma hr : ∀ u, u ≠ 0 → (T u u).rank = 7 := by
  intro u hu
  obtain ⟨s, v, hr0, hv, rfl⟩ := normalize hu
  rw [Dat.hTs, rank_smul' _ (mul_ne_zero hr0 hr0), (D.tr v hv).rk D.ha.ne D.hb.ne' D.hc.ne' (n := 7)]
  rw [trace_add, trace_add, D.t1 v hv, D.t2 v hv, D.t3 v hv]; exact_mod_cast D.pq

lemma self0 (v : V16) : T v v *ᵥ v = 0 := by
  by_cases hw : v = 0
  · subst hw; simp
  obtain ⟨r, v, hr0, hv, rfl⟩ := normalize hw
  rw [Dat.hTs, smul_mulVec, mulVec_smul, D.k0 v hv, smul_zero, smul_zero]

lemma bianchi (u y : V16) : (2 : ℝ) • (T u y *ᵥ u) = -(T u u *ᵥ y) := by
  have e1 := D.self0 (u + (1 : ℝ) • y)
  have e2 := D.self0 (u + (-1 : ℝ) • y)
  rw [pencil_expand T D.hs] at e1 e2
  simp only [add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, D.self0 u, D.self0 y] at e1 e2
  linear_combination (norm := module) (1 / 2 : ℝ) • e1 - (1 / 2 : ℝ) • e2

variable {u : V16} (hu : u ⬝ᵥ u = 1)
include hu

lemma u0 : u ≠ 0 := by rintro rfl; simp at hu

variable {w : V16} (hw : T u u *ᵥ w = 0)
include hw

lemma NL : (P u + Q u + R u) * Dat.Lm T u w = Dat.Lm T u w := by
  refine mext fun y => ?_
  obtain ⟨x, hx⟩ := first_order T D.hs 7 D.hr (D.u0 hu) hw y
  rw [← mulVec_mulVec, Dat.Lspec, ← hx, mulVec_smul, mulVec_mulVec, (D.tr u hu).NA]

lemma TL : T w w = (Dat.Lm T u w).transpose * (a⁻¹ • P u + b⁻¹ • Q u + c⁻¹ • R u) * Dat.Lm T u w := by
  have t := D.tr u hu
  obtain ⟨G, hG⟩ : ∃ G, G = a⁻¹ • P u + b⁻¹ • Q u + c⁻¹ • R u := ⟨_, rfl⟩
  have Gt : G.transpose = G := by rw [hG, transpose_add, transpose_add, transpose_smul, transpose_smul, transpose_smul, t.s1, t.s2, t.s3]
  rw [← hG]
  refine eq_of_quad (D.ht w w) (by simp only [transpose_mul, transpose_transpose, Gt, Matrix.mul_assoc]) fun y => ?_
  obtain ⟨x, hx⟩ := first_order T D.hs 7 D.hr (D.u0 hu) hw y
  obtain ⟨z, hz⟩ := second_order T D.hs 7 D.hr (D.u0 hu) hw y (z := (2 : ℝ) • x) (by rw [mulVec_smul, hx])
  have h1 := congrArg (fun v => v ⬝ᵥ w) hz
  simp only [sub_dotProduct, smul_dotProduct, mulVec_smul] at h1
  rw [sym_dot (D.ht u u), hw, dotProduct_zero, sym_dot (D.ht u y), ← hx] at h1
  have h2 : ((Dat.Lm T u w).transpose * G * Dat.Lm T u w) *ᵥ y ⬝ᵥ y = 4 * (x ⬝ᵥ T u u *ᵥ x) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec, Dat.Lspec, ← hx, mulVec_smul, mulVec_mulVec, hG, t.GA D.ha.ne D.hb.ne' D.hc.ne',
      smul_dotProduct, dotProduct_smul, sym_dot t.Nt, mulVec_mulVec, t.NA, smul_eq_mul, smul_eq_mul]
    ring
  rw [h2, D.hp]
  simp only [smul_eq_mul] at h1
  linarith

lemma Rinv (w0 : w ≠ 0) : ∃ X : M16, Dat.Lm T u w * X = P u + Q u + R u := by
  have t := D.tr u hu
  have r1 : 7 ≤ (Dat.Lm T u w).rank := by
    rw [← D.hr w w0, D.TL hu hw]; exact Matrix.rank_mul_le_right _ _
  have r2 : (P u + Q u + R u).rank ≤ 7 := by
    rw [← D.hr u (D.u0 hu), ← t.AG D.ha.ne D.hb.ne' D.hc.ne']; exact Matrix.rank_mul_le_left _ _
  have h1 : LinearMap.range (Dat.Lm T u w).mulVecLin ≤ LinearMap.range (P u + Q u + R u).mulVecLin := by
    rintro _ ⟨v, rfl⟩
    exact ⟨Dat.Lm T u w *ᵥ v, by simp only [mulVecLin_apply]; rw [mulVec_mulVec, D.NL hu hw]⟩
  have h3 := Submodule.eq_of_le_of_finrank_le h1 (r2.trans r1)
  have h4 : ∀ j, ∃ r, Dat.Lm T u w *ᵥ r = (P u + Q u + R u) *ᵥ (Pi.single j 1) := fun j => by
    have : (P u + Q u + R u) *ᵥ (Pi.single j 1) ∈ LinearMap.range (Dat.Lm T u w).mulVecLin := by rw [h3]; exact ⟨_, rfl⟩
    obtain ⟨r, hr⟩ := this
    exact ⟨r, hr⟩
  choose r hr using h4
  refine ⟨Matrix.of fun i j => r j i, ?_⟩
  ext i j
  have := congrFun (hr j) i
  rw [mulVec_single_one] at this
  exact this

end D3
end m1
end

section
open Matrix OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B Topology Filter
section m2
lemma nn (x : V16) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
lemma nz {x : V16} (h : x ⬝ᵥ x ≤ 0) : x = 0 := dotProduct_self_eq_zero.1 (le_antisymm h (nn x))
lemma adjL (M : M16) (x y : V16) : M *ᵥ x ⬝ᵥ y = x ⬝ᵥ M.transpose *ᵥ y := by
  rw [mulVec_transpose, dotProduct_comm x, ← dotProduct_mulVec, dotProduct_comm]

/-- The shifted Gram operator. -/
private def HH (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (a : ℝ) (u w z : V16) : V16 :=
  Dat.Lm T u w *ᵥ ((Dat.Lm T u w).transpose *ᵥ z) - (a * (w ⬝ᵥ w)) • (T u u *ᵥ z)

/-- The polar form of the shifted Gram operator. -/
private def HP (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (a : ℝ) (u w w' z : V16) : V16 :=
  Dat.Lm T u w *ᵥ ((Dat.Lm T u w').transpose *ᵥ z) + Dat.Lm T u w' *ᵥ ((Dat.Lm T u w).transpose *ᵥ z) - (2 * a * (w ⬝ᵥ w')) • (T u u *ᵥ z)

lemma HHp (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (a : ℝ) (u w w' z : V16) (t : ℝ) :
    HH T a u (w + t • w') z = HH T a u w z + t • HP T a u w w' z + (t * t) • HH T a u w' z := by
  simp only [HH, HP, map_add, map_smul, transpose_add, transpose_smul, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm w' w]
  module

namespace D3
variable {T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16} {a b c : ℝ} {p q r : ℕ} {P Q R : V16 → M16} (D : D3 T a b c p q r P Q R)
include D
variable {u : V16} (hu : u ⬝ᵥ u = 1)
include hu

omit hu in
lemma Hadd (u w z z' : V16) : HH T a u w (z + z') = HH T a u w z + HH T a u w z' := by
  simp only [HH, mulVec_add, smul_add]; abel
omit hu in
lemma Hsm (u w z : V16) (t : ℝ) : HH T a u w (t • z) = t • HH T a u w z := by
  simp only [HH, mulVec_smul, smul_sub]; module
omit hu in
lemma Hsym (u w z z' : V16) : HH T a u w z ⬝ᵥ z' = HH T a u w z' ⬝ᵥ z := by
  simp only [HH, sub_dotProduct, smul_dotProduct, adjL _ _ z', adjL _ _ z, D.ht, dotProduct_comm z, adjL (Dat.Lm T u w).transpose, transpose_transpose]

omit hu in
lemma Hsq (u w z : V16) : HH T a u w z ⬝ᵥ z = (Dat.Lm T u w).transpose *ᵥ z ⬝ᵥ (Dat.Lm T u w).transpose *ᵥ z - a * (w ⬝ᵥ w) * (T u u *ᵥ z ⬝ᵥ z) := by
  simp only [HH, sub_dotProduct, smul_dotProduct, smul_eq_mul, adjL (Dat.Lm T u w)]

variable {w : V16} (hw : T u u *ᵥ w = 0)
include hw

lemma psd (z : V16) (hz : (P u + Q u + R u) *ᵥ z = z) : 0 ≤ HH T a u w z ⬝ᵥ z := by
  have t := D.tr u hu
  by_cases w0 : w = 0
  · subst w0; simp [HH]
  obtain ⟨X, hX⟩ := D.Rinv hu hw w0
  obtain ⟨x, hx⟩ : ∃ x, x = X *ᵥ (T u u *ᵥ z) := ⟨_, rfl⟩
  have h1 : Dat.Lm T u w *ᵥ x = T u u *ᵥ z := by
    rw [hx, mulVec_mulVec, hX, mulVec_mulVec, t.NA]
  have h2 : T w w *ᵥ x = (Dat.Lm T u w).transpose *ᵥ z := by
    rw [D.TL hu hw, ← mulVec_mulVec, h1, ← mulVec_mulVec, mulVec_mulVec (M := _ + _), t.GA D.ha.ne D.hb.ne' D.hc.ne', hz]
  have h3 : T u u *ᵥ z ⬝ᵥ z = T w w *ᵥ x ⬝ᵥ x := by
    rw [← h1, adjL, ← h2, dotProduct_comm]
  rw [D.Hsq, h3, ← h2]
  obtain ⟨s, v, hs0, hv, rfl⟩ := normalize w0
  have t' := D.tr v hv
  have g := congrArg (fun M => M *ᵥ x ⬝ᵥ x) t'.gap
  simp only [sub_mulVec, add_mulVec, smul_mulVec, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul, ← mulVec_mulVec, Tr.sqf t'.s2 t'.i2, Tr.sqf t'.s3 t'.i3] at g
  rw [sym_dot (D.ht v v), ] at g
  rw [Dat.hTs, Dat.hnn s hv]
  simp only [smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have e : s * s * (s * s * (T v v *ᵥ x ⬝ᵥ T v v *ᵥ x)) - a * (s * s) * (s * s * (T v v *ᵥ x ⬝ᵥ x)) =
      (s * s) * (s * s) * (b * (b - a) * (Q v *ᵥ x ⬝ᵥ Q v *ᵥ x) + c * (c - a) * (R v *ᵥ x ⬝ᵥ R v *ᵥ x)) := by
    rw [← g]; ring
  rw [e]
  have ha := D.ha
  have hb := D.hb
  have hc := D.hc
  have q1 := nn (Q v *ᵥ x)
  have q2 := nn (R v *ᵥ x)
  have : 0 < b - a := by linarith
  have : 0 < c - a := by linarith
  have := mul_self_nonneg s
  positivity

/-- Vectors of the positive block. -/
lemma pos {φ : V16} (h : P u *ᵥ φ = 0) (hN : (P u + Q u + R u) *ᵥ φ = φ) :
    (-a * min b c * (w ⬝ᵥ w)) * (φ ⬝ᵥ φ) ≤ HH T a u w φ ⬝ᵥ φ := by
  have t := D.tr u hu
  rw [D.Hsq, t.split, h, zero_dotProduct]
  have e : φ ⬝ᵥ φ = Q u *ᵥ φ ⬝ᵥ Q u *ᵥ φ + R u *ᵥ φ ⬝ᵥ R u *ᵥ φ := by
    conv_lhs => rw [← hN]
    rw [hN]
    conv_lhs => arg 1; rw [← hN]
    simp only [add_mulVec, add_dotProduct, h, zero_dotProduct, zero_add, Tr.sqf t.s2 t.i2, Tr.sqf t.s3 t.i3]
  rw [e]
  have q0 := nn ((Dat.Lm T u w).transpose *ᵥ φ)
  have q1 := nn (Q u *ᵥ φ)
  have q2 := nn (R u *ᵥ φ)
  have q3 := nn w
  have k : 0 ≤ -a * (w ⬝ᵥ w) := mul_nonneg (by have := D.ha; linarith) q3
  have m1 := mul_nonneg k (mul_nonneg (sub_nonneg.2 (min_le_left b c)) q1)
  have m2 := mul_nonneg k (mul_nonneg (sub_nonneg.2 (min_le_right b c)) q2)
  linarith

/-- The kernel of the shifted Gram operator is a graph over the negative block. -/
lemma graph (w0 : w ≠ 0) (v : V16) (hv : P u *ᵥ v = v) :
    ∃ φ, P u *ᵥ φ = 0 ∧ (P u + Q u + R u) *ᵥ φ = φ ∧ HH T a u w (v + φ) = 0 := by
  have t := D.tr u hu
  have wp : 0 < w ⬝ᵥ w := lt_of_not_ge fun h => w0 (nz h)
  obtain ⟨s, v', hs0, hv', hwv⟩ := normalize w0
  have t' := D.tr v' hv'
  have hA : ∀ x, T w w *ᵥ (P v' *ᵥ x) = (a * (w ⬝ᵥ w)) • (P v' *ᵥ x) := fun x => by
    rw [hwv, Dat.hTs, Dat.hnn s hv', smul_mulVec, mulVec_mulVec, t'.JP, smul_mulVec, smul_smul]; ring_nf
  obtain ⟨G, hG⟩ : ∃ G, G = a⁻¹ • P u + b⁻¹ • Q u + c⁻¹ • R u := ⟨_, rfl⟩
  have AG : T u u * G = P u + Q u + R u := by rw [hG]; exact t.AG D.ha.ne D.hb.ne' D.hc.ne'
  have NG : (P u + Q u + R u) * G = G := by
    rw [hG]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, t.i1, t.i2, t.i3, t.o12, t.o21, t.o13, t.o31, t.o23, t.o32, smul_zero, add_zero, zero_add]
  have TL := D.TL hu hw
  rw [← hG] at TL
  have hz : ∀ x, (Dat.Lm T u w).transpose *ᵥ (G *ᵥ (Dat.Lm T u w *ᵥ (P v' *ᵥ x))) = (a * (w ⬝ᵥ w)) • (P v' *ᵥ x) := fun x => by
    rw [← hA, TL]; simp only [mulVec_mulVec, Matrix.mul_assoc]
  have hN : ∀ x, (P u + Q u + R u) *ᵥ (G *ᵥ (Dat.Lm T u w *ᵥ (P v' *ᵥ x))) = G *ᵥ (Dat.Lm T u w *ᵥ (P v' *ᵥ x)) := fun x => by
    rw [mulVec_mulVec, NG]
  have hH : ∀ x, HH T a u w (G *ᵥ (Dat.Lm T u w *ᵥ (P v' *ᵥ x))) = 0 := fun x => by
    have e : T u u *ᵥ (G *ᵥ (Dat.Lm T u w *ᵥ (P v' *ᵥ x))) = Dat.Lm T u w *ᵥ (P v' *ᵥ x) := by
      rw [mulVec_mulVec, AG, mulVec_mulVec, D.NL hu hw]
    rw [HH, hz, e, mulVec_smul, sub_self]
  obtain ⟨M, hM⟩ : ∃ M, M = P u * (G * (Dat.Lm T u w * P v')) := ⟨_, rfl⟩
  have Mx : ∀ x, M *ᵥ x = P u *ᵥ (G *ᵥ (Dat.Lm T u w *ᵥ (P v' *ᵥ x))) := fun x => by
    rw [hM]; simp only [mulVec_mulVec]
  have inj : ∀ x, M *ᵥ x = 0 → P v' *ᵥ x = 0 := fun x hx => by
    rw [Mx] at hx
    have h1 := D.pos hu hw hx (hN x)
    rw [hH, zero_dotProduct] at h1
    have k : 0 < -a * min b c * (w ⬝ᵥ w) := mul_pos (mul_pos (by have := D.ha; linarith) (lt_min D.hb D.hc)) wp
    have h2 := nz (nonpos_of_mul_nonpos_right h1 k)
    have h3 := hz x
    rw [h2, mulVec_zero] at h3
    exact (smul_eq_zero.1 h3.symm).resolve_left (mul_ne_zero D.ha.ne wp.ne')
  have r1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have r2 := LinearMap.finrank_range_add_finrank_ker (P v').mulVecLin
  have r3 : Module.finrank ℝ (LinearMap.ker M.mulVecLin) ≤ Module.finrank ℝ (LinearMap.ker (P v').mulVecLin) :=
    Submodule.finrank_mono fun x hx => inj x hx
  have r4 : (P u).rank = (P v').rank := by
    have e1 := rank_proj t.s1 t.i1
    have e2 := rank_proj t'.s1 t'.i1
    rw [D.t1 u hu] at e1
    rw [D.t1 v' hv'] at e2
    exact_mod_cast e1.trans e2.symm
  have r5 : LinearMap.range M.mulVecLin ≤ LinearMap.range (P u).mulVecLin := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (Mx x).symm⟩
  have r6 := Submodule.eq_of_le_of_finrank_le r5 (by
    have : Module.finrank ℝ (LinearMap.range (P u).mulVecLin) = Module.finrank ℝ (LinearMap.range (P v').mulVecLin) := r4
    omega)
  have hv2 : v ∈ LinearMap.range M.mulVecLin := by rw [r6]; exact ⟨v, hv⟩
  obtain ⟨x, hx⟩ := hv2
  have hx' : M *ᵥ x = v := hx
  rw [Mx] at hx'
  have Nv : (P u + Q u + R u) *ᵥ v = v := by
    rw [← hv, mulVec_mulVec]; simp only [Matrix.add_mul, t.i1, t.o21, t.o31, add_zero]
  refine ⟨G *ᵥ (Dat.Lm T u w *ᵥ (P v' *ᵥ x)) - v, by rw [mulVec_sub, hx', hv, sub_self], by rw [mulVec_sub, hN, Nv], ?_⟩
  rw [add_sub_cancel]; exact hH x

/-- The lower bound of the mixed block. -/
lemma low (v : V16) (hv : P u *ᵥ v = v) :
    (-a * min b c * (w ⬝ᵥ w)) * (HH T a u w v ⬝ᵥ v) ≤ (Q u + R u) *ᵥ HH T a u w v ⬝ᵥ (Q u + R u) *ᵥ HH T a u w v := by
  have t := D.tr u hu
  by_cases w0 : w = 0
  · subst w0; simp [HH]
  obtain ⟨φ, h1, h2, h3⟩ := D.graph hu hw w0 v hv
  have p1 := D.pos hu hw h1 h2
  rw [D.Hadd] at h3
  have e0 : HH T a u w φ = -HH T a u w v := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h3
  have e1 : HH T a u w v ⬝ᵥ v = -(HH T a u w v ⬝ᵥ φ) := by
    rw [D.Hsym u w v φ, e0, neg_dotProduct, neg_neg]
  have QRt : (Q u + R u).transpose = Q u + R u := by rw [transpose_add, t.s2, t.s3]
  have e2 : HH T a u w v ⬝ᵥ φ = (Q u + R u) *ᵥ HH T a u w v ⬝ᵥ φ := by
    have : (Q u + R u) *ᵥ φ = φ := by
      conv_rhs => rw [← h2]
      simp only [add_mulVec, h1, zero_add]
    rw [sym_dot QRt, this]
  rw [e0, neg_dotProduct, e2] at p1
  rw [e1, e2]
  obtain ⟨h, hh⟩ : ∃ h, h = (Q u + R u) *ᵥ HH T a u w v := ⟨_, rfl⟩
  rw [← hh] at p1 ⊢
  obtain ⟨k, hk⟩ : ∃ k, k = -a * min b c * (w ⬝ᵥ w) := ⟨_, rfl⟩
  rw [← hk] at p1 ⊢
  have k0 : 0 ≤ k := by
    rw [hk]; exact mul_nonneg (mul_nonneg (by have := D.ha; linarith) (lt_min D.hb D.hc).le) (nn w)
  have s := nn (k • φ + h)
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm φ h] at s
  have := mul_le_mul_of_nonneg_left p1 k0
  linarith
end D3
end m2
end

section
open Matrix OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B Topology Filter
section m3
lemma rank0 {X : M16} (h : X.rank = 0) : X = 0 := by
  have h1 : LinearMap.range X.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 h
  refine mext fun y => ?_
  have : X *ᵥ y ∈ LinearMap.range X.mulVecLin := ⟨y, rfl⟩
  rw [h1] at this
  rw [zero_mulVec]; exact this
namespace D3
variable {T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16} {a b c : ℝ} {p q r : ℕ} {P Q R : V16 → M16} (D : D3 T a b c p q r P Q R)
include D
variable {u : V16} (hu : u ⬝ᵥ u = 1)
include hu

lemma Pfix (v : V16) (hv : P u *ᵥ v = v) : (P u + Q u + R u) *ᵥ v = v := by
  have t := D.tr u hu
  conv_lhs => rw [← hv, mulVec_mulVec]
  simp only [Matrix.add_mul, t.i1, t.o21, t.o31, add_zero, hv]

lemma Hfix {w : V16} (hw : T u u *ᵥ w = 0) (z : V16) : (P u + Q u + R u) *ᵥ HH T a u w z = HH T a u w z := by
  have t := D.tr u hu
  rw [HH, mulVec_sub, mulVec_smul, mulVec_mulVec, D.NL hu hw, mulVec_mulVec z (P u + Q u + R u) (T u u), t.NA]

/-- A zero of the form gives a zero of the operator. -/
lemma zero {w : V16} (hw : T u u *ᵥ w = 0) (v : V16) (hv : P u *ᵥ v = v) (h : HH T a u w v ⬝ᵥ v = 0) : HH T a u w v = 0 := by
  have hh := D.Hfix hu hw v
  have N1 := D.Pfix hu v hv
  obtain ⟨y, hy⟩ : ∃ y, y = HH T a u w v := ⟨_, rfl⟩
  have key : ∀ t : ℝ, 0 ≤ 2 * t * (y ⬝ᵥ y) + t * t * (HH T a u w y ⬝ᵥ y) := fun t => by
    have := D.psd hu hw (v + t • y) (by rw [mulVec_add, mulVec_smul, N1, hy, hh])
    rw [D.Hadd, D.Hsm] at this
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, h] at this
    rw [D.Hsym u w y v, ← hy] at this
    linarith
  rw [← hy]
  refine nz ?_
  by_contra hc
  push Not at hc
  obtain ⟨m, hm⟩ : ∃ m, m = HH T a u w y ⬝ᵥ y := ⟨_, rfl⟩
  have m0 : 0 ≤ m := by rw [hm]; exact D.psd hu hw y (by rw [hy]; exact hh)
  rw [← hm] at key
  have k := key (-(y ⬝ᵥ y) / (m + 1))
  have e : 2 * (-(y ⬝ᵥ y) / (m + 1)) * (y ⬝ᵥ y) + -(y ⬝ᵥ y) / (m + 1) * (-(y ⬝ᵥ y) / (m + 1)) * m = -((y ⬝ᵥ y) ^ 2 * (m + 2)) / (m + 1) ^ 2 := by
    field_simp; ring
  rw [e] at k
  have : 0 < (y ⬝ᵥ y) ^ 2 * (m + 2) / (m + 1) ^ 2 := by positivity
  rw [neg_div] at k
  linarith

lemma ker_add {w w' : V16} (hw : T u u *ᵥ w = 0) (hw' : T u u *ᵥ w' = 0) (t : ℝ) : T u u *ᵥ (w + t • w') = 0 := by
  rw [mulVec_add, mulVec_smul, hw, hw', smul_zero, add_zero]

/-- The central step: no second order term without a mixed term. -/
lemma stepX (v : V16) (hv : P u *ᵥ v = v) {w0 w1 : V16} (h0 : T u u *ᵥ w0 = 0) (h1 : T u u *ᵥ w1 = 0) (n0 : w0 ≠ 0)
    (f0 : HH T a u w0 v = 0) (hx : (Q u + R u) *ᵥ HP T a u w0 w1 v = 0) : HH T a u w1 v = 0 := by
  have Nv := D.Pfix hu v hv
  have f1 := D.psd hu h1 v Nv
  refine D.zero hu h1 v hv (le_antisymm ?_ f1)
  obtain ⟨F, hF⟩ : ∃ F, F = HH T a u w1 v ⬝ᵥ v := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = HP T a u w0 w1 v ⬝ᵥ v := ⟨_, rfl⟩
  have pol : ∀ t : ℝ, HH T a u (w0 + t • w1) v ⬝ᵥ v = t * g + t * t * F := fun t => by
    rw [HHp, f0, hF, hg]; simp only [add_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul, zero_add]
  have g0 : g = 0 := by
    have key : ∀ t : ℝ, 0 ≤ t * g + t * t * F := fun t => by
      rw [← pol]; exact D.psd hu (D.ker_add hu h0 h1 t) v Nv
    rw [← hF] at f1
    have k := key (-g / (F + 1))
    have e : -g / (F + 1) * g + -g / (F + 1) * (-g / (F + 1)) * F = -(g ^ 2 / (F + 1) ^ 2) := by field_simp; ring
    rw [e] at k
    have : g ^ 2 / (F + 1) ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
    have h2 : g ^ 2 = 0 := by
      rcases div_eq_zero_iff.1 this with h | h
      · exact h
      · have : 0 < (F + 1) ^ 2 := by positivity
        exact absurd h this.ne'
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  rw [← hF]
  by_contra hc
  push Not at hc
  obtain ⟨h, hh⟩ : ∃ h, h = (Q u + R u) *ᵥ HH T a u w1 v ⬝ᵥ (Q u + R u) *ᵥ HH T a u w1 v := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = -a * min b c := ⟨_, rfl⟩
  have k0 : 0 < k := by rw [hk]; exact mul_pos (by have := D.ha; linarith) (lt_min D.hb D.hc)
  have wp : 0 < w0 ⬝ᵥ w0 := lt_of_not_ge fun h => n0 (nz h)
  have bd : ∀ t : ℝ, t ≠ 0 → k * ((w0 + t • w1) ⬝ᵥ (w0 + t • w1)) * F ≤ t * t * h := fun t ht => by
    have l := D.low hu (D.ker_add hu h0 h1 t) v hv
    rw [pol, g0, HHp, f0, ← hk] at l
    simp only [mulVec_add, mulVec_smul, hx, smul_zero, zero_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, mulVec_zero, mul_zero] at l
    rw [← hh] at l
    have tp : 0 < t * t := mul_self_pos.2 ht
    refine le_of_mul_le_mul_left ?_ tp
    linarith
  have ct : Continuous fun t : ℝ => t * t * h - k * ((w0 + t • w1) ⬝ᵥ (w0 + t • w1)) * F := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    fun_prop
  have lt0 : (fun t : ℝ => t * t * h - k * ((w0 + t • w1) ⬝ᵥ (w0 + t • w1)) * F) 0 < 0 := by
    have : 0 < k * (w0 ⬝ᵥ w0) * F := mul_pos (mul_pos k0 wp) hc
    simpa using this
  have ev := (ct.tendsto 0).eventually (gt_mem_nhds lt0)
  obtain ⟨t, h2, h3⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ))).exists
  have := bd t h3
  linarith

/-- The mixed term as a linear map. -/
lemma mixed (K : Submodule ℝ V16) (hK : 5 ≤ Module.finrank ℝ K) (w1 v : V16) :
    ∃ w ∈ K, w ≠ 0 ∧ (Q u + R u) *ᵥ HP T a u w w1 v = 0 := by
  have t := D.tr u hu
  let M : V16 →ₗ[ℝ] V16 :=
    { toFun := fun w => (Q u + R u) *ᵥ HP T a u w w1 v
      map_add' := fun w w' => by
        rw [← mulVec_add]; congr 1
        simp only [HP, map_add, transpose_add, add_mulVec, mulVec_add, add_dotProduct]; module
      map_smul' := fun s w => by
        rw [RingHom.id_apply, ← mulVec_smul]; congr 1
        simp only [HP, map_smul, transpose_smul, smul_mulVec, mulVec_smul, smul_dotProduct, smul_eq_mul]; module }
  let g : K →ₗ[ℝ] LinearMap.range (Q u + R u).mulVecLin := (M ∘ₗ K.subtype).codRestrict _ fun y => ⟨_, rfl⟩
  have d1 := LinearMap.finrank_range_add_finrank_ker g
  have d2 : Module.finrank ℝ (LinearMap.range g) ≤ (Q u + R u).rank := Submodule.finrank_le _
  have d3 : (Q u + R u).rank ≤ 4 := by
    have e := rank_proj (W := Q u + R u) (by rw [transpose_add, t.s2, t.s3]) (by
      simp only [Matrix.add_mul, Matrix.mul_add, t.i2, t.i3, t.o23, t.o32, add_zero, zero_add])
    rw [trace_add, D.t2 u hu, D.t3 u hu] at e
    have : (Q u + R u).rank = q + r := by exact_mod_cast e
    rw [this]; exact D.qr
  obtain ⟨⟨w, hw⟩, h1, h2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker g) (by
    intro h
    rw [h, finrank_bot] at d1; omega)
  exact ⟨w, hw, fun h => h2 (Subtype.ext h), congrArg Subtype.val (show g ⟨w, hw⟩ = 0 from h1)⟩

/-- Rigidity of the negative block. -/
lemma rigid {w1 : V16} (hw1 : T u u *ᵥ w1 = 0) (v : V16) (hv : P u *ᵥ v = v) : HH T a u w1 v = 0 := by
  have t := D.tr u hu
  have Lu : Dat.Lm T u u = -T u u := mext fun y => by rw [Dat.Lspec, D.bianchi, neg_mulVec]
  have Tv : T u u *ᵥ v = a • v := by rw [← hv, mulVec_mulVec, t.JP, smul_mulVec]
  have Hu : HH T a u u v = 0 := by
    rw [HH, Lu, transpose_neg, D.ht, neg_mulVec, neg_mulVec, mulVec_neg, neg_neg, Tv, mulVec_smul, Tv, hu, mul_one, sub_self]
  have Ku := D.self0 u
  -- the first step: a subspace of dimension five on which the form is zero
  let M : V16 →ₗ[ℝ] V16 :=
    { toFun := fun w => (Q u + R u) *ᵥ HP T a u u w v
      map_add' := fun w w' => by
        rw [← mulVec_add]; congr 1
        simp only [HP, map_add, transpose_add, add_mulVec, mulVec_add, dotProduct_add]; module
      map_smul' := fun s w => by
        rw [RingHom.id_apply, ← mulVec_smul]; congr 1
        simp only [HP, map_smul, transpose_smul, smul_mulVec, mulVec_smul, dotProduct_smul, smul_eq_mul]; module }
  have k1 := LinearMap.finrank_range_add_finrank_ker (T u u).mulVecLin
  rw [Module.finrank_fin_fun] at k1
  have k2 : Module.finrank ℝ (LinearMap.range (T u u).mulVecLin) = 7 := D.hr u (D.u0 hu)
  let g : LinearMap.ker (T u u).mulVecLin →ₗ[ℝ] LinearMap.range (Q u + R u).mulVecLin :=
    (M ∘ₗ (LinearMap.ker (T u u).mulVecLin).subtype).codRestrict _ fun y => ⟨_, rfl⟩
  have d1 := LinearMap.finrank_range_add_finrank_ker g
  have d2 : Module.finrank ℝ (LinearMap.range g) ≤ (Q u + R u).rank := Submodule.finrank_le _
  have d3 : (Q u + R u).rank ≤ 4 := by
    have e := rank_proj (W := Q u + R u) (by rw [transpose_add, t.s2, t.s3]) (by
      simp only [Matrix.add_mul, Matrix.mul_add, t.i2, t.i3, t.o23, t.o32, add_zero, zero_add])
    rw [trace_add, D.t2 u hu, D.t3 u hu] at e
    have : (Q u + R u).rank = q + r := by exact_mod_cast e
    rw [this]; exact D.qr
  have d5 : 5 ≤ Module.finrank ℝ (LinearMap.ker g) := by omega
  obtain ⟨w0, ⟨⟨w0', hw0⟩, hg, rfl⟩, n0, hx⟩ := D.mixed hu ((LinearMap.ker g).map (LinearMap.ker (T u u).mulVecLin).subtype)
    (d5.trans (Submodule.finrank_map_subtype_eq _ _).ge) w1 v
  have hg' : (Q u + R u) *ᵥ HP T a u u w0' v = 0 := congrArg Subtype.val (show g ⟨w0', hw0⟩ = 0 from hg)
  exact D.stepX hu v hv hw0 hw1 n0 (D.stepX hu v hv Ku hw0 (D.u0 hu) Hu hg') hx

/-- The negative part of the operator at a kernel vector, by the projection at u. -/
lemma rigP {w : V16} (hw : T u u *ᵥ w = 0) :
    T w w * ((T w w - (b * (w ⬝ᵥ w)) • 1) * (T w w - (c * (w ⬝ᵥ w)) • 1)) =
      ((a⁻¹) ^ 2 * (a * (a - b) * (a - c)) * (w ⬝ᵥ w) ^ 2) • ((Dat.Lm T u w).transpose * P u * Dat.Lm T u w) := by
  have t := D.tr u hu
  by_cases w0 : w = 0
  · subst w0; simp
  obtain ⟨L, hL⟩ : ∃ L, L = Dat.Lm T u w := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = w ⬝ᵥ w := ⟨_, rfl⟩
  have np : 0 < n := by rw [hn]; exact lt_of_not_ge fun h => w0 (nz h)
  have a0 := D.ha.ne
  -- S P = a^2 n P
  have SP : L * (L.transpose * P u) = (a ^ 2 * n) • P u := mext fun y => by
    have h1 := D.rigid hu hw (P u *ᵥ y) (by rw [mulVec_mulVec, t.i1])
    have h2 : T u u *ᵥ (P u *ᵥ y) = a • (P u *ᵥ y) := by rw [mulVec_mulVec, t.JP, smul_mulVec]
    rw [HH, h2, sub_eq_zero, ← hL, ← hn] at h1
    rw [← mulVec_mulVec, ← mulVec_mulVec, h1, smul_mulVec, smul_smul]; ring_nf
  have PS : P u * (L * L.transpose) = (a ^ 2 * n) • P u := by
    have := congrArg Matrix.transpose SP
    simpa only [transpose_mul, transpose_transpose, transpose_smul, t.s1, Matrix.mul_assoc] using this
  obtain ⟨G, hG⟩ : ∃ G, G = a⁻¹ • P u + b⁻¹ • Q u + c⁻¹ • R u := ⟨_, rfl⟩
  have GP : P u * G = a⁻¹ • P u := by
    rw [hG]; simp only [Matrix.mul_add, Matrix.mul_smul, t.i1, t.o12, t.o13, smul_zero, add_zero]
  have TL := D.TL hu hw
  rw [← hG, ← hL] at TL
  obtain ⟨X, hX⟩ : ∃ X, X = (a ^ 2 * n)⁻¹ • (L.transpose * P u * L) := ⟨_, rfl⟩
  have an : a ^ 2 * n ≠ 0 := by positivity
  have PL : ∀ Y : M16, P u * (L * (L.transpose * Y)) = (a ^ 2 * n) • (P u * Y) := fun Y => by
    have := congrArg (fun M => M * Y) PS
    simpa only [Matrix.mul_assoc, Matrix.smul_mul] using this
  have X2 : X * X = X := by
    rw [hX]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, PL]
    rw [← Matrix.mul_assoc (P u) (P u), t.i1]
    simp only [smul_smul, inv_mul_cancel₀ an, mul_one]
  have XT : X * T w w = (a * n) • X := by
    rw [TL, hX]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, PL]
    rw [← Matrix.mul_assoc (P u) G, GP]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1; field_simp
  have Xt : X.transpose = X := by
    rw [hX]; simp only [transpose_smul, transpose_mul, transpose_transpose, t.s1, Matrix.mul_assoc]
  have Xr : X.rank = p := by
    refine le_antisymm ?_ ?_
    · have e := rank_proj t.s1 t.i1
      rw [D.t1 u hu] at e
      have e' : (P u).rank = p := by exact_mod_cast e
      rw [← e', hX, rank_smul' _ (inv_ne_zero an), Matrix.mul_assoc]
      exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
    · have e := rank_proj t.s1 t.i1
      rw [D.t1 u hu] at e
      have e' : (P u).rank = p := by exact_mod_cast e
      have e2 : P u = (a ^ 2 * n)⁻¹ • ((a ^ 2 * n)⁻¹ • (P u * L * ((a ^ 2 * n) • X) * (L.transpose * P u))) := by
        rw [hX]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, PL, smul_smul, SP, t.i1]
        conv_lhs => rw [← one_smul ℝ (P u)]
        congr 1; field_simp
      rw [← e']
      conv_lhs => rw [e2]
      rw [rank_smul' _ (inv_ne_zero an), rank_smul' _ (inv_ne_zero an)]
      refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
      rw [rank_smul' _ an]
  obtain ⟨s, v', hs0, hv', hwv⟩ := normalize w0
  have t' := D.tr v' hv'
  have ns : n = s * s := by rw [hn, hwv, Dat.hnn s hv']
  have Tw : T w w = n • T v' v' := by rw [hwv, Dat.hTs, ← ns]
  -- X lies in the negative eigenspace
  have XJ : X * T v' v' = a • X := by
    have := XT
    rw [Tw, Matrix.mul_smul, mul_comm a n, mul_smul] at this
    exact smul_right_injective _ np.ne' this
  have e3 : X * P v' = X := by
    have h1 := congrArg (fun M => X * M) t'.cub
    simp only [Matrix.mul_smul] at h1
    have g : ∀ z : ℝ, X * (T v' v' - z • 1) = (a - z) • X := fun z => by
      rw [Matrix.mul_sub, XJ, Matrix.mul_smul, Matrix.mul_one, sub_smul]
    rw [← Matrix.mul_assoc, XJ, Matrix.smul_mul, ← Matrix.mul_assoc, g, Matrix.smul_mul, g, smul_smul, smul_smul] at h1
    have k : a * (a - b) * (a - c) ≠ 0 := by
      have := D.ha; have := D.hb; have := D.hc
      exact mul_ne_zero (mul_ne_zero a0 (by linarith)) (by linarith)
    exact (smul_right_injective _ k (by simpa only [mul_assoc] using h1)).symm
  have e4 : P v' * X = X := by
    have := congrArg Matrix.transpose e3
    rwa [transpose_mul, Xt, t'.s1] at this
  have e5 : P v' = X := by
    have h1 : (P v' - X).trace = 0 := by
      have r1 := rank_proj Xt X2
      rw [Xr] at r1
      rw [trace_sub, D.t1 v' hv', ← r1, sub_self]
    have h2 : (P v' - X).transpose = P v' - X := by rw [transpose_sub, t'.s1, Xt]
    have h3 : (P v' - X) * (P v' - X) = P v' - X := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, t'.i1, e4, e3, X2]; abel
    have h4 := rank_proj h2 h3
    rw [h1] at h4
    have h5 : (P v' - X).rank = 0 := by exact_mod_cast h4
    exact sub_eq_zero.1 (rank0 h5)
  have e6 : T w w * ((T w w - (b * n) • 1) * (T w w - (c * n) • 1)) = (n ^ 3) • (T v' v' * ((T v' v' - b • 1) * (T v' v' - c • 1))) := by
    rw [Tw, mul_comm b n, mul_comm c n, mul_smul, mul_smul, ← smul_sub, ← smul_sub]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
  rw [← hn, ← hL, e6, t'.cub, e5, hX, smul_smul, smul_smul]
  congr 1; field_simp
end D3
end m3
end

section
open Matrix OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B Topology Filter
open scoped ComplexOrder
section m4

/-- The complex extension for three eigenvalues. -/
private structure C3 (TC : VC →ₗ[ℂ] VC →ₗ[ℂ] MC) (a b c : ℂ) : Prop where
  a0 : a ≠ 0
  b0 : b ≠ 0
  c0 : c ≠ 0
  ab : a - b ≠ 0
  ac : a - c ≠ 0
  bc : b - c ≠ 0
  hs : ∀ u v, TC u v = TC v u
  ht : ∀ u v, (TC u v).transpose = TC u v
  hp : ∀ u v x y, TC u v *ᵥ x ⬝ᵥ y = TC x y *ᵥ u ⬝ᵥ v
  cub : ∀ u, u ⬝ᵥ u = 1 → ∀ y, TC u u *ᵥ ((TC u u - a • 1) *ᵥ ((TC u u - b • 1) *ᵥ ((TC u u - c • 1) *ᵥ y))) = 0
  rk : ∀ u, (TC u u).rank ≤ 7
  ea : ∀ u, u ⬝ᵥ u = 1 → 11 ≤ (TC u u - a • 1).rank
  eb : ∀ u, u ⬝ᵥ u = 1 → 11 ≤ (TC u u - b • 1).rank
  ec : ∀ u, u ⬝ᵥ u = 1 → 11 ≤ (TC u u - c • 1).rank

namespace C3
variable {TC : VC →ₗ[ℂ] VC →ₗ[ℂ] MC} {a b c : ℂ} (C : C3 TC a b c)
include C

omit C in
lemma sh (A : MC) (μ ν : ℂ) {d : VC} (h : A *ᵥ d = μ • d) : (A - ν • 1) *ᵥ d = (μ - ν) • d := by
  rw [sub_mulVec, smul_mulVec, one_mulVec, h, sub_smul]

lemma nope {w u z : VC} (hw : w ⬝ᵥ w = 0) (hmax : ∀ v, v ⬝ᵥ v = 0 → (TC v v).rank ≤ (TC w w).rank) (hu : TC w w *ᵥ u = 0)
    (hz : z ⬝ᵥ z = 0) (hd : w ⬝ᵥ z ≠ 0) {μ : ℂ} (hμ : TC u u *ᵥ w = μ • w)
    (ss : ∀ d y : VC, TC u u *ᵥ y = d + μ • y → TC u u *ᵥ d = μ • d → d = 0)
    (hr : 11 ≤ (TC u u - μ • 1).rank) : False := by
  let W := LinearMap.ker (Matrix.of ![w, z]).mulVecLin
  let M : VC →ₗ[ℂ] VC :=
    { toFun := fun y => (2 : ℂ) • (TC w y *ᵥ u)
      map_add' := fun y y' => by rw [map_add, add_mulVec, smul_add]
      map_smul' := fun c y => by rw [map_smul, smul_mulVec, smul_comm]; rfl }
  have hx : ∀ y ∈ W, ∃ x, TC w w *ᵥ x = M y ∧ TC u u *ᵥ y ⬝ᵥ y - μ * (y ⬝ᵥ y) = x ⬝ᵥ TC w w *ᵥ x := by
    intro y hy
    obtain ⟨y1, y2⟩ := mem_two.1 hy
    obtain ⟨x, h1, h2⟩ := cone2 C.hs C.ht C.hp hw hmax hu (y := y) (z := (-(y ⬝ᵥ y) / (2 * (w ⬝ᵥ z))) • z) y1
      (by rw [dotProduct_smul, dotProduct_comm y z, y2, smul_zero]) (by rw [dotProduct_smul, smul_dotProduct, hz, smul_zero, smul_zero])
      (by rw [dotProduct_smul, smul_eq_mul]; field_simp; ring)
    refine ⟨x, h1, ?_⟩
    rw [← h2, hμ, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; field_simp; ring
  let g : W →ₗ[ℂ] LinearMap.range (TC w w).mulVecLin := (M ∘ₗ W.subtype).codRestrict _ fun y => by
    obtain ⟨x, h1, -⟩ := hx y y.2
    exact ⟨x, h1⟩
  have d1 := LinearMap.finrank_range_add_finrank_ker g
  have d2 : Module.finrank ℂ (LinearMap.range g) ≤ (TC w w).rank := Submodule.finrank_le _
  have d3 := C.rk w
  have d4 : 14 ≤ Module.finrank ℂ W := two_ker w z
  have d5 : (LinearMap.ker g).map W.subtype ≤ LinearMap.ker (TC u u - μ • 1).mulVecLin := by
    rintro _ ⟨⟨y, hy⟩, hy0, rfl⟩
    have My : M y = 0 := congrArg Subtype.val (show g ⟨y, hy⟩ = 0 from hy0)
    show (TC u u - μ • 1) *ᵥ y = 0
    obtain ⟨x0, k1, k2⟩ := hx y hy
    rw [k1, My, dotProduct_zero] at k2
    obtain ⟨y1, y2⟩ := mem_two.1 hy
    have St : ∀ x y : VC, TC u u *ᵥ x ⬝ᵥ y = x ⬝ᵥ TC u u *ᵥ y := sdC (C.ht u u)
    have o : ∀ y', w ⬝ᵥ y' = 0 → z ⬝ᵥ y' = 0 → ((TC u u - μ • 1) *ᵥ y) ⬝ᵥ y' = 0 := by
      intro y' h1 h2
      have hy' : y' ∈ W := mem_two.2 ⟨h1, h2⟩
      obtain ⟨x1, l1, l2⟩ := hx y' hy'
      obtain ⟨x2, l3, l4⟩ := hx (y + y') (W.add_mem hy hy')
      have e : TC w w *ᵥ x2 = TC w w *ᵥ x1 := by rw [l3, map_add, My, zero_add, l1]
      have e2 : x2 ⬝ᵥ TC w w *ᵥ x2 = x1 ⬝ᵥ TC w w *ᵥ x1 := by
        rw [e, ← sdC (C.ht w w), e, dotProduct_comm]
      rw [e2, ← l2] at l4
      simp only [mulVec_add, add_dotProduct, dotProduct_add] at l4
      rw [show TC u u *ᵥ y' ⬝ᵥ y = TC u u *ᵥ y ⬝ᵥ y' by rw [St, dotProduct_comm], dotProduct_comm y' y] at l4
      simp only [sub_mulVec, smul_mulVec, one_mulVec, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      linear_combination (1 / 2 : ℂ) * l4 - (1 / 2 : ℂ) * k2
    obtain ⟨d, hd'⟩ : ∃ d, d = (TC u u - μ • 1) *ᵥ y := ⟨_, rfl⟩
    rw [← hd'] at o ⊢
    have dd : d = TC u u *ᵥ y - μ • y := by rw [hd', sub_mulVec, smul_mulVec, one_mulVec]
    have dw : d ⬝ᵥ w = 0 := by
      rw [dd, sub_dotProduct, St, hμ, dotProduct_smul, smul_dotProduct, sub_self]
    have e := dec hw hz hd o dw
    have Ad : TC u u *ᵥ d = μ • d := by rw [e, mulVec_smul, hμ, smul_comm]
    exact ss d y (by rw [dd]; abel) Ad
  have d6 := Submodule.finrank_mono d5
  rw [Submodule.finrank_map_subtype_eq] at d6
  have d7 := rn (TC u u - μ • 1)
  omega

/-- A kernel of dimension at least nine contains a vector of nonzero square. -/
lemma noniso (w : VC) : ∃ x, TC w w *ᵥ x = 0 ∧ x ⬝ᵥ x ≠ 0 := by
  by_contra hh
  push Not at hh
  have h2 : ∀ x y, TC w w *ᵥ x = 0 → TC w w *ᵥ y = 0 → x ⬝ᵥ y = 0 := fun x y hx hy => by
    have := hh (x + y) (by rw [mulVec_add, hx, hy, add_zero])
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hh x hx, hh y hy, dotProduct_comm y x] at this
    linear_combination (1 / 2 : ℂ) * this
  obtain ⟨K, hK⟩ : ∃ K, K = LinearMap.ker (TC w w).mulVecLin := ⟨_, rfl⟩
  have r1 := rn (TC w w)
  have r2 := C.rk w
  rw [← hK] at r1
  obtain ⟨f, hf⟩ := K.exists_isCompl
  obtain ⟨N, hN⟩ : ∃ N : MC, N = LinearMap.toMatrix' (K.subtype ∘ₗ Submodule.linearProjOfIsCompl _ f hf) := ⟨_, rfl⟩
  have Nx : ∀ x, N *ᵥ x = (Submodule.linearProjOfIsCompl _ f hf x : VC) := fun x => by
    rw [hN, LinearMap.toMatrix'_mulVec]; rfl
  have NK : LinearMap.range N.mulVecLin = K := by
    refine le_antisymm ?_ fun v hv => ⟨v, ?_⟩
    · rintro _ ⟨x, rfl⟩
      show N *ᵥ x ∈ K
      rw [Nx]; exact Subtype.property _
    · show N *ᵥ v = v
      rw [Nx]; exact congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hf ⟨v, hv⟩)
  have m0 : ∀ x, TC w w *ᵥ (N *ᵥ x) = 0 := fun x => by
    have : N *ᵥ x ∈ K := by rw [← NK]; exact ⟨x, rfl⟩
    rw [hK] at this; exact this
  have NN : LinearMap.range N.mulVecLin ≤ LinearMap.ker N.transpose.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    show N.transpose *ᵥ (N *ᵥ x) = 0
    refine dotProduct_eq_zero _ fun y => ?_
    rw [mulVec_transpose, ← dotProduct_mulVec]
    exact h2 _ _ (m0 x) (m0 y)
  have l1 := Submodule.finrank_mono NN
  have l2 := rn N.transpose
  rw [Matrix.rank_transpose] at l2
  have l3 : N.rank = Module.finrank ℂ K := by rw [← NK]; rfl
  have l4 : Module.finrank ℂ (LinearMap.range N.mulVecLin) = N.rank := rfl
  omega

lemma max_case {w : VC} (hw : w ⬝ᵥ w = 0) (w0 : w ≠ 0) (hmax : ∀ v, v ⬝ᵥ v = 0 → (TC v v).rank ≤ (TC w w).rank) :
    ∃ u, u ⬝ᵥ u = 1 ∧ TC u u *ᵥ w = 0 := by
  obtain ⟨x, hx, hxx⟩ := C.noniso w
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (x ⬝ᵥ x) (n := 2) (by norm_num)
  have s0 : s ≠ 0 := by rintro rfl; exact hxx (by rw [← hs]; simp)
  obtain ⟨u, hu⟩ : ∃ u, u = s⁻¹ • x := ⟨_, rfl⟩
  have u1 : u ⬝ᵥ u = 1 := by
    rw [hu, smul_dotProduct, dotProduct_smul, ← hs, smul_eq_mul, smul_eq_mul]; field_simp
  have wu : TC w w *ᵥ u = 0 := by rw [hu, mulVec_smul, hx, smul_zero]
  obtain ⟨z, hz⟩ : ∃ z : VC, z = star w := ⟨_, rfl⟩
  have zz : z ⬝ᵥ z = 0 := by
    have := congrArg star hw
    rw [star_zero] at this
    rw [hz, ← this]; simp [dotProduct]
  have hd : w ⬝ᵥ z ≠ 0 := by
    rw [hz]; exact fun h => w0 (dotProduct_star_self_eq_zero.1 ((dotProduct_comm _ _).trans h))
  obtain ⟨v, hv⟩ : ∃ v, v = TC u u *ᵥ w := ⟨_, rfl⟩
  have e := dec (v := v) hw zz hd (fun y y1 y2 => by
      obtain ⟨x, h1, -⟩ := cone2 C.hs C.ht C.hp hw hmax wu (y := y) (z := (-(y ⬝ᵥ y) / (2 * (w ⬝ᵥ z))) • z) y1
        (by rw [dotProduct_smul, dotProduct_comm y z, y2, smul_zero]) (by rw [dotProduct_smul, smul_dotProduct, zz, smul_zero, smul_zero])
        (by rw [dotProduct_smul, smul_eq_mul]; field_simp; ring)
      have k := congrArg (fun q => q ⬝ᵥ u) h1
      simp only [smul_dotProduct, smul_eq_mul] at k
      rw [sdC (C.ht w w), wu, dotProduct_zero, C.hp w y u u] at k
      rw [hv]; linear_combination (-1 / 2 : ℂ) * k) (by rw [hv, C.hp u u w w, wu, zero_dotProduct])
  obtain ⟨l, hl⟩ : ∃ l, l = (v ⬝ᵥ z) / (w ⬝ᵥ z) := ⟨_, rfl⟩
  rw [← hl, hv] at e
  have ev : ∀ {d : VC} {μ : ℂ}, TC u u *ᵥ d = μ • d → TC u u *ᵥ ((TC u u - a • 1) *ᵥ ((TC u u - b • 1) *ᵥ ((TC u u - c • 1) *ᵥ d))) =
      ((μ - c) * ((μ - b) * ((μ - a) * μ))) • d := fun {d μ} h => by
    simp only [sh _ μ _ h, mulVec_smul, h, smul_smul, mul_assoc]
  have cb := C.cub u u1 w
  rw [ev e] at cb
  have cb2 := (smul_eq_zero.1 cb).resolve_right w0
  have ab := C.ab
  have ac := C.ac
  have bc := C.bc
  -- semisimplicity at a simple root
  have com : ∀ (d y : VC) (μ : ℂ), TC u u *ᵥ y = d + μ • y → ∀ ν, (TC u u - ν • 1) *ᵥ y = d + (μ - ν) • y := fun d y μ h ν => by
    rw [sub_mulVec, smul_mulVec, one_mulVec, h, sub_smul]; abel
  have ssg : ∀ (d y : VC) (μ : ℂ), TC u u *ᵥ y = d + μ • y → TC u u *ᵥ d = μ • d →
      ((μ - c) * ((μ - b) * ((μ - a) * μ))) = 0 →
      ((μ - b) * ((μ - a) * μ) + (μ - c) * ((μ - a) * μ) + (μ - c) * ((μ - b) * μ) + (μ - c) * ((μ - b) * (μ - a))) • d = 0 := fun d y μ h h' h0 => by
    have k := C.cub u u1 y
    simp only [com d y μ h, sh _ μ _ h', mulVec_add, mulVec_smul, h, h'] at k
    have h0' := congrArg (fun x : ℂ => x • y) h0
    linear_combination (norm := module) k - h0'
  rcases mul_eq_zero.1 cb2 with h | h
  · exfalso
    obtain rfl : l = c := sub_eq_zero.1 h
    refine C.nope hw hmax wu zz hd e (fun d y h1 h2 => ?_) (C.ec u u1)
    have k := ssg d y l h1 h2 (by rw [sub_self, zero_mul])
    refine (smul_eq_zero.1 k).resolve_left ?_
    have : (l - b) * ((l - a) * l) ≠ 0 := mul_ne_zero (fun h => bc (by linear_combination -h)) (mul_ne_zero (fun h => ac (by linear_combination -h)) C.c0)
    intro h; exact this (by linear_combination h)
  rcases mul_eq_zero.1 h with h | h
  · exfalso
    obtain rfl : l = b := sub_eq_zero.1 h
    refine C.nope hw hmax wu zz hd e (fun d y h1 h2 => ?_) (C.eb u u1)
    have k := ssg d y l h1 h2 (by ring)
    refine (smul_eq_zero.1 k).resolve_left ?_
    have : (l - c) * ((l - a) * l) ≠ 0 := mul_ne_zero bc (mul_ne_zero (fun h => ab (by linear_combination -h)) C.b0)
    intro h; exact this (by linear_combination h)
  rcases mul_eq_zero.1 h with h | h
  · exfalso
    obtain rfl : l = a := sub_eq_zero.1 h
    refine C.nope hw hmax wu zz hd e (fun d y h1 h2 => ?_) (C.ea u u1)
    have k := ssg d y l h1 h2 (by ring)
    refine (smul_eq_zero.1 k).resolve_left ?_
    have : (l - c) * ((l - b) * l) ≠ 0 := mul_ne_zero ac (mul_ne_zero ab C.a0)
    intro h; exact this (by linear_combination h)
  · rw [h, zero_smul] at e
    exact ⟨u, u1, e⟩

omit C in
lemma rk_sc (k : ℂ) (A : MC) : (k • A).rank ≤ A.rank := by
  have h : k • A = (k • (1 : MC)) * A := by rw [Matrix.smul_mul, Matrix.one_mul]
  rw [h]
  exact Matrix.rank_mul_le_right _ _

omit C in
/-- A polynomial that vanishes at the nonzero null vectors of maximal rank vanishes at each null vector. -/
lemma all (hs : ∀ u v, TC u v = TC v u) (f : MvPolynomial (Fin 16) ℝ)
    (h : ∀ w : VC, w ⬝ᵥ w = 0 → w ≠ 0 → (∀ v, v ⬝ᵥ v = 0 → (TC v v).rank ≤ (TC w w).rank) → MvPolynomial.aeval w f = 0)
    (w0 : VC) (h0 : w0 ⬝ᵥ w0 = 0) : MvPolynomial.aeval w0 f = 0 := by
  have ne : ∃ v : VC, v ⬝ᵥ v = 0 ∧ v ≠ 0 := by
    refine ⟨Pi.single 0 1 + Complex.I • Pi.single 1 1, ?_, fun h => ?_⟩
    · simp [add_dotProduct, dotProduct_add]
    · have := congrFun h 0; simp at this
  obtain ⟨⟨w, hw, wn⟩, -, hm⟩ := (measure fun v : {v : VC // v ⬝ᵥ v = 0 ∧ v ≠ 0} => 16 - (TC v v).rank).wf.has_min Set.univ ⟨⟨ne.choose, ne.choose_spec⟩, trivial⟩
  have le16 : ∀ v : VC, (TC v v).rank ≤ 16 := fun v => Matrix.rank_le_width (TC v v)
  have hmax : ∀ v, v ⬝ᵥ v = 0 → (TC v v).rank ≤ (TC w w).rank := fun v hv => by
    by_cases v0 : v = 0
    · subst v0; simp
    have h1 : ¬ (16 - (TC v v).rank < 16 - (TC w w).rank) := hm ⟨v, hv, v0⟩ trivial
    have := le16 v
    have := le16 w
    omega
  obtain ⟨e, e1, e2, e3⟩ : ∃ e, w ⬝ᵥ e = 0 ∧ e ⬝ᵥ w0 = 0 ∧ e ⬝ᵥ e + 2 * (w ⬝ᵥ w0) = 0 := by
    by_cases hd : w ⬝ᵥ w0 = 0
    · exact ⟨0, by simp, by simp, by simp [hd]⟩
    obtain ⟨y, y1, y2, y3⟩ : ∃ y, w ⬝ᵥ y = 0 ∧ w0 ⬝ᵥ y = 0 ∧ y ⬝ᵥ y ≠ 0 := by
      by_contra hh
      push Not at hh
      obtain ⟨y, hy, yn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker (Matrix.of ![w, w0]).mulVecLin) (by
        intro h
        have := two_ker w w0
        rw [h, finrank_bot] at this; omega)
      obtain ⟨y1, y2⟩ := mem_two.1 hy
      have := dec (v := y) hw h0 hd (fun y' h1 h2 => by
        have k := hh (y + y') (by rw [dotProduct_add, y1, h1, add_zero]) (by rw [dotProduct_add, y2, h2, add_zero])
        rw [add_dotProduct, dotProduct_add, dotProduct_add, hh y y1 y2, hh y' h1 h2, dotProduct_comm y' y] at k
        linear_combination (1 / 2 : ℂ) * k) (by rw [dotProduct_comm]; exact y1)
      rw [dotProduct_comm y w0, y2, zero_div, zero_smul] at this
      exact yn this
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-(2 * (w ⬝ᵥ w0)) / (y ⬝ᵥ y)) (n := 2) (by norm_num)
    refine ⟨s • y, by rw [dotProduct_smul, y1, smul_zero], by rw [smul_dotProduct, dotProduct_comm, y2, smul_zero], ?_⟩
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, hs]; field_simp; ring
  let γ : ℝ → VC := fun t => w + (t : ℂ) • e + ((t : ℂ) * t) • w0
  have g0 : ∀ t, γ t ⬝ᵥ γ t = 0 := fun t => by
    simp only [γ, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hw, e1, e2, h0, dotProduct_comm e w, dotProduct_comm w0 w, dotProduct_comm w0 e,
      smul_eq_mul]
    linear_combination ((t : ℂ) * t) * e3
  have hc : Continuous fun t : ℝ => TC (γ t) (γ t) := by
    simp only [γ, cexp hs]
    fun_prop
  have hγ : Continuous γ := by fun_prop
  have ev := rank_lowerC (fun t => TC (γ t) (γ t)) hc
  have g00 : γ 0 = w := by simp [γ]
  have A0 : TC (γ 0) (γ 0) = TC w w := by rw [g00]
  have ev2 : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ≠ 0 := (hγ.tendsto 0).eventually (isOpen_ne.mem_nhds (by rw [g00]; exact wn))
  let P : Polynomial ℂ := MvPolynomial.aeval (fun i => Polynomial.C (w i) * Polynomial.X ^ 2 + Polynomial.C (e i) * Polynomial.X + Polynomial.C (w0 i)) f
  have hP : ∀ s : ℂ, P.eval s = MvPolynomial.aeval ((s ^ 2) • w + s • e + w0) f := fun s => by
    have h1 := MvPolynomial.map_aeval (fun i => Polynomial.C (w i) * Polynomial.X ^ 2 + Polynomial.C (e i) * Polynomial.X + Polynomial.C (w0 i)) (Polynomial.evalRingHom s) f
    rw [show P.eval s = Polynomial.evalRingHom s P from rfl, h1, MvPolynomial.aeval_def, MvPolynomial.coe_eval₂Hom]
    congr 1
    · ext r; simp
    · funext i; simp; ring
  have van : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t ≠ 0 → P.eval ((t : ℂ)⁻¹) = 0 := by
    filter_upwards [ev, ev2] with t ht hn t0
    rw [A0] at ht
    have tc : (t : ℂ) ≠ 0 := by exact_mod_cast t0
    have e' : (((t : ℂ)⁻¹) ^ 2) • w + ((t : ℂ)⁻¹) • e + w0 = (((t : ℂ)⁻¹) ^ 2) • γ t := by
      simp only [γ, smul_add, smul_smul]
      congr 2
      · congr 1; field_simp
      · rw [show ((t : ℂ)⁻¹) ^ 2 * ((t : ℂ) * t) = 1 by field_simp, one_smul]
    rw [hP, e']
    have k0 : ((t : ℂ)⁻¹) ^ 2 ≠ 0 := pow_ne_zero _ (inv_ne_zero tc)
    refine h _ (by rw [smul_dotProduct, dotProduct_smul, g0, smul_zero, smul_zero]) (smul_ne_zero k0 hn) fun v hv => ((hmax v hv).trans ht).trans ?_
    have : TC (γ t) (γ t) = ((((t : ℂ)⁻¹) ^ 2)⁻¹ * (((t : ℂ)⁻¹) ^ 2)⁻¹) • TC ((((t : ℂ)⁻¹) ^ 2) • γ t) ((((t : ℂ)⁻¹) ^ 2) • γ t) := by
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, smul_smul]
      rw [show (((t : ℂ)⁻¹) ^ 2)⁻¹ * (((t : ℂ)⁻¹) ^ 2)⁻¹ * ((t : ℂ)⁻¹) ^ 2 * ((t : ℂ)⁻¹) ^ 2 = 1 by field_simp, one_smul]
    conv_lhs => rw [this]
    exact rk_sc _ _
  have P0 : P = 0 := by
    have hinf : ({t : ℝ | t ≠ 0 → P.eval ((t : ℂ)⁻¹) = 0} \ {0}).Infinite := (infinite_of_mem_nhds (0 : ℝ) van).diff (Set.finite_singleton 0)
    refine Polynomial.eq_zero_of_infinite_isRoot _ ((hinf.image (f := fun t : ℝ => ((t : ℂ)⁻¹)) (fun x _ y _ hxy => by
      exact_mod_cast inv_injective hxy)).mono ?_)
    rintro _ ⟨t, ⟨ht, h2⟩, rfl⟩
    exact ht h2
  have := hP 0
  rw [P0] at this
  simpa using this.symm
end C3
end m4
end

section
open Matrix OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B
section m5
variable (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16)

lemma TRm {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (u v : Fin 16 → R) :
    (TR T R u v).map φ = TR T S (φ ∘ u) (φ ∘ v) := by
  ext i j; exact TRn T φ u v i j

/-- The operator shifted by a multiple of the squared norm. -/
private def SH (R : Type) [CommRing R] [Algebra ℝ R] (b : ℝ) (u : Fin 16 → R) : Matrix (Fin 16) (Fin 16) R :=
  TR T R u u - (algebraMap ℝ R b * (u ⬝ᵥ u)) • 1

lemma SHm {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (b : ℝ) (u : Fin 16 → R) :
    (SH T R b u).map φ = SH T S b (φ ∘ u) := by
  ext i j
  simp only [SH, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul, AlgHom.commutes, dpn, TRn, Matrix.one_apply, apply_ite φ, map_one, map_zero]

/-- The numerator of the projection. -/
private def FF (R : Type) [CommRing R] [Algebra ℝ R] (b c : ℝ) (u : Fin 16 → R) : Matrix (Fin 16) (Fin 16) R :=
  TR T R u u * (SH T R b u * SH T R c u)

lemma FFm {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (b c : ℝ) (u : Fin 16 → R) :
    (FF T R b c u).map φ = FF T S b c (φ ∘ u) := by
  have h : ∀ X Y : Matrix (Fin 16) (Fin 16) R, (X * Y).map φ = X.map φ * Y.map φ := fun X Y => by
    ext i j; simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  rw [FF, h, h, TRm, SHm, SHm, FF]

/-- The derivative applied to a vector. -/
private def LR (R : Type) [CommRing R] [Algebra ℝ R] (u : Fin 16 → R) : (Fin 16 → R) →ₗ[R] Matrix (Fin 16) (Fin 16) R where
  toFun w := Matrix.of fun i j => 2 * (TR T R u (Pi.single j 1) *ᵥ w) i
  map_add' w w' := by ext i j; simp only [of_apply, mulVec_add, Pi.add_apply, Matrix.add_apply]; ring
  map_smul' r w := by ext i j; simp only [of_apply, mulVec_smul, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma LRm {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (u w : Fin 16 → R) :
    (LR T R u w).map φ = LR T S (φ ∘ u) (φ ∘ w) := by
  ext i j
  have e : φ ∘ (Pi.single j 1 : Fin 16 → R) = Pi.single j 1 := by
    funext k; simp only [Function.comp_apply, Pi.single_apply, apply_ite φ, map_one, map_zero]
  have := congrFun (mvn T φ u (Pi.single j 1) w) i
  rw [e, Function.comp_apply] at this
  simp only [LR, LinearMap.coe_mk, AddHom.coe_mk, Matrix.map_apply, of_apply, map_mul, map_ofNat, this]

/-- The kernel component. -/
private def kv (R : Type) [CommRing R] [Algebra ℝ R] (a b c : ℝ) (u z : Fin 16 → R) : Fin 16 → R :=
  SH T R a u *ᵥ (SH T R b u *ᵥ (SH T R c u *ᵥ z))

lemma mvm {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (M : Matrix (Fin 16) (Fin 16) R) (z : Fin 16 → R) :
    φ ∘ (M *ᵥ z) = M.map φ *ᵥ (φ ∘ z) := by
  ext i; simp only [Function.comp_apply, mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]

lemma kvm {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (a b c : ℝ) (u z : Fin 16 → R) :
    φ ∘ kv T R a b c u z = kv T S a b c (φ ∘ u) (φ ∘ z) := by
  rw [kv, mvm, mvm, mvm, SHm, SHm, SHm, kv]

variable {T}

lemma SHr (b : ℝ) (u : V16) : SH T ℝ b u = T u u - (b * (u ⬝ᵥ u)) • 1 := by rw [SH, TRr]; rfl
lemma SHs (b ρ : ℝ) {v : V16} (hv : v ⬝ᵥ v = 1) : SH T ℝ b (ρ • v) = (ρ * ρ) • (T v v - b • 1) := by
  rw [SHr, Dat.hTs, Dat.hnn ρ hv, smul_sub, smul_smul, mul_comm b]
lemma FFr (b c : ℝ) (u : V16) : FF T ℝ b c u = T u u * ((T u u - (b * (u ⬝ᵥ u)) • 1) * (T u u - (c * (u ⬝ᵥ u)) • 1)) := by
  rw [FF, SHr, SHr, TRr]
lemma FFs (b c ρ : ℝ) {v : V16} (hv : v ⬝ᵥ v = 1) : FF T ℝ b c (ρ • v) = (ρ * ρ) ^ 3 • (T v v * ((T v v - b • 1) * (T v v - c • 1))) := by
  rw [FF, SHs _ _ hv, SHs _ _ hv, TRr, Dat.hTs]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
lemma LRr (u w : V16) : LR T ℝ u w = Dat.Lm T u w := by
  ext i j; simp only [LR, Dat.Lm, LinearMap.coe_mk, AddHom.coe_mk, of_apply, TRr]

/-- The trace of the numerator. -/
lemma trX {a b c : ℝ} {P Q R : V16 → M16} {p : ℕ} (h : ∀ u : V16, u ⬝ᵥ u = 1 → Tr a b c (T u u) (P u) (Q u) (R u))
    (ht : ∀ u : V16, u ⬝ᵥ u = 1 → (P u).trace = (p : ℝ)) (u : V16) : (FF T ℝ b c u).trace = a * (a - b) * (a - c) * p * (u ⬝ᵥ u) ^ 3 := by
  by_cases h0 : u = 0
  · subst h0; simp [FFr]
  obtain ⟨ρ, v, -, hv, rfl⟩ := normalize h0
  rw [FFs _ _ _ hv, (h v hv).cub, smul_smul, trace_smul, ht v hv, Dat.hnn ρ hv, smul_eq_mul]; ring

namespace Tr
variable {a b c : ℝ} {J P Q R : M16} (t : Tr a b c J P Q R)
include t
lemma perm2 : Tr b a c J Q P R := ⟨t.s2, t.s1, t.s3, t.i2, t.i1, t.i3, t.o21, t.o12, t.o23, t.o32, t.o13, t.o31, by rw [t.hJ]; abel⟩
lemma perm3 : Tr c a b J R P Q := ⟨t.s3, t.s1, t.s2, t.i3, t.i1, t.i2, t.o31, t.o13, t.o32, t.o23, t.o12, t.o21, by rw [t.hJ]; abel⟩
lemma full : J * ((J - a • 1) * ((J - b • 1) * (J - c • 1))) = 0 := by
  have e : J * ((J - a • 1) * ((J - b • 1) * (J - c • 1))) = (J - a • 1) * (J * ((J - b • 1) * (J - c • 1))) := by
    simp only [← Matrix.mul_assoc]; congr 2
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  rw [e, t.cub, Matrix.mul_smul, Matrix.sub_mul, t.JP, Matrix.smul_mul, Matrix.one_mul, sub_self, smul_zero]
end Tr

namespace D3
variable {a b c : ℝ} {p q r : ℕ} {P Q R : V16 → M16} (D : D3 T a b c p q r P Q R)
include D

lemma fullR (u : V16) : TR T ℝ u u * (SH T ℝ a u * (SH T ℝ b u * SH T ℝ c u)) = 0 := by
  by_cases h0 : u = 0
  · subst h0; simp [TRr]
  obtain ⟨ρ, v, -, hv, rfl⟩ := normalize h0
  rw [SHs _ _ hv, SHs _ _ hv, SHs _ _ hv, TRr, Dat.hTs]
  simp only [Matrix.smul_mul, Matrix.mul_smul, (D.tr v hv).full, smul_zero]

/-- The kernel identity as a polynomial identity. -/
lemma idR (u z : V16) : (a ^ 2 * (u ⬝ᵥ u) ^ 4) • FF T ℝ b c (kv T ℝ a b c u z) =
    ((kv T ℝ a b c u z ⬝ᵥ kv T ℝ a b c u z) ^ 2) • ((LR T ℝ u (kv T ℝ a b c u z)).transpose * FF T ℝ b c u * LR T ℝ u (kv T ℝ a b c u z)) := by
  obtain ⟨w, hw⟩ : ∃ w, w = kv T ℝ a b c u z := ⟨_, rfl⟩
  have kw : T u u *ᵥ w = 0 := by
    have := congrArg (fun M => M *ᵥ z) (D.fullR u)
    rw [hw, kv]; simpa only [← mulVec_mulVec, TRr, zero_mulVec] using this
  rw [← hw]
  by_cases h0 : u = 0
  · subst h0; simp [FFr, LRr]
  obtain ⟨ρ, v, hr0, hv, rfl⟩ := normalize h0
  have kv : T v v *ᵥ w = 0 := by
    rw [Dat.hTs, smul_mulVec] at kw
    exact (smul_eq_zero.1 kw).resolve_left (mul_ne_zero hr0 hr0)
  have Ls : Dat.Lm T (ρ • v) w = ρ • Dat.Lm T v w := mext fun y => by
    rw [Dat.Lspec, smul_mulVec, Dat.Lspec, map_smul, LinearMap.smul_apply, smul_mulVec, smul_comm]
  rw [FFr, D.rigP hv kv, FFs _ _ _ hv, (D.tr v hv).cub, LRr, Ls, Dat.hnn ρ hv]
  simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  have := D.ha.ne
  field_simp
end D3
end m5
end

section
open Matrix OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B
section m5b
lemma minor8 (N : MC) (h : 8 ≤ N.rank) :
    ∃ (L : Matrix (Fin 8) (Fin 16) ℂ) (Q : Matrix (Fin 16) (Fin 8) ℂ), (L * N * Q).det ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := ℂ) (M := LinearMap.range N.mulVecLin) h
  choose r hr using fun i => (f i).2
  let Q : Matrix (Fin 16) (Fin 8) ℂ := Matrix.of fun j i => r i j
  have hc : (N * Q).col = fun i => ((f i : LinearMap.range N.mulVecLin) : Fin 16 → ℂ) := by
    ext i a
    rw [← hr i]; rfl
  have li : LinearIndependent ℂ (N * Q).col := by
    rw [hc]
    exact hf.map' (LinearMap.range N.mulVecLin).subtype (Submodule.ker_subtype _)
  have inj : Function.Injective (N * Q).mulVecLin := Matrix.mulVec_injective_iff.2 li
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (N * Q).mulVecLin (LinearMap.ker_eq_bot.2 inj)
  refine ⟨LinearMap.toMatrix' g, Q, ?_⟩
  have : LinearMap.toMatrix' g * N * Q = 1 := by
    rw [Matrix.mul_assoc]
    have := congrArg LinearMap.toMatrix' hg
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] at this
    rw [← this]; congr 1
    exact (LinearMap.toMatrix'_toLin' (N * Q)).symm
  rw [this, det_one]; exact one_ne_zero

/-- The rank bound extends to complex vectors. -/
lemma D3.no8 {T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16} {a b c : ℝ} {p q r : ℕ} {P Q R : V16 → M16} (D : D3 T a b c p q r P Q R) (u : VC)
    (h : 8 ≤ (TR T ℂ u u).rank) : False := by
  obtain ⟨L, K, hLK⟩ := minor8 (TR T ℂ u u) h
  apply hLK
  exact trans (ι := Fin 16 ⊕ ((Fin 8 × Fin 16) ⊕ (Fin 16 × Fin 8))) (fun R _ _ x =>
      ((Matrix.of fun i j => x (Sum.inr (Sum.inl (i, j)))) * TR T R (fun i => x (Sum.inl i)) (fun i => x (Sum.inl i)) *
        (Matrix.of fun i j => x (Sum.inr (Sum.inr (i, j)))) : Matrix (Fin 8) (Fin 8) R).det)
    (fun R S _ _ _ _ φ x => by
      rw [AlgHom.map_det]
      congr 1
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, TRn, of_apply]
      rfl)
    (fun x => by
      simp only [TRr]
      by_contra hd
      have h1 := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd))
      rw [Fintype.card_fin] at h1
      have h2 := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right (Matrix.of fun i j => x (Sum.inr (Sum.inl (i, j))) : Matrix (Fin 8) (Fin 16) ℝ)
        (T (fun i => x (Sum.inl i)) (fun i => x (Sum.inl i)))) |> (h1.symm.le.trans ·)
      by_cases h0 : (fun i => x (Sum.inl i) : V16) = 0
      · rw [h0] at h2; simp at h2
      · rw [D.hr _ h0] at h2; omega)
    (Sum.elim u (Sum.elim (fun i => L i.1 i.2) fun i => K i.1 i.2))
end m5b
end

section
open Matrix OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B Topology Filter
section m6

/-- Lower bound of the rank after a shift by one of three eigenvalues. -/
lemma shift3 {A : MC} {a b c : ℂ} (k0 : a * (a - b) * (a - c) ≠ 0) (hc : A * ((A - a • 1) * ((A - b • 1) * (A - c • 1))) = 0) {p : ℕ} (hp : p ≤ 5)
    (ht : (A * ((A - b • 1) * (A - c • 1))).trace = a * (a - b) * (a - c) * p) : 11 ≤ (A - a • 1).rank := by
  obtain ⟨k, hk⟩ : ∃ k, k = a * (a - b) * (a - c) := ⟨_, rfl⟩
  rw [← hk] at k0 ht
  obtain ⟨F, hF⟩ : ∃ F, F = A * ((A - b • 1) * (A - c • 1)) := ⟨_, rfl⟩
  rw [← hF] at ht
  have h1 : A * F = a • F := by
    have e : A * F - a • F = A * ((A - a • 1) * ((A - b • 1) * (A - c • 1))) := by
      rw [hF]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one]
      module
    rw [hc] at e; exact sub_eq_zero.1 e
  have sh : ∀ z : ℂ, (A - z • 1) * F = (a - z) • F := fun z => by
    rw [Matrix.sub_mul, h1, Matrix.smul_mul, Matrix.one_mul, sub_smul]
  have h2 : F * F = k • F := by
    conv_lhs => arg 1; rw [hF]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, sh, Matrix.mul_smul, sh, Matrix.mul_smul, Matrix.mul_smul, h1, smul_smul, smul_smul, hk]; congr 1; ring
  obtain ⟨E, hE⟩ : ∃ E, E = k⁻¹ • F := ⟨_, rfl⟩
  have hi : E * E = E := by
    rw [hE, Matrix.smul_mul, Matrix.mul_smul, h2, smul_smul, smul_smul]; congr 1; field_simp
  have tE : E.trace = (p : ℂ) := by rw [hE, trace_smul, ht, smul_eq_mul]; field_simp
  have r1 := rk_idem hi tE
  have e1 : (1 : MC) - E = (A - a • 1) * ((-k⁻¹) • (A * A + (a - b - c) • A + (a ^ 2 - (b + c) * a + b * c) • 1)) := by
    rw [hE, hF]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    have e0 : (1 : MC) = (k⁻¹ * (a * (a - b) * (a - c))) • 1 := by rw [← hk, inv_mul_cancel₀ k0, one_smul]
    conv_lhs => arg 1; rw [e0]
    module
  have r2 : (1 : MC).rank ≤ ((1 : MC) - E).rank + E.rank := by
    conv_lhs => rw [show (1 : MC) = (1 - E) + E by abel]
    rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [Matrix.rank_one, Fintype.card_fin, r1, e1] at r2
  have := Matrix.rank_mul_le_left (A - a • 1) ((-k⁻¹) • (A * A + (a - b - c) • A + (a ^ 2 - (b + c) * a + b * c) • 1))
  omega

lemma SHc {T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16} (b : ℝ) {u : VC} (hu : u ⬝ᵥ u = 1) : SH T ℂ b u = TR T ℂ u u - (b : ℂ) • 1 := by
  rw [SH, hu, mul_one]; rfl

namespace D3
variable {T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16} {a b c : ℝ} {p q r : ℕ} {P Q R : V16 → M16} (D : D3 T a b c p q r P Q R)
include D

omit D in
lemma trC {a b c : ℝ} {P Q R : V16 → M16} {p : ℕ} (h : ∀ u : V16, u ⬝ᵥ u = 1 → Tr a b c (T u u) (P u) (Q u) (R u))
    (ht : ∀ u : V16, u ⬝ᵥ u = 1 → (P u).trace = (p : ℝ)) {u : VC} (hu : u ⬝ᵥ u = 1) :
    (TR T ℂ u u * ((TR T ℂ u u - (b : ℂ) • 1) * (TR T ℂ u u - (c : ℂ) • 1))).trace = (a : ℂ) * (a - b) * (a - c) * p := by
  have := trans (ι := Fin 16) (fun R _ _ x => (FF T R b c x).trace - algebraMap ℝ R (a * (a - b) * (a - c) * p) * (x ⬝ᵥ x) ^ 3)
    (fun R S _ _ _ _ φ x => by
      rw [map_sub, map_mul, AlgHom.commutes, map_pow, dpn, ← FFm]
      simp only [Matrix.trace, Matrix.diag, map_sum, Matrix.map_apply])
    (fun x => by rw [trX h ht x]; simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring) u
  rw [FF, SHc _ hu, SHc _ hu, hu] at this
  simp only [Complex.coe_algebraMap] at this
  push_cast at this
  linear_combination this

lemma mkC : C3 (TR T ℂ) (a : ℂ) (b : ℂ) (c : ℂ) := by
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast D.ha.ne
  have hb : (b : ℂ) ≠ 0 := by exact_mod_cast D.hb.ne'
  have hc : (c : ℂ) ≠ 0 := by exact_mod_cast D.hc.ne'
  have hab : (a : ℂ) - b ≠ 0 := by
    have : a - b ≠ 0 := by have := D.ha; have := D.hb; intro h; linarith
    exact_mod_cast this
  have hac : (a : ℂ) - c ≠ 0 := by
    have : a - c ≠ 0 := by have := D.ha; have := D.hc; intro h; linarith
    exact_mod_cast this
  have hbc : (b : ℂ) - c ≠ 0 := by
    have : b - c ≠ 0 := sub_ne_zero.2 D.bc
    exact_mod_cast this
  have hba : (b : ℂ) - a ≠ 0 := fun h => hab (by linear_combination -h)
  have hca : (c : ℂ) - a ≠ 0 := fun h => hac (by linear_combination -h)
  have hcb : (c : ℂ) - b ≠ 0 := fun h => hbc (by linear_combination -h)
  have ht : ∀ u v, (TR T ℂ u v).transpose = TR T ℂ u v := fun u v => by
    ext l m
    simp only [transpose_apply, TRa]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← congrFun (congrFun (D.ht (Pi.single i 1) (Pi.single k 1)) l) m, transpose_apply]
  have cubG : ∀ {a b c : ℝ} (_ : ∀ u : V16, TR T ℝ u u * (SH T ℝ a u * (SH T ℝ b u * SH T ℝ c u)) = 0) (u : VC), u ⬝ᵥ u = 1 →
      TR T ℂ u u * ((TR T ℂ u u - (a : ℂ) • 1) * ((TR T ℂ u u - (b : ℂ) • 1) * (TR T ℂ u u - (c : ℂ) • 1))) = 0 := by
    intro a b c h u hu
    ext l m
    have := trans (ι := Fin 16) (fun R _ _ x => (TR T R x x * (SH T R a x * (SH T R b x * SH T R c x))) l m)
      (fun R S _ _ _ _ φ x => by
        rw [← TRm T φ, ← SHm T φ, ← SHm T φ, ← SHm T φ]
        simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply])
      (fun x => by rw [h x]; rfl) u
    rw [SHc _ hu, SHc _ hu, SHc _ hu] at this
    exact this
  have qr := D.qr
  have hp5 := D.hp5
  have f1 := D.fullR
  have f2 : ∀ u : V16, TR T ℝ u u * (SH T ℝ b u * (SH T ℝ a u * SH T ℝ c u)) = 0 := fun u => by
    by_cases h0 : u = 0
    · subst h0; simp [TRr]
    obtain ⟨ρ, v, -, hv, rfl⟩ := normalize h0
    rw [SHs _ _ hv, SHs _ _ hv, SHs _ _ hv, TRr, Dat.hTs]
    simp only [Matrix.smul_mul, Matrix.mul_smul, (D.tr v hv).perm2.full, smul_zero]
  have f3 : ∀ u : V16, TR T ℝ u u * (SH T ℝ c u * (SH T ℝ a u * SH T ℝ b u)) = 0 := fun u => by
    by_cases h0 : u = 0
    · subst h0; simp [TRr]
    obtain ⟨ρ, v, -, hv, rfl⟩ := normalize h0
    rw [SHs _ _ hv, SHs _ _ hv, SHs _ _ hv, TRr, Dat.hTs]
    simp only [Matrix.smul_mul, Matrix.mul_smul, (D.tr v hv).perm3.full, smul_zero]
  refine ⟨ha, hb, hc, hab, hac, hbc, fun u v => ?_, ht, fun u v x y => ?_, fun u hu y => ?_, fun u => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · ext l m
    rw [TRa, TRa, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [D.hs (Pi.single k 1) (Pi.single i 1), mul_comm (u k)]
  · have := trans (ι := Fin 4 × Fin 16) (fun R _ _ x => (TR T R (fun i => x (0, i)) (fun i => x (1, i)) *ᵥ fun i => x (2, i)) ⬝ᵥ (fun i => x (3, i)) -
        (TR T R (fun i => x (2, i)) (fun i => x (3, i)) *ᵥ fun i => x (0, i)) ⬝ᵥ (fun i => x (1, i)))
      (fun R S _ _ _ _ φ x => by simp only [map_sub, dpn, mvn]; rfl)
      (fun x => by simp only [TRr]; rw [D.hp, sub_self]) (fun i => (![u, v, x, y] : Fin 4 → VC) i.1 i.2)
    exact sub_eq_zero.1 this
  · simp only [mulVec_mulVec]
    rw [cubG f1 u hu, zero_mulVec]
  · by_contra hh
    have h8 : 8 ≤ (TR T ℂ u u).rank := by omega
    exact D.no8 u h8
  · exact shift3 (mul_ne_zero (mul_ne_zero ha hab) hac) (cubG f1 u hu) (p := p) hp5 (trC D.tr D.t1 hu)
  · exact shift3 (mul_ne_zero (mul_ne_zero hb hba) hbc) (cubG f2 u hu) (p := q) (by omega) (trC (fun v hv => (D.tr v hv).perm2) D.t2 hu)
  · exact shift3 (mul_ne_zero (mul_ne_zero hc hca) hcb) (cubG f3 u hu) (p := r) (by omega) (trC (fun v hv => (D.tr v hv).perm3) D.t3 hu)
end D3
end m6
end

section
open Matrix OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B Topology Filter
open scoped ComplexOrder
section m7
namespace D3
variable {T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16} {a b c : ℝ} {p q r : ℕ} {P Q R : V16 → M16} (D : D3 T a b c p q r P Q R)
include D

lemma idC (C : C3 (TR T ℂ) (a : ℂ) (b : ℂ) (c : ℂ)) {u w : VC} (hu : u ⬝ᵥ u = 1) (hk : TR T ℂ u u *ᵥ w = 0) (l i : Fin 16) :
    (a : ℂ) ^ 2 * FF T ℂ b c w l i = (w ⬝ᵥ w) ^ 2 * ((LR T ℂ u w).transpose * FF T ℂ b c u * LR T ℂ u w) l i := by
  obtain ⟨z, hz⟩ : ∃ z, z = (-((a : ℂ) * b * c))⁻¹ • w := ⟨_, rfl⟩
  have k0 : (-((a : ℂ) * b * c)) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (mul_ne_zero C.a0 C.b0) C.c0)
  have sh : ∀ (s : ℝ) (t : ℂ), SH T ℂ s u *ᵥ (t • w) = (-(s : ℂ) * t) • w := fun s t => by
    rw [SH, sub_mulVec, mulVec_smul, hk, smul_zero, hu, smul_mulVec, one_mulVec, smul_smul, mul_one, zero_sub, ← neg_smul, neg_mul]; rfl
  have wz : kv T ℂ a b c u z = w := by
    rw [kv, hz, sh, sh, sh]
    have e : -(a : ℂ) * (-(b : ℂ) * (-(c : ℂ) * (-((a : ℂ) * b * c))⁻¹)) = 1 := by
      rw [show -(a : ℂ) * (-(b : ℂ) * (-(c : ℂ) * (-((a : ℂ) * b * c))⁻¹)) = (-((a : ℂ) * b * c)) * (-((a : ℂ) * b * c))⁻¹ by ring]
      exact mul_inv_cancel₀ k0
    rw [e, one_smul]
  have := trans (ι := Fin 2 × Fin 16) (fun R _ _ x =>
      (algebraMap ℝ R (a ^ 2) * ((fun i => x (0, i)) ⬝ᵥ (fun i => x (0, i))) ^ 4) * FF T R b c (kv T R a b c (fun i => x (0, i)) (fun i => x (1, i))) l i -
      ((kv T R a b c (fun i => x (0, i)) (fun i => x (1, i)) ⬝ᵥ kv T R a b c (fun i => x (0, i)) (fun i => x (1, i))) ^ 2) *
        ((LR T R (fun i => x (0, i)) (kv T R a b c (fun i => x (0, i)) (fun i => x (1, i)))).transpose * FF T R b c (fun i => x (0, i)) *
          LR T R (fun i => x (0, i)) (kv T R a b c (fun i => x (0, i)) (fun i => x (1, i)))) l i)
    (fun R S _ _ _ _ φ x => by
      have e0 : (φ ∘ fun i => x (0, i)) = fun i => (φ ∘ x) (0, i) := rfl
      have e1 : (φ ∘ fun i => x (1, i)) = fun i => (φ ∘ x) (1, i) := rfl
      rw [← e0, ← e1, ← kvm T φ, ← FFm T φ, ← FFm T φ, ← LRm T φ]
      simp only [map_sub, map_mul, map_pow, AlgHom.commutes, dpn, Matrix.mul_apply, map_sum, Matrix.map_apply, Matrix.transpose_apply])
    (fun x => by
      have := congrFun (congrFun (D.idR (fun i => x (0, i)) (fun i => x (1, i))) l) i
      simp only [Matrix.smul_apply, smul_eq_mul] at this
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      rw [this, sub_self]) (fun i => (![u, z] : Fin 2 → VC) i.1 i.2)
  have e0 : (fun i => (![u, z] : Fin 2 → VC) 0 i) = u := rfl
  have e1 : (fun i => (![u, z] : Fin 2 → VC) 1 i) = z := rfl
  simp only [e0, e1, wz, hu, one_pow, mul_one, Complex.coe_algebraMap] at this
  push_cast at this
  exact sub_eq_zero.1 this

theorem fin (C : C3 (TR T ℂ) (a : ℂ) (b : ℂ) (c : ℂ)) : ∃ B : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ u : V16, u ⬝ᵥ u = 1 → ∀ l i,
    FF T ℝ b c u l i = ∑ j, ∑ k, u j * u k * B l i j k := by
  have ex : ∀ l i, ∃ B : Fin 16 → Fin 16 → ℝ, ∀ u : V16, u ⬝ᵥ u = 1 → FF T ℝ b c u l i = ∑ j, ∑ k, u j * u k * B j k := by
    intro l i
    obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (Fin 16) ℝ, f = FF T (MvPolynomial (Fin 16) ℝ) b c MvPolynomial.X l i := ⟨_, rfl⟩
    have ev : ∀ {S : Type} [CommRing S] [Algebra ℝ S] (z : Fin 16 → S), MvPolynomial.aeval z f = FF T S b c z l i := by
      intro S _ _ z
      have e : (MvPolynomial.aeval z : MvPolynomial (Fin 16) ℝ →ₐ[ℝ] S) ∘ MvPolynomial.X = z := funext fun i => MvPolynomial.aeval_X z i
      have := congrFun (congrFun (FFm T (MvPolynomial.aeval z : MvPolynomial (Fin 16) ℝ →ₐ[ℝ] S) b c MvPolynomial.X) l) i
      rw [e, Matrix.map_apply, ← hf] at this
      exact this
    have er : ∀ u : V16, MvPolynomial.eval u f = FF T ℝ b c u l i := fun u => ev u
    have a2 : (a : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ C.a0
    have s1 : ∀ z : VC, z ⬝ᵥ z = 0 → MvPolynomial.aeval z f = 0 := C3.all C.hs f fun w hw w0 hm => by
      obtain ⟨u, u1, hk⟩ := C.max_case hw w0 hm
      have := D.idC C u1 hk l i
      rw [hw, zero_pow two_ne_zero, zero_mul] at this
      rw [ev]; exact (mul_eq_zero.1 this).resolve_left a2
    obtain ⟨f1, h1⟩ := null_dvd f s1
    have qe : ∀ z : VC, MvPolynomial.aeval z q16 = z ⬝ᵥ z := fun z => by simp [q16, dotProduct]
    have s2 : ∀ z : VC, z ⬝ᵥ z = 0 → MvPolynomial.aeval z f1 = 0 := C3.all C.hs f1 fun w hw w0 hm => by
      obtain ⟨u, u1, hk⟩ := C.max_case hw w0 hm
      -- a transversal direction in the kernel
      obtain ⟨z, hz, hwz⟩ : ∃ z, TR T ℂ u u *ᵥ z = 0 ∧ w ⬝ᵥ z ≠ 0 := by
        refine ⟨_, C.cub u u1 (star w), ?_⟩
        have sh : ∀ (s : ℂ) (y : VC), w ⬝ᵥ (TR T ℂ u u - s • 1) *ᵥ y = -s * (w ⬝ᵥ y) := fun s y => by
          rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, ← sdC (C.ht u u), hk, zero_dotProduct, dotProduct_smul, smul_eq_mul]; ring
        rw [sh, sh, sh]
        have : w ⬝ᵥ star w ≠ 0 := fun h => w0 (dotProduct_star_self_eq_zero.1 ((dotProduct_comm _ _).trans h))
        exact mul_ne_zero (neg_ne_zero.2 C.a0) (mul_ne_zero (neg_ne_zero.2 C.b0) (mul_ne_zero (neg_ne_zero.2 C.c0) this))
      let γ : ℝ → VC := fun t => w + (t : ℂ) • z
      have kγ : ∀ t, TR T ℂ u u *ᵥ γ t = 0 := fun t => by simp only [γ, mulVec_add, mulVec_smul, hk, hz, smul_zero, add_zero]
      have nγ : ∀ t, γ t ⬝ᵥ γ t = (t : ℂ) * (2 * (w ⬝ᵥ z) + (t : ℂ) * (z ⬝ᵥ z)) := fun t => by
        simp only [γ, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hw, dotProduct_comm z w, smul_eq_mul]; ring
      have cγ : Continuous γ := by fun_prop
      let Y : ℝ → ℂ := fun t => ((LR T ℂ u (γ t)).transpose * FF T ℂ b c u * LR T ℂ u (γ t)) l i
      have cL : Continuous fun t => LR T ℂ u (γ t) := (LinearMap.continuous_of_finiteDimensional (LR T ℂ u)).comp cγ
      have cY : Continuous Y := by
        have : Continuous fun t => (LR T ℂ u (γ t)).transpose * FF T ℂ b c u * LR T ℂ u (γ t) := (cL.matrix_transpose.matrix_mul continuous_const).matrix_mul cL
        exact this.matrix_elem l i
      have cf : Continuous fun t => MvPolynomial.aeval (γ t) f1 := by
        have e : ∀ z : VC, MvPolynomial.aeval z f1 = MvPolynomial.eval z (MvPolynomial.map (algebraMap ℝ ℂ) f1) := fun z => by
          rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
        simp only [e]
        exact (MvPolynomial.continuous_eval _).comp cγ
      let d : ℝ → ℂ := fun t => (a : ℂ) ^ 2 * MvPolynomial.aeval (γ t) f1 - (γ t ⬝ᵥ γ t) * Y t
      have cd : Continuous d := by
        have : Continuous fun t => γ t ⬝ᵥ γ t := cγ.dotProduct cγ
        exact (continuous_const.mul cf).sub (this.mul cY)
      have qd : ∀ t, (γ t ⬝ᵥ γ t) * d t = 0 := fun t => by
        have k := D.idC C u1 (kγ t) l i
        rw [← ev, h1, map_mul, qe] at k
        show (γ t ⬝ᵥ γ t) * ((a : ℂ) ^ 2 * MvPolynomial.aeval (γ t) f1 - (γ t ⬝ᵥ γ t) * ((LR T ℂ u (γ t)).transpose * FF T ℂ b c u * LR T ℂ u (γ t)) l i) = 0
        linear_combination k
      have d0 : d 0 = 0 := by
        by_contra hc
        have c2 : Continuous fun t : ℝ => 2 * (w ⬝ᵥ z) + (t : ℂ) * (z ⬝ᵥ z) := by fun_prop
        have v1 : ∀ᶠ t in 𝓝 (0 : ℝ), d t ≠ 0 := (cd.tendsto 0).eventually (isOpen_ne.mem_nhds hc)
        have v2 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 2 * (w ⬝ᵥ z) + (t : ℂ) * (z ⬝ᵥ z) ≠ 0 := (c2.tendsto 0).eventually (isOpen_ne.mem_nhds (by simpa using hwz))
        obtain ⟨t, ⟨h2, h3⟩, h4⟩ := (((v1.and v2).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ))).exists
        have h5 := (mul_eq_zero.1 (qd t)).resolve_right h2
        rw [nγ] at h5
        exact mul_ne_zero (by exact_mod_cast h4) h3 h5
      have g0 : γ 0 = w := by simp [γ]
      have : (a : ℂ) ^ 2 * MvPolynomial.aeval (γ 0) f1 - (γ 0 ⬝ᵥ γ 0) * Y 0 = 0 := d0
      rw [g0, hw, zero_mul, sub_zero] at this
      exact (mul_eq_zero.1 this).resolve_left a2
    obtain ⟨f2, h2⟩ := null_dvd f1 s2
    have qr : ∀ u : V16, MvPolynomial.eval u q16 = u ⬝ᵥ u := fun u => by simp [q16, dotProduct]
    have e6 : ∀ (r : ℝ) (u : V16), MvPolynomial.eval (r • u) f = r ^ 6 * MvPolynomial.eval u f := fun r u => by
      rw [er, er, FFr, FFr, Dat.hTs, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have : ∀ s : ℝ, (r * r) • T u u - (s * (r * (r * (u ⬝ᵥ u)))) • (1 : M16) = (r * r) • (T u u - (s * (u ⬝ᵥ u)) • 1) := fun s => by
        rw [smul_sub, smul_smul]; congr 2; ring
      rw [this, this]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply, smul_eq_mul]; ring
    obtain ⟨B, hB⟩ := quartic (q16 * f2) f2 rfl fun r u => by
      by_cases hr : r = 0
      · subst hr; rw [zero_smul, map_mul, qr]; simp
      by_cases h0 : u = 0
      · subst h0; rw [smul_zero, map_mul, qr]; simp
      have k := e6 r u
      have uu : u ⬝ᵥ u ≠ 0 := fun h => h0 (dotProduct_self_eq_zero.1 h)
      rw [h1, h2, map_mul (MvPolynomial.eval (r • u)), map_mul (MvPolynomial.eval u) q16, qr, qr, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at k
      refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hr hr) uu) ?_
      linear_combination k
    refine ⟨B, fun u hu => ?_⟩
    have := hB u
    rw [hu, one_mul] at this
    rw [← er, h1, h2, map_mul, qr, hu, one_mul, this]
  choose B hB using ex
  exact ⟨B, fun u hu l i => hB l i u hu⟩
end D3
end m7
end

section
open Matrix OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.K.B
section m8
theorem gen (mk : ∀ (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (a b c : ℝ) (p q r : ℕ) (P Q R : V16 → M16), D3 T a b c p q r P Q R → C3 (TR T ℂ) (a : ℂ) (b : ℂ) (c : ℂ))
    (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ)
    (hR : (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0))
    (h : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u)
    {α β γ δ : ℝ} (hα : α ∈ σ) (hβ : β ∈ σ) (hγ : γ ∈ σ) (hδ : δ ∈ σ) (hβγ : β ≠ γ) (hβδ : β ≠ δ) (hγδ : γ ≠ δ)
    (hσ : ∀ f : ℝ → Matrix (Fin 16) (Fin 16) ℝ, ∑ t ∈ σ, f t = f α + (f β + (f γ + f δ)))
    (m7 : m β + m γ + m δ = 7) (mb : m β ≤ 5) (mg : m γ + m δ ≤ 4) {ε : ℝ} (e1 : ε * (β - α) < 0) (e2 : 0 < ε * (γ - α)) (e3 : 0 < ε * (δ - α)) :
    ∃ t ∈ σ, ∃ B : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * B i l j k) = E t u := by
  classical
  obtain ⟨hR1, hR2, hR3⟩ := hR
  let I : Matrix (Fin 16) (Fin 16) ℝ := 1
  have hI : ∀ a b, I a b = I b a := fun a b => congrFun (congrFun
    (transpose_one (n := Fin 16) (α := ℝ)).symm a) b
  let R' : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ := fun i j k l =>
    ε * (R i j k l - α * (I l i * I j k - I l j * I i k))
  obtain ⟨T, hTu, hs, ht, hp⟩ := bil (R := R')
    (fun i j k l => by
      show ε * (R i j k l - α * (I l i * I j k - I l j * I i k)) =
        -(ε * (R j i k l - α * (I l j * I i k - I l i * I j k)))
      linear_combination ε * hR1 i j k l)
    (fun i j k l => by
      show ε * (R i j k l - α * (I l i * I j k - I l j * I i k)) =
        -(ε * (R i j l k - α * (I k i * I j l - I k j * I i l)))
      rw [hI k i, hI j l, hI k j, hI i l]
      linear_combination ε * hR2 i j k l)
    (fun i j k l => by
      show ε * (R i j k l - α * (I l i * I j k - I l j * I i k)) +
        ε * (R j k i l - α * (I l j * I k i - I l k * I j i)) +
        ε * (R k i j l - α * (I l k * I i j - I l i * I k j)) = 0
      rw [hI k i, hI j i, hI k j]
      linear_combination ε * hR3 i j k l)
  -- the shifted Jacobi operator
  have hsh : ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → T u u =
      ε • ((Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) - α • (1 - vecMulVec u u)) := by
    intro u hu
    rw [hTu]
    ext l i
    have e1 : ∑ j, ∑ k, u j * u k * I j k = 1 := by
      rw [← hu]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [I, Matrix.one_apply]
    have e2 : ∑ j, ∑ k, u j * u k * (I l j * I i k) = u l * u i := by
      simp [I, Matrix.one_apply]
    simp only [of_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    have e3 : ∑ j, ∑ k, u j * u k * R' i j k l = ε * ((∑ j, ∑ k, u j * u k * R i j k l) -
        α * (I l i * (∑ j, ∑ k, u j * u k * I j k) - ∑ j, ∑ k, u j * u k * (I l j * I i k))) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      show u j * u k * (ε * (R i j k l - α * (I l i * I j k - I l j * I i k))) = _
      ring
    rw [e3, e1, e2, mul_one]
  have hsum := hσ
  have hrk : ∀ t ∈ σ, ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → (E t u).rank = m t := by
    intro t htσ u hu
    obtain ⟨k1, k2, k3, -⟩ := (h u hu).1 t htσ
    have e := rank_proj k1 k2
    rw [k3] at e
    exact_mod_cast e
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
  have hTr : ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → Tr (ε * (β - α)) (ε * (γ - α)) (ε * (δ - α)) (T u u) (E β u) (E γ u) (E δ u) := by
    intro u hu
    obtain ⟨k1, k2, k3⟩ := h u hu
    refine ⟨(k1 β hβ).1, (k1 γ hγ).1, (k1 δ hδ).1, (k1 β hβ).2.1, (k1 γ hγ).2.1, (k1 δ hδ).2.1, k2 β hβ γ hγ hβγ, k2 γ hγ β hβ hβγ.symm,
      k2 β hβ δ hδ hβδ, k2 δ hδ β hβ hβδ.symm, k2 γ hγ δ hδ hγδ, k2 δ hδ γ hγ hγδ.symm, ?_⟩
    have e : (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) =
        α • E α u + (β • E β u + (γ • E γ u + δ • E δ u)) := by
      rw [← hsum fun t => t • E t u]
      have e4 : (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * (1 - vecMulVec u u) =
          Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_vecMulVec, hJu]
        simp
      conv_lhs => rw [← e4, ← k3, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s hs => (k1 s hs).2.2.2
    rw [hsh u hu, e, ← k3, hsum fun t => E t u]
    module
  have hE0 : ∀ t ∈ σ, ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → (E t u).mulVec u = 0 := by
    intro t htσ u hu
    obtain ⟨k1, k2, k3⟩ := h u hu
    have e1 : E t u * ∑ s ∈ σ, E s u = E t u := by
      rw [Finset.mul_sum, Finset.sum_eq_single_of_mem t htσ, (k1 t htσ).2.1]
      intro s hs hst
      exact k2 t htσ s hs (Ne.symm hst)
    rw [← e1, k3, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.vecMulVec_mulVec, hu]
    simp
  have hker : ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → (T u u).mulVec u = 0 := by
    intro u hu
    rw [(hTr u hu).hJ, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec, hE0 β hβ u hu, hE0 γ hγ u hu, hE0 δ hδ u hu, smul_zero, smul_zero, smul_zero,
      add_zero, add_zero]
  obtain ⟨a, ha⟩ : ∃ a, a = ε * (β - α) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ a, a = ε * (γ - α) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ a, a = ε * (δ - α) := ⟨_, rfl⟩
  have hbc : b ≠ c := fun he => by
    have e0 : ε ≠ 0 := by rintro rfl; simp at e1
    rw [hb, hc] at he
    exact hγδ (by have := mul_left_cancel₀ e0 he; linarith)
  rw [← ha, ← hb, ← hc] at hTr
  rw [← ha] at e1
  rw [← hb] at e2
  rw [← hc] at e3
  have D : D3 T a b c (m β) (m γ) (m δ) (E β) (E γ) (E δ) := ⟨e1, e2, e3, hbc, m7, mb, mg, hs, ht, hp, hTr,
    fun u hu => ((h u hu).1 β hβ).2.2.1, fun u hu => ((h u hu).1 γ hγ).2.2.1, fun u hu => ((h u hu).1 δ hδ).2.2.1, hker⟩
  obtain ⟨B, hB⟩ := D.fin (mk _ _ _ _ _ _ _ _ _ _ D)
  have k0 : a * (a - b) * (a - c) ≠ 0 := mul_ne_zero (mul_ne_zero e1.ne (by linarith)) (by linarith)
  refine ⟨β, hβ, fun i l j k => (a * (a - b) * (a - c))⁻¹ * B l i j k, fun u hu => ?_⟩
  have hu' : u ⬝ᵥ u = 1 := hu
  have e4 : E β u = (a * (a - b) * (a - c))⁻¹ • FF T ℝ b c u := by
    rw [eq_inv_smul_iff₀ k0, FFr, hu', mul_one, mul_one, (hTr u hu').cub]
  ext l i
  rw [e4, Matrix.smul_apply, hB u hu' l i]
  simp only [of_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- The case of multiplicity eight. -/
theorem eight (mk : ∀ (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (a b c : ℝ) (p q r : ℕ) (P Q R : V16 → M16), D3 T a b c p q r P Q R → C3 (TR T ℂ) (a : ℂ) (b : ℂ) (c : ℂ))
    (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ)
    (hR : (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0))
    (h : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u)
    (h4 : 4 ≤ σ.card) (hm : ∀ t ∈ σ, 1 ≤ m t) (h15 : ∑ t ∈ σ, m t = 15) {α β γ : ℝ} (hα : α ∈ σ) (h8 : 8 ≤ m α)
    (hβ : β ∈ σ) (hβα : β < α) (b3 : 3 ≤ m β) (hγ : γ ∈ σ) (hαγ : α < γ) (g3 : 3 ≤ m γ) :
    ∃ t ∈ σ, ∃ B : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * B i l j k) = E t u := by
  classical
  have hβγ : β ≠ γ := (hβα.trans hαγ).ne
  have c3 : ({α, β, γ} : Finset ℝ).card = 3 := Finset.card_eq_three.2 ⟨α, β, γ, hβα.ne', hαγ.ne, hβγ, rfl⟩
  obtain ⟨δ, hδ, hn⟩ : ∃ δ ∈ σ, δ ∉ ({α, β, γ} : Finset ℝ) := by
    by_contra hh
    push Not at hh
    have := Finset.card_le_card (show σ ⊆ {α, β, γ} from hh)
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  obtain ⟨n1, n2, n3⟩ := hn
  have sum4 : ∀ {M : Type} [AddCommMonoid M] (f : ℝ → M), ∑ t ∈ ({α, β, γ, δ} : Finset ℝ), f t = f α + (f β + (f γ + f δ)) := fun f => by
    rw [Finset.sum_insert (by simp [hβα.ne', hαγ.ne, Ne.symm n1]), Finset.sum_insert (by simp [hβγ, Ne.symm n2]), Finset.sum_pair (Ne.symm n3)]
  have sub : ({α, β, γ, δ} : Finset ℝ) ⊆ σ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have d1 := hm δ hδ
  have hσ : σ = {α, β, γ, δ} := by
    refine (Finset.Subset.antisymm sub fun x hx => ?_).symm
    by_contra hxn
    have := Finset.sum_le_sum_of_subset (f := m) (Finset.insert_subset hx sub)
    rw [Finset.sum_insert hxn, sum4, h15] at this
    have := hm x hx
    omega
  have hs4 := h15
  rw [hσ, sum4] at hs4
  have hsum : ∀ (f : ℝ → Matrix (Fin 16) (Fin 16) ℝ), ∑ t ∈ σ, f t = f α + (f β + (f γ + f δ)) := fun f => by
    conv_lhs => rw [hσ]
    exact sum4 f
  rcases lt_or_gt_of_ne n1 with hl | hl
  · exact gen mk R σ m E hR h hα hγ hβ hδ hβγ.symm (Ne.symm n3) (Ne.symm n2) (fun f => by rw [hsum f]; abel) (by omega) (by omega) (by omega) (ε := -1)
      (by linarith) (by linarith) (by linarith)
  · exact gen mk R σ m E hR h hα hβ hγ hδ hβγ (Ne.symm n2) (Ne.symm n3) hsum (by omega) (by omega) (by omega) (ε := 1)
      (by linarith) (by linarith) (by linarith)
end m8
end

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.OQ

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  classical
  intro r1 r2 R σ m E hR h h4 hm h7
  have h15 : ∑ t ∈ σ, m t = 15 := by
    have he : dotProduct (Pi.single 0 1 : Fin 16 → ℝ) (Pi.single 0 1) = 1 := by simp
    obtain ⟨k1, -, k3⟩ := h _ he
    have q := congrArg Matrix.trace k3
    rw [Matrix.trace_sum, Finset.sum_congr rfl fun t ht => (k1 t ht).2.2.1, Matrix.trace_sub, Matrix.trace_one,
      Matrix.trace_vecMulVec, he, Fintype.card_fin] at q
    have q2 : ((∑ t ∈ σ, m t : ℕ) : ℝ) = (15 : ℕ) := by push_cast; rw [q]; norm_num
    exact_mod_cast q2
  obtain ⟨α, hα, h7, ⟨β, hβ, hβα, b3⟩, γ, hγ, hαγ, g3⟩ := h7
  by_cases h8 : 8 ≤ m α
  · exact OQ.eight (fun _ _ _ _ _ _ _ _ _ _ D => D.mkC) R σ m E hR h h4 hm h15 hα h8 hβ hβα b3 hγ hαγ g3
  have e7 : m α = 7 := by omega
  by_cases hs : ∀ t ∈ σ, t ≠ α → m t ≤ 3
  · exact r2 R σ m E hR h h4 hm ⟨α, hα, e7, hs, ⟨β, hβ, hβα, b3⟩, γ, hγ, hαγ, g3⟩
  push Not at hs
  obtain ⟨t, ht, htα, t4⟩ := hs
  refine r1 R σ m E hR h h4 hm ⟨α, hα, e7, ⟨t, ht, ?_⟩, ⟨β, hβ, hβα, b3⟩, γ, hγ, hαγ, g3⟩
  have hβγ : β ≠ γ := (hβα.trans hαγ).ne
  have c3 : ({α, β, γ} : Finset ℝ).card = 3 := Finset.card_eq_three.2 ⟨α, β, γ, hβα.ne', hαγ.ne, hβγ, rfl⟩
  have s3 : ({α, β, γ} : Finset ℝ) ⊆ σ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have q3 : ∑ x ∈ ({α, β, γ} : Finset ℝ), m x = m α + (m β + m γ) := by
    rw [Finset.sum_insert (by simp [hβα.ne', hαγ.ne]), Finset.sum_pair hβγ]
  have q4 := Finset.sum_sdiff (f := m) s3
  rw [q3, h15] at q4
  have q5 : (σ \ {α, β, γ}).card = σ.card - 3 := by rw [Finset.card_sdiff_of_subset s3, c3]
  have q6 : (σ \ {α, β, γ}).card ≤ ∑ x ∈ σ \ {α, β, γ}, m x := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun x hx => hm x (Finset.mem_sdiff.1 hx).1
  by_cases tβ : t = β
  · subst tβ; omega
  by_cases tγ : t = γ
  · subst tγ; omega
  have := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _)
    (show t ∈ σ \ {α, β, γ} from Finset.mem_sdiff.2 ⟨ht, by simp [htα, tβ, tγ]⟩)
  omega

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
