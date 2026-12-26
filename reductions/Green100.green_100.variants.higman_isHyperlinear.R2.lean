import FormalConjectures.GreensOpenProblems.«100»
import Mathlib

-- Reduction Green100.green_100.variants.higman_isHyperlinear.R2
-- Credit: @PythonProgrammer77

/-!
# Testing a single word at a time with a single movable unitary

H1 asks for an arbitrarily large ratio for one word. A single matrix generates
the four matrices by a cyclic coordinate shift. No fixed lower bound or
simultaneous separation is required. The loss is dimension minus the real
trace. It equals half the squared unnormalized Hilbert–Schmidt displacement.

H2 is the finite tensor calculation. Add a conjugate and two trivial summands,
then use powers and tensor products to multiply the real normalized traces.
It makes no reference to the Higman relations.

The argument chooses the powers by rounding up the reciprocal trace losses.
The independent tensor factors then separate all selected words at once.
The metric and presentation arguments below are adapted from R1.
-/

namespace OMA.R_Green100_green_100_variants_higman_isHyperlinear_R2

def H1 : Prop :=
  ∀ w : FreeGroup (ZMod 4), (PresentedGroup.mk _ w : Green100.HigmanGroup) ≠ 1 →
    ∀ C : ℝ, 0 < C → ∃ n : ℕ, 0 < n ∧
      ∃ a : FreeGroup (ZMod 4) →* Matrix.unitaryGroup (Fin n × ZMod 4) ℂ,
        (∀ i : ZMod 4, ∀ x y : Fin n × ZMod 4,
          (a (FreeGroup.of i)).val x y =
          (a (FreeGroup.of 0)).val (x.1, x.2+i) (y.1, y.2+i)) ∧
        let L := fun v => (Fintype.card (Fin n × ZMod 4) : ℝ) - (Matrix.trace (a v).val).re
        C * L ((FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0 ^ 2)⁻¹)
          < L w

def H2 : Prop :=
  ∀ (S : Finset (FreeGroup (ZMod 4))) (f : FreeGroup (ZMod 4) → FreeGroup (ZMod 4) → ℝ),
    (∀ w ∈ S, ∃ (n : ℕ), 0 < n ∧ ∃ (a : FreeGroup (ZMod 4) →*
        Matrix.unitaryGroup (Fin n × ZMod 4) ℂ) (k : ℕ),
      let d := (Fintype.card (Fin n × ZMod 4) : ℝ)
      let g := fun v => 1 - (d - (Matrix.trace (a v).val).re) / (2*d)
      ∀ v, f w v = g v ^ k) →
    ∃ (m : ℕ) (b : FreeGroup (ZMod 4) →* Matrix.unitaryGroup (Fin m) ℂ),
      ∀ v, Green100.hsDist (b v) 1 ^ 2 = 2 * (1 - ∏ w ∈ S, f w v)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/proofs/Green100.green_100.variants.higman_isHyperlinear.R1.H1.lean (via LTS Wiki)
-- The sum of squared entries is the real part of trace of A* A, unchanged by unitary factors on either side; the triangle inequality is the Euclidean one for the entry vector.

namespace Distances

theorem sumsq_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (∑ i, ∑ j, ‖A i j‖ ^ 2 : ℝ) = (Matrix.trace (A.conjTranspose * A)).re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.sq_norm,
    Complex.normSq_apply]
  ring

theorem left_inv {n : ℕ} (W A : Matrix (Fin n) (Fin n) ℂ) (hW : star W * W = 1) :
    (∑ i, ∑ j, ‖(W * A) i j‖ ^ 2 : ℝ) = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  have hW' : W.conjTranspose * W = 1 := hW
  rw [sumsq_eq, sumsq_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc W.conjTranspose, hW', Matrix.one_mul]

theorem right_inv {n : ℕ} (W A : Matrix (Fin n) (Fin n) ℂ) (hW : W * star W = 1) :
    (∑ i, ∑ j, ‖(A * W) i j‖ ^ 2 : ℝ) = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [sumsq_eq, sumsq_eq]
  have e : (A * W).conjTranspose * (A * W) =
      W.conjTranspose * (A.conjTranspose * A * W) := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hW' : W * W.conjTranspose = 1 := hW
  rw [e, Matrix.trace_mul_comm, Matrix.mul_assoc, hW', Matrix.mul_one]

theorem metric :
  ∀ {n : ℕ} (u v w : Matrix.unitaryGroup (Fin n) ℂ),
    Green100.hsDist (w * u) (w * v) = Green100.hsDist u v ∧
    Green100.hsDist (u * w) (v * w) = Green100.hsDist u v ∧
    Green100.hsDist u w ≤ Green100.hsDist u v + Green100.hsDist v w := by
  intro n u v w
  have hw1 : star (w : Matrix (Fin n) (Fin n) ℂ) * w = 1 := Matrix.UnitaryGroup.star_mul_self w
  have hw2 : (w : Matrix (Fin n) (Fin n) ℂ) * star (w : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp w.prop
  refine ⟨?_, ?_, ?_⟩
  · unfold Green100.hsDist
    congr 2
    have e : ∀ i j, ((w * u : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j -
        ((w * v : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j =
        ((w : Matrix (Fin n) (Fin n) ℂ) * ((u : Matrix (Fin n) (Fin n) ℂ) - v)) i j := by
      intro i j
      rw [Matrix.mul_sub, Matrix.sub_apply]
      rfl
    simp_rw [e]
    rw [left_inv _ _ hw1]
    rfl
  · unfold Green100.hsDist
    congr 2
    have e : ∀ i j, ((u * w : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j -
        ((v * w : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j =
        (((u : Matrix (Fin n) (Fin n) ℂ) - v) * (w : Matrix (Fin n) (Fin n) ℂ)) i j := by
      intro i j
      rw [Matrix.sub_mul, Matrix.sub_apply]
      rfl
    simp_rw [e]
    rw [right_inv _ _ hw2]
    rfl
  · unfold Green100.hsDist
    set U : Matrix (Fin n) (Fin n) ℂ := (↑u : Matrix (Fin n) (Fin n) ℂ)
    set V : Matrix (Fin n) (Fin n) ℂ := (↑v : Matrix (Fin n) (Fin n) ℂ)
    set Wm : Matrix (Fin n) (Fin n) ℂ := (↑w : Matrix (Fin n) (Fin n) ℂ)
    let vec (A : Matrix (Fin n) (Fin n) ℂ) : EuclideanSpace ℂ (Fin n × Fin n) :=
      WithLp.toLp 2 (fun p => A p.1 p.2)
    have norm_vec (A : Matrix (Fin n) (Fin n) ℂ) :
        ‖vec A‖ = Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
    have vec_add (A B : Matrix (Fin n) (Fin n) ℂ) : vec (A + B) = vec A + vec B := rfl
    have t : Real.sqrt (∑ i, ∑ j, ‖(U - Wm) i j‖ ^ 2) ≤
        Real.sqrt (∑ i, ∑ j, ‖(U - V) i j‖ ^ 2) + Real.sqrt (∑ i, ∑ j, ‖(V - Wm) i j‖ ^ 2) := by
      rw [← norm_vec, ← norm_vec, ← norm_vec]
      have : U - Wm = (U - V) + (V - Wm) := by abel
      rw [this, vec_add]
      exact norm_add_le _ _
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have nn : ∀ A : Matrix (Fin n) (Fin n) ℂ, (0 : ℝ) ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 := fun A =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
    change Real.sqrt ((∑ i, ∑ j, ‖(U - Wm) i j‖ ^ 2) / n) ≤
      Real.sqrt ((∑ i, ∑ j, ‖(U - V) i j‖ ^ 2) / n) + Real.sqrt ((∑ i, ∑ j, ‖(V - Wm) i j‖ ^ 2) / n)
    rw [Real.sqrt_div (nn _), Real.sqrt_div (nn _), Real.sqrt_div (nn _), ← add_div]
    exact div_le_div_of_nonneg_right t (Real.sqrt_nonneg _)

end Distances

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/proofs/Green100.green_100.variants.higman_isHyperlinear.R1.H2.lean (via LTS Wiki)
-- Credit: @longvvy

/- Group-presentation lift showing that approximate unitary representations separating
non-identity words of the Higman group imply `IsHyperlinear HigmanGroup`. -/

open Green100

theorem presentation :
  (∀ {n : ℕ} (u v w : Matrix.unitaryGroup (Fin n) ℂ),
    Green100.hsDist (w * u) (w * v) = Green100.hsDist u v ∧
    Green100.hsDist (u * w) (v * w) = Green100.hsDist u v ∧
    Green100.hsDist u w ≤ Green100.hsDist u v + Green100.hsDist v w) →
  (∀ (S : Finset (FreeGroup (ZMod 4))) (δ : ℝ), 0 < δ →
    (∀ w ∈ S, (PresentedGroup.mk _ w : Green100.HigmanGroup) ≠ 1) →
    ∃ (n : ℕ) (U : ZMod 4 → Matrix.unitaryGroup (Fin n) ℂ),
      (∀ i : ZMod 4, Green100.hsDist ((U (i + 1))⁻¹ * U i * U (i + 1)) (U i ^ 2) < δ) ∧
      (∀ w ∈ S, (1 / 4 : ℝ) ≤ Green100.hsDist (FreeGroup.lift U w) 1)) →
  Green100.IsHyperlinear Green100.HigmanGroup := by
  classical
  intro hmet hwords F ε hε
  let rels : Set (FreeGroup (ZMod 4)) :=
    Set.range fun i : ZMod 4 =>
      (FreeGroup.of (i + 1))⁻¹ * FreeGroup.of i * FreeGroup.of (i + 1) * (FreeGroup.of i ^ 2)⁻¹
  have hsDist_symm : ∀ {n : ℕ} (u v : Matrix.unitaryGroup (Fin n) ℂ),
      hsDist u v = hsDist v u := by
    intro n u v
    unfold hsDist
    simp_rw [norm_sub_rev]
  have hsDist_self : ∀ {n : ℕ} (u : Matrix.unitaryGroup (Fin n) ℂ),
      hsDist u u = 0 := by
    intro n u
    unfold hsDist
    simp
  have hsDist_inv_one : ∀ {n : ℕ} (u : Matrix.unitaryGroup (Fin n) ℂ),
      hsDist u⁻¹ 1 = hsDist u 1 := by
    intro n u
    calc
      hsDist u⁻¹ 1 = hsDist (u * u⁻¹) (u * 1) := (hmet u⁻¹ 1 u).1.symm
      _ = hsDist 1 u := by rw [mul_inv_cancel, mul_one]
      _ = hsDist u 1 := hsDist_symm 1 u
  have hsDist_conj_one : ∀ {n : ℕ} (c u : Matrix.unitaryGroup (Fin n) ℂ),
      hsDist (c * u * c⁻¹) 1 = hsDist u 1 := by
    intro n c u
    calc
      hsDist (c * u * c⁻¹) 1 = hsDist (c * u * c⁻¹) (c * 1 * c⁻¹) := by
        rw [mul_one, mul_inv_cancel]
      _ = hsDist (c * u) (c * 1) := (hmet (c * u) (c * 1) c⁻¹).2.1
      _ = hsDist u 1 := (hmet u 1 c).1
  have hsDist_mul_one : ∀ {n : ℕ} (u v : Matrix.unitaryGroup (Fin n) ℂ),
      hsDist (u * v) 1 ≤ hsDist u 1 + hsDist v 1 := by
    intro n u v
    calc
      hsDist (u * v) 1 ≤ hsDist (u * v) u + hsDist u 1 := (hmet (u * v) u 1).2.2
      _ = hsDist (u * v) (u * 1) + hsDist u 1 := by rw [mul_one]
      _ = hsDist v 1 + hsDist u 1 := by rw [(hmet v 1 u).1]
      _ = hsDist u 1 + hsDist v 1 := add_comm _ _
  let P (w : FreeGroup (ZMod 4)) : Prop :=
    ∃ k : ℕ, ∀ {n : ℕ} (U : ZMod 4 → Matrix.unitaryGroup (Fin n) ℂ) (δ : ℝ),
      0 ≤ δ →
      (∀ i : ZMod 4, hsDist ((U (i + 1))⁻¹ * U i * U (i + 1)) (U i ^ 2) ≤ δ) →
      hsDist (FreeGroup.lift U w) 1 ≤ (k : ℝ) * δ
  let G : Subgroup (FreeGroup (ZMod 4)) :=
    { carrier := {w | P w}
      one_mem' := ⟨0, fun U δ _ _ => by simp [hsDist_self]⟩
      mul_mem' := by
        rintro a b ⟨ka, ha⟩ ⟨kb, hb⟩
        refine ⟨ka + kb, fun U δ hδ hU => ?_⟩
        rw [map_mul, Nat.cast_add, add_mul]
        exact (hsDist_mul_one _ _).trans (add_le_add (ha U δ hδ hU) (hb U δ hδ hU))
      inv_mem' := by
        rintro a ⟨ka, ha⟩
        refine ⟨ka, fun U δ hδ hU => ?_⟩
        rw [map_inv, hsDist_inv_one]
        exact ha U δ hδ hU }
  have hG_normal : G.Normal := by
    constructor
    intro a ha c
    obtain ⟨k, hk⟩ := ha
    refine ⟨k, fun U δ hδ hU => ?_⟩
    rw [map_mul, map_mul, map_inv, hsDist_conj_one]
    exact hk U δ hδ hU
  have hR_sub : rels ⊆ (G : Set (FreeGroup (ZMod 4))) := by
    rintro _ ⟨i, rfl⟩
    refine ⟨1, fun U δ _ hU => ?_⟩
    simp only [Nat.cast_one, one_mul]
    have hval : FreeGroup.lift U
        ((FreeGroup.of (i + 1))⁻¹ * FreeGroup.of i * FreeGroup.of (i + 1) * (FreeGroup.of i ^ 2)⁻¹) =
        ((U (i + 1))⁻¹ * U i * U (i + 1)) * (U i ^ 2)⁻¹ := by
      simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
    rw [hval]
    calc
      hsDist (((U (i + 1))⁻¹ * U i * U (i + 1)) * (U i ^ 2)⁻¹) 1
          = hsDist ((((U (i + 1))⁻¹ * U i * U (i + 1)) * (U i ^ 2)⁻¹) * U i ^ 2) (1 * U i ^ 2) :=
        (hmet (((U (i + 1))⁻¹ * U i * U (i + 1)) * (U i ^ 2)⁻¹) 1 (U i ^ 2)).2.1.symm
      _ = hsDist ((U (i + 1))⁻¹ * U i * U (i + 1)) (U i ^ 2) := by
        rw [inv_mul_cancel_right, one_mul]
      _ ≤ δ := hU i
  have hnc_le : Subgroup.normalClosure rels ≤ G :=
    Subgroup.normalClosure_le_normal hR_sub
  let rep : HigmanGroup → FreeGroup (ZMod 4) := fun g =>
    if g = 1 then 1 else Quotient.out g
  have hrep_one : rep 1 = 1 := if_pos rfl
  have hrep_mk : ∀ g : HigmanGroup, PresentedGroup.mk rels (rep g) = g := by
    intro g
    by_cases hg : g = 1
    · subst hg
      rw [hrep_one, map_one]
    · dsimp [rep]
      rw [if_neg hg]
      exact Quotient.out_eq g
  let S : Finset (FreeGroup (ZMod 4)) :=
    ((F ×ˢ F).filter (fun xy => xy.1 ≠ xy.2)).image (fun xy => (rep xy.2)⁻¹ * rep xy.1)
  have hS : ∀ w ∈ S, (PresentedGroup.mk rels w : HigmanGroup) ≠ 1 := by
    intro w hw
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hw
    have hne : x ≠ y := (Finset.mem_filter.mp hxy).2
    rw [map_mul, map_inv, hrep_mk, hrep_mk]
    intro heq
    exact hne (inv_mul_eq_one.mp heq).symm
  let pairs := (F ×ˢ F).filter (fun xy => xy.1 * xy.2 ∈ F)
  have hpair_mem : ∀ xy ∈ pairs,
      (rep (xy.1 * xy.2))⁻¹ * (rep xy.1 * rep xy.2) ∈ G := by
    intro xy _
    apply hnc_le
    rw [← QuotientGroup.eq_one_iff]
    change PresentedGroup.mk rels ((rep (xy.1 * xy.2))⁻¹ * (rep xy.1 * rep xy.2)) = 1
    rw [map_mul, map_inv, map_mul, hrep_mk, hrep_mk, hrep_mk, inv_mul_cancel]
  let weight : HigmanGroup × HigmanGroup → ℕ := fun xy =>
    if h : xy ∈ pairs then (hpair_mem xy h).choose else 0
  let K : ℕ := pairs.sup weight + 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  let δ : ℝ := ε / (2 * (K : ℝ))
  have hδ : 0 < δ := by positivity
  obtain ⟨n, U, hrel, hsep⟩ := hwords S δ hδ hS
  let θ : HigmanGroup → Matrix.unitaryGroup (Fin n) ℂ := fun g => FreeGroup.lift U (rep g)
  refine ⟨n, θ, ?_, ?_, ?_⟩
  · intro g hg h hh hgh
    have hmem : (g, h) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hg, hh⟩, hgh⟩
    have hspec := (hpair_mem (g, h) hmem).choose_spec (n := n) U δ hδ.le (fun i => (hrel i).le)
    have hle_sup : weight (g, h) ≤ pairs.sup weight := Finset.le_sup hmem
    have hk_eq : weight (g, h) = (hpair_mem (g, h) hmem).choose := dif_pos hmem
    have hk_lt : ((hpair_mem (g, h) hmem).choose : ℝ) < (K : ℝ) := by
      have : (hpair_mem (g, h) hmem).choose < K := by
        dsimp [K]
        omega
      exact_mod_cast this
    have hbound : hsDist (θ g * θ h) (θ (g * h)) ≤
        ((hpair_mem (g, h) hmem).choose : ℝ) * δ := by
      calc
        hsDist (θ g * θ h) (θ (g * h))
            = hsDist ((θ (g * h))⁻¹ * (θ g * θ h)) ((θ (g * h))⁻¹ * θ (g * h)) :=
          (hmet (θ g * θ h) (θ (g * h)) (θ (g * h))⁻¹).1.symm
        _ = hsDist (FreeGroup.lift U ((rep (g * h))⁻¹ * (rep g * rep h))) 1 := by
          rw [inv_mul_cancel]
          simp only [θ, map_mul, map_inv]
        _ ≤ ((hpair_mem (g, h) hmem).choose : ℝ) * δ := hspec
    have hmul : ((hpair_mem (g, h) hmem).choose : ℝ) * δ < ε := by
      dsimp [δ]
      calc
        ((hpair_mem (g, h) hmem).choose : ℝ) * (ε / (2 * (K : ℝ)))
            ≤ (K : ℝ) * (ε / (2 * (K : ℝ))) :=
          mul_le_mul_of_nonneg_right hk_lt.le (by positivity)
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε
    exact hbound.trans_lt hmul
  · intro _
    change hsDist (FreeGroup.lift U (rep 1)) 1 < ε
    rw [hrep_one, map_one, hsDist_self]
    exact hε
  · intro x hx y hy hne
    have hw : (rep y)⁻¹ * rep x ∈ S :=
      Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hne⟩, rfl⟩
    have hlow := hsep _ hw
    have heq : hsDist (θ x) (θ y) = hsDist (FreeGroup.lift U ((rep y)⁻¹ * rep x)) 1 := by
      calc
        hsDist (θ x) (θ y) = hsDist ((θ y)⁻¹ * θ x) ((θ y)⁻¹ * θ y) :=
          (hmet (θ x) (θ y) (θ y)⁻¹).1.symm
        _ = hsDist (FreeGroup.lift U ((rep y)⁻¹ * rep x)) 1 := by
          rw [inv_mul_cancel]
          simp only [θ, map_mul, map_inv]
    exact heq ▸ hlow

open Matrix

theorem bounds {I : Type} [Fintype I] [DecidableEq I] (u : Matrix.unitaryGroup I ℂ) :
    0 ≤ Fintype.card I - (trace u.val).re ∧
    Fintype.card I - (trace u.val).re ≤ 2 * Fintype.card I := by
  have unitary_left : u.valᴴ * u.val = 1 := u.prop.1
  have aux (m : Matrix I I ℂ) : 0 ≤ (mᴴ * m).trace.re := by
    let e := (Fintype.equivFin I).symm
    have h := Distances.sumsq_eq (m.submatrix e e)
    rw [conjTranspose_submatrix, submatrix_mul_equiv] at h
    have he : ((mᴴ * m).submatrix e e).trace = (mᴴ * m).trace :=
      e.sum_comp (fun i => (mᴴ * m) i i)
    rw [he] at h
    rw [← h]
    positivity
  have ha := aux (u.val - 1)
  have hb := aux (u.val + 1)
  simp only [conjTranspose_sub, conjTranspose_add, conjTranspose_one,
    sub_mul, mul_sub, add_mul, mul_add, unitary_left, Matrix.one_mul, Matrix.mul_one,
    trace_sub, trace_add, trace_one, trace_conjTranspose, Complex.star_def,
    Complex.sub_re, Complex.add_re, Complex.conj_re, Complex.natCast_re] at ha hb
  constructor <;> linarith

theorem all_rotations {n : ℕ}
    (a : FreeGroup (ZMod 4) →* Matrix.unitaryGroup (Fin n × ZMod 4) ℂ)
    (hs : ∀ i : ZMod 4, ∀ x y : Fin n × ZMod 4, (a (FreeGroup.of i)).val x y =
          (a (FreeGroup.of 0)).val (x.1, x.2+i) (y.1, y.2+i)) (i : ZMod 4) :
    trace (a ((FreeGroup.of (i+1))⁻¹ * FreeGroup.of i * FreeGroup.of (i+1) *
      (FreeGroup.of i ^ 2)⁻¹)).val =
    trace (a ((FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0 ^ 2)⁻¹)).val := by
  let e := (Equiv.refl (Fin n)).prodCongr (Equiv.addRight i)
  let R : Matrix.unitaryGroup (Fin n × ZMod 4) ℂ →* Matrix.unitaryGroup (Fin n × ZMod 4) ℂ :=
    { toFun := fun u => ⟨u.val.submatrix e e, mem_unitaryGroup_iff.mpr (by
        have right : u.val * u.valᴴ = 1 := u.prop.2
        change _ * (_ : Matrix (Fin n × ZMod 4) (Fin n × ZMod 4) ℂ)ᴴ = 1
        rw [conjTranspose_submatrix, submatrix_mul_equiv, right, submatrix_one_equiv])⟩
      map_one' := Subtype.ext (submatrix_one_equiv e)
      map_mul' := fun u v => Subtype.ext (submatrix_mul_equiv u.val v.val e e e).symm }
  have shift (j : ZMod 4) : a (FreeGroup.of (i+j)) = R (a (FreeGroup.of j)) := by
    apply Subtype.ext
    ext ⟨p,x⟩ ⟨q,y⟩
    change (a (FreeGroup.of (i+j))).val (p,x) (q,y) =
      (a (FreeGroup.of j)).val (p,x+i) (q,y+i)
    rw [hs, hs j]
    simp only [add_assoc]
  have right (u : Matrix.unitaryGroup (Fin n × ZMod 4) ℂ) :
      trace (R u).val = trace u.val := e.sum_comp (fun k => u.val k k)
  have s0 := shift 0
  rw [add_zero] at s0
  rw [← right (a ((FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 *
      (FreeGroup.of 0 ^ 2)⁻¹))]
  simp only [map_mul, map_inv, map_pow, shift 1, s0]

theorem scalar_power (f : FreeGroup (ZMod 4) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (w : FreeGroup (ZMod 4)) (hw : 0 < 1 - f w)
    (ε : ℝ) (he : 0 < ε) :
    ∃ k : ℕ, f w ^ k ≤ 1 / 2 ∧ ∀ x, (2/ε) * (1 - f x) ≤ 1 - f w →
      1 - f x ^ k < ε := by
  let t := 1 - f w
  have ht' : 0 < t := hw
  have ht1 : t ≤ 1 := sub_le_self _ (hf w).1
  let k := ⌈1/t⌉₊
  have hk : 1 ≤ k * t := (div_le_iff₀ ht').mp (Nat.le_ceil _)
  have hk' : (k:ℝ) * t < 2 := by
    have l := (lt_div_iff₀ ht').mp (show (k : ℝ) < (1+t)/t by
      rw [add_div, div_self ht'.ne']
      exact Nat.ceil_lt_add_one (by positivity))
    linarith
  refine ⟨k, ?_, ?_⟩
  · have hp : (1+t) * f w ≤ 1 := by dsimp [t]; nlinarith [sq_nonneg (1-f w)]
    have b : ((1+t) * f w)^k ≤ 1 := pow_le_one₀ (mul_nonneg (by positivity) (hf w).1) hp
    rw [mul_pow] at b
    have e : 2 ≤ (1+t)^k :=
      (show 2 ≤ 1 + k*t by linarith).trans (one_add_mul_le_pow (by linarith) k)
    linarith [mul_le_mul_of_nonneg_right e (pow_nonneg (hf w).1 k)]
  · intro x hr
    have hr' : 2 * (1 - f x) ≤ t * ε := by
      rw [div_mul_eq_mul_div] at hr
      exact (div_le_iff₀ he).mp hr
    have hh := one_add_mul_le_pow (a := f x - 1) (by linarith [(hf x).1]) k
    rw [show 1 + (f x - 1) = f x by ring] at hh
    linarith [mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg (α := ℝ) k),
      mul_lt_mul_of_pos_right hk' he]

theorem product_bound {ι : Type} (S : Finset ι) (h : ι → ℝ)
    (hh : ∀ i ∈ S, 0 ≤ h i ∧ h i ≤ 1) :
    1 - ∏ i ∈ S, h i ≤ ∑ i ∈ S, (1 - h i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s hmem ih =>
    have hh' : ∀ i ∈ s, 0 ≤ h i ∧ h i ≤ 1 := fun i hi => hh i (Finset.mem_insert_of_mem hi)
    have hprod := Finset.prod_le_one (fun i hi => (hh' i hi).1) (fun i hi => (hh' i hi).2)
    rw [Finset.prod_insert hmem, Finset.sum_insert hmem]
    linarith [ih hh', mul_nonneg (sub_nonneg.mpr (hh a (Finset.mem_insert_self _ _)).2)
      (sub_nonneg.mpr hprod)]

theorem main : H1 → H2 → type_of% @Green100.green_100.variants.higman_isHyperlinear := by
  classical
  intro hone hcombine
  apply presentation Distances.metric
  intro S δ hd hs
  let r (i : ZMod 4) := (FreeGroup.of (i+1))⁻¹ * FreeGroup.of i * FreeGroup.of (i+1) *
    (FreeGroup.of i ^ 2)⁻¹
  let ε := δ^2 / (2 * ((S.card:ℝ)+1))
  have he : 0 < ε := by unfold ε; positivity
  have pick (w : FreeGroup (ZMod 4)) (hw : w ∈ S) :
      ∃ f : FreeGroup (ZMod 4) → ℝ,
      (∀ v, 0 ≤ f v ∧ f v ≤ 1) ∧ f w ≤ 1/2 ∧ (∀ i, 1 - f (r i) < ε) ∧
      ∃ (n : ℕ), 0 < n ∧ ∃ (a : FreeGroup (ZMod 4) →*
        Matrix.unitaryGroup (Fin n × ZMod 4) ℂ) (k : ℕ),
      let d := (Fintype.card (Fin n × ZMod 4) : ℝ)
      let g := fun v => 1 - (d - (Matrix.trace (a v).val).re) / (2*d)
      ∀ v, f v = g v ^ k := by
    obtain ⟨n,hn,a,ha,hr⟩ := hone w (hs w hw) (2/ε) (by positivity)
    let d := (Fintype.card (Fin n × ZMod 4) : ℝ)
    have hd' : 0 < d := by
      simp only [d, Fintype.card_prod, Fintype.card_fin, ZMod.card]
      positivity
    let L v := d - (trace (a v).val).re
    let g v := 1 - L v / (2*d)
    have hg (v) : 0 ≤ g v ∧ g v ≤ 1 := by
      obtain ⟨lo,hi⟩ := bounds (a v)
      exact ⟨sub_nonneg.mpr ((div_le_one (by positivity : 0 < 2*d)).mpr hi),
        sub_le_self _ (div_nonneg lo (by positivity : 0 ≤ 2*d))⟩
    have hrot (i) : 2/ε * L (r i) < L w := by
      unfold L r
      rw [all_rotations a ha i]
      exact hr
    have hw' : 0 < 1 - g w := by
      have hL : 0 < L w :=
        lt_of_le_of_lt (mul_nonneg (by positivity) (bounds _).1) (hrot 0)
      rw [show 1 - g w = L w / (2*d) from sub_sub_cancel 1 _]
      exact div_pos hL (by positivity)
    obtain ⟨k,hk,hk'⟩ := scalar_power g hg w hw' ε he
    refine ⟨fun v => g v ^ k, fun v => ⟨pow_nonneg (hg v).1 k,
      pow_le_one₀ (hg v).1 (hg v).2⟩, hk, ?_, n, hn, a, k, fun _ => rfl⟩
    intro i
    apply hk'
    unfold g
    rw [sub_sub_cancel, sub_sub_cancel, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hrot i).le (by positivity)
  choose! f hf using pick
  obtain ⟨m,b,hb⟩ := hcombine S f (fun w hw => (hf w hw).2.2.2)
  let u := fun i => b (FreeGroup.of i)
  refine ⟨m,u,?_,?_⟩
  · intro i
    have e : hsDist ((u (i+1))⁻¹ * u i * u (i+1)) (u i ^ 2) = hsDist (b (r i)) 1 := by
      rw [← (Distances.metric _ _ (u i ^ 2)⁻¹).2.1, mul_inv_cancel]
      simp only [r, u, map_mul, map_inv, map_pow]
    rw [e]
    have hsum := product_bound S (fun w => f w (r i)) (fun w hw => (hf w hw).1 _)
    have hle := Finset.sum_le_sum (s := S) (fun w hw => ((hf w hw).2.2.1 i).le)
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    have hδ : 2 * (S.card:ℝ) * ε < δ^2 := by
      unfold ε
      field_simp
      nlinarith
    nlinarith [hb (r i)]
  · intro w hmem
    have e : FreeGroup.lift u = b := FreeGroup.ext_hom _ _ (fun _ => FreeGroup.lift_apply_of)
    rw [e]
    have hle : (∏ x ∈ S, f x w) ≤ f w w := by
      rw [← Finset.mul_prod_erase _ (fun x => f x w) hmem]
      exact mul_le_of_le_one_right ((hf w hmem).1 w).1
        (Finset.prod_le_one (fun i hi => ((hf i (Finset.mem_of_mem_erase hi)).1 w).1)
          (fun i hi => ((hf i (Finset.mem_of_mem_erase hi)).1 w).2))
    have hn0 : 0 ≤ hsDist (b w) 1 := Real.sqrt_nonneg _
    nlinarith [hb w, (hf w hmem).2.1]

end OMA.R_Green100_green_100_variants_higman_isHyperlinear_R2
