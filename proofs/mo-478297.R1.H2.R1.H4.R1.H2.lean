import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1
import Mathlib

/-!
Christensen (1982, Cor. 5.4): von Neumann algebras with a cyclic vector satisfy a uniform
distance-to-commutant bound.  Self-contained proof:
1. `groth_main`: self-adjoint noncommutative little Grothendieck inequality with constant `4`
   (random signs, truncation by functional calculus, finite-rank bootstrap).
2. `amplified_comm_bound_of_cyclic`: a cyclic vector turns the column bound for the derivation
   into a uniform bound for all matrix amplifications.
3. `dist_of_amp`: the amplified bound controls the distance to the commutant (weak operator
   compactness, Hahn-Banach separation, block commutant projection).
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H2

open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap

noncomputable section

section Groth

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [CompleteSpace K] in
private lemma groth_parallelogram (a b : E) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have := parallelogram_law_with_norm ℂ a b
  nlinarith

private lemma groth_fourth (x h : K →L[ℂ] K) (hx : IsSelfAdjoint x) (hh : IsSelfAdjoint h) :
    (x + h) * (x + h) * ((x + h) * (x + h)) + (x - h) * (x - h) * ((x - h) * (x - h)) ≤
      (2 : ℕ) • (x * x * (x * x) + h * h * (h * h) + x * x * (h * h) + h * h * (x * x) +
        (2 : ℕ) • (x * (h * h) * x) + (2 : ℕ) • (h * (x * x) * h)) := by
  have hpos : 0 ≤ star (h * x - x * h) * (h * x - x * h) := star_mul_self_nonneg _
  rw [star_sub, star_mul, star_mul, hx.star_eq, hh.star_eq] at hpos
  rw [← sub_nonneg]
  have heq : (2 : ℕ) • (x * x * (x * x) + h * h * (h * h) + x * x * (h * h) + h * h * (x * x) +
        (2 : ℕ) • (x * (h * h) * x) + (2 : ℕ) • (h * (x * x) * h)) -
      ((x + h) * (x + h) * ((x + h) * (x + h)) + (x - h) * (x - h) * ((x - h) * (x - h))) =
      (2 : ℕ) • ((x * h - h * x) * (h * x - x * h)) := by
    noncomm_ring
  rw [heq]
  exact nsmul_nonneg hpos 2

private lemma groth_signs (M : StarSubalgebra ℂ (K →L[ℂ] K)) (u : (K →L[ℂ] K) →L[ℂ] E) :
    ∀ (n : ℕ) (h : Fin n → K →L[ℂ] K), (∀ j, h j ∈ M) → (∀ j, IsSelfAdjoint (h j)) →
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → K →L[ℂ] K), 0 < Fintype.card ι ∧
      (∀ i, x i ∈ M) ∧ (∀ i, IsSelfAdjoint (x i)) ∧
      ∑ i, ‖u (x i)‖ ^ 2 = (Fintype.card ι : ℝ) * ∑ j, ‖u (h j)‖ ^ 2 ∧
      (∀ a : K →L[ℂ] K, ∑ i, x i * a * x i = Fintype.card ι • ∑ j, h j * a * h j) ∧
      ∑ i, x i * x i * (x i * x i) ≤ Fintype.card ι •
        ((∑ j, h j * h j) * (∑ j, h j * h j) +
          (2 : ℕ) • ∑ j, h j * (∑ k, h k * h k) * h j) := by
  intro n
  induction n with
  | zero =>
    intro h _ _
    refine ⟨Unit, inferInstance, fun _ => 0, by simp, fun _ => M.zero_mem,
      fun _ => IsSelfAdjoint.zero _, by simp, by simp, by simp⟩
  | succ n ih =>
    intro h hM hsa
    obtain ⟨ι, inst, x, hcard, hxM, hxsa, hu, hq, h4⟩ :=
      ih (fun j => h j.castSucc) (fun j => hM _) (fun j => hsa _)
    set g := h (Fin.last n) with hg
    set S := ∑ j : Fin n, h j.castSucc * h j.castSucc with hS
    set N := Fintype.card ι with hN
    have hgsa : IsSelfAdjoint g := hsa _
    have hx2 : ∑ i, x i * x i = N • S := by
      have := hq 1
      simpa using this
    refine ⟨ι ⊕ ι, inferInstance, Sum.elim (fun i => x i + g) (fun i => x i - g), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Fintype.card_sum]; omega
    · rintro (i | i)
      · exact add_mem (hxM i) (hM _)
      · exact sub_mem (hxM i) (hM _)
    · rintro (i | i)
      · exact (hxsa i).add hgsa
      · exact (hxsa i).sub hgsa
    · rw [Fintype.sum_sum_type, Fin.sum_univ_castSucc, ← Finset.sum_add_distrib, Fintype.card_sum]
      simp only [Sum.elim_inl, Sum.elim_inr, map_add, map_sub, groth_parallelogram]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hu, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      push_cast
      ring
    · intro a
      rw [Fintype.sum_sum_type, Fin.sum_univ_castSucc, ← Finset.sum_add_distrib, Fintype.card_sum]
      simp only [Sum.elim_inl, Sum.elim_inr]
      have ht : ∀ i, (x i + g) * a * (x i + g) + (x i - g) * a * (x i - g) =
          (2 : ℕ) • (x i * a * x i) + (2 : ℕ) • (g * a * g) := fun i => by noncomm_ring
      simp only [ht]
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, hq a, Finset.sum_const, Finset.card_univ]
      simp only [← hN, ← hg]
      module
    · rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Fintype.card_sum]
      simp only [Sum.elim_inl, Sum.elim_inr]
      refine (Finset.sum_le_sum fun i _ => groth_fourth (x i) g (hxsa i) hgsa).trans ?_
      have hmid : ∑ i, x i * (g * g) * x i = N • ∑ j : Fin n, h j.castSucc * (g * g) * h j.castSucc :=
        hq (g * g)
      have hL : ∑ i, (2 : ℕ) • (x i * x i * (x i * x i) + g * g * (g * g) + x i * x i * (g * g) +
            g * g * (x i * x i) + (2 : ℕ) • (x i * (g * g) * x i) +
            (2 : ℕ) • (g * (x i * x i) * g)) =
          (2 : ℕ) • (∑ i, x i * x i * (x i * x i)) + (2 : ℕ) • (N • (g * g * (g * g)) +
            N • (S * (g * g)) + N • (g * g * S) +
            (2 : ℕ) • (N • ∑ j : Fin n, h j.castSucc * (g * g) * h j.castSucc) +
            (2 : ℕ) • (N • (g * S * g))) := by
        rw [← Finset.smul_sum]
        simp only [Finset.sum_add_distrib, ← Finset.smul_sum, hmid, ← Finset.sum_mul,
          ← Finset.mul_sum, hx2, Finset.sum_const, Finset.card_univ]
        rw [← hN]
        simp only [smul_mul_assoc, mul_smul_comm]
        module
      rw [hL]
      have hR : (N + N) • ((∑ j : Fin (n + 1), h j * h j) * (∑ j : Fin (n + 1), h j * h j) +
            (2 : ℕ) • ∑ j : Fin (n + 1), h j * (∑ k : Fin (n + 1), h k * h k) * h j) =
          (2 : ℕ) • (N • (S * S + (2 : ℕ) • ∑ j : Fin n, h j.castSucc * S * h j.castSucc)) +
          (2 : ℕ) • (N • (g * g * (g * g)) +
            N • (S * (g * g)) + N • (g * g * S) +
            (2 : ℕ) • (N • ∑ j : Fin n, h j.castSucc * (g * g) * h j.castSucc) +
            (2 : ℕ) • (N • (g * S * g))) + (4 * N) • (g * g * (g * g)) := by
        simp only [Fin.sum_univ_castSucc, ← hS, ← hg, mul_add, add_mul, Finset.sum_add_distrib]
        have : g * (g * g) * g = g * g * (g * g) := by noncomm_ring
        rw [this]
        module
      rw [hR]
      have hg4 : 0 ≤ g * g * (g * g) := by
        have := star_mul_self_nonneg (g * g)
        rwa [star_mul, hgsa.star_eq] at this
      have h5 := nsmul_le_nsmul_right h4 2
      have h6 := nsmul_nonneg hg4 (4 * N)
      calc _ ≤ _ := add_le_add_left h5 _
        _ ≤ _ := le_add_of_nonneg_right h6

private lemma groth_norm_fourth {n : ℕ} (h : Fin n → K →L[ℂ] K) (hsa : ∀ j, IsSelfAdjoint (h j)) :
    ‖(∑ j, h j * h j) * (∑ j, h j * h j) + (2 : ℕ) • ∑ j, h j * (∑ k, h k * h k) * h j‖ ≤
      3 * ‖∑ j, h j * h j‖ ^ 2 := by
  set S := ∑ j, h j * h j with hS
  have hsq : ∀ j, 0 ≤ h j * h j := fun j => by
    have := star_mul_self_nonneg (h j)
    rwa [(hsa j).star_eq] at this
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => hsq j
  have hSle : S ≤ algebraMap ℝ (K →L[ℂ] K) ‖S‖ :=
    IsSelfAdjoint.le_algebraMap_norm_self (IsSelfAdjoint.of_nonneg hS0)
  have h1 : 0 ≤ ∑ j, h j * S * h j := Finset.sum_nonneg fun j _ => by
    have := star_left_conjugate_nonneg hS0 (h j)
    rwa [(hsa j).star_eq] at this
  have h2 : ∑ j, h j * S * h j ≤ ‖S‖ • S := by
    rw [hS, Finset.smul_sum]
    apply Finset.sum_le_sum
    intro j _
    have := star_left_conjugate_le_conjugate hSle (h j)
    rw [(hsa j).star_eq] at this
    refine this.trans (le_of_eq ?_)
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
  have h3 : ‖∑ j, h j * S * h j‖ ≤ ‖S‖ ^ 2 := by
    refine (CStarAlgebra.norm_le_norm_of_nonneg_of_le h1 h2).trans ?_
    rw [norm_smul, norm_norm, sq]
  have h4 : ‖S * S‖ ≤ ‖S‖ ^ 2 := by rw [sq]; exact norm_mul_le _ _
  have h5 : ‖(2 : ℕ) • ∑ j, h j * S * h j‖ ≤ 2 * ‖∑ j, h j * S * h j‖ := by
    rw [two_nsmul, two_mul]; exact norm_add_le _ _
  linarith [norm_add_le (S * S) ((2 : ℕ) • ∑ j, h j * S * h j)]

private lemma groth_trunc {x : K →L[ℂ] K} (hx : IsSelfAdjoint x) {s : ℝ} (hs : 0 < s) :
    ∃ f : ℝ → ℝ, ‖cfc f x‖ ≤ Real.sqrt s ∧
      (x - cfc f x) * (x - cfc f x) ≤ (16 * s)⁻¹ • (x * x * (x * x)) := by
  set l := Real.sqrt s with hl
  have hl0 : 0 < l := Real.sqrt_pos.mpr hs
  have hl2 : l ^ 2 = s := Real.sq_sqrt hs.le
  let f : ℝ → ℝ := fun t => max (-l) (min l t)
  have hf : Continuous f := by fun_prop
  refine ⟨f, ?_, ?_⟩
  · apply norm_cfc_le hl0.le
    intro t _
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · have hr : x - cfc f x = cfc (fun t => t - f t) x := by
      rw [cfc_sub (fun t : ℝ => t) f x continuousOn_id hf.continuousOn, cfc_id' ℝ x]
    have hr2 : (x - cfc f x) * (x - cfc f x) = cfc (fun t => (t - f t) * (t - f t)) x := by
      rw [hr]
      exact (cfc_mul (fun t : ℝ => t - f t) (fun t : ℝ => t - f t) x
        (continuous_id.sub hf).continuousOn (continuous_id.sub hf).continuousOn).symm
    have hx2 : x * x = cfc (fun t : ℝ => t * t) x := by
      rw [cfc_mul (fun t : ℝ => t) (fun t : ℝ => t) x continuousOn_id continuousOn_id, cfc_id' ℝ x]
    have hx4 : (16 * s)⁻¹ • (x * x * (x * x)) =
        cfc (fun t : ℝ => (16 * s)⁻¹ • (t * t * (t * t))) x := by
      rw [cfc_smul (16 * s)⁻¹ (fun t : ℝ => t * t * (t * t)) x (by fun_prop),
        cfc_mul (fun t : ℝ => t * t) (fun t : ℝ => t * t) x (by fun_prop) (by fun_prop), ← hx2]
    rw [hr2, hx4]
    apply cfc_mono _ (by fun_prop) (by fun_prop)
    intro t _
    change (t - f t) * (t - f t) ≤ (16 * s)⁻¹ * (t * t * (t * t))
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity), ← hl2]
    have hkey : |t - f t| * (4 * l) ≤ t ^ 2 := by
      by_cases h1 : t ≤ -l
      · have hft : f t = -l := by
          simp only [f]; rw [min_eq_right (by linarith), max_eq_left h1]
        rw [hft, abs_of_nonpos (by linarith)]
        nlinarith [sq_nonneg (t + 2 * l)]
      · by_cases h2 : t ≤ l
        · have hft : f t = t := by
            simp only [f]; rw [min_eq_right h2, max_eq_right (by linarith)]
          rw [hft, sub_self, abs_zero, zero_mul]; positivity
        · have hft : f t = l := by
            simp only [f]; rw [min_eq_left (by linarith), max_eq_right (by linarith)]
          rw [hft, abs_of_nonneg (by linarith)]
          nlinarith [sq_nonneg (t - 2 * l)]
    have hk2 := mul_self_le_mul_self (by positivity) hkey
    have habs : |t - f t| * |t - f t| = (t - f t) * (t - f t) := abs_mul_abs_self _
    calc (t - f t) * (t - f t) * (16 * l ^ 2)
        = |t - f t| * (4 * l) * (|t - f t| * (4 * l)) := by rw [← habs]; ring
      _ ≤ t ^ 2 * t ^ 2 := hk2
      _ = t * t * (t * t) := by ring

/-- `C` is an admissible constant for `u` on `M`. -/
private def GrothAdm (M : StarSubalgebra ℂ (K →L[ℂ] K)) (u : (K →L[ℂ] K) →L[ℂ] E) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (h : Fin n → K →L[ℂ] K), (∀ j, h j ∈ M) → (∀ j, IsSelfAdjoint (h j)) →
    ∑ j, ‖u (h j)‖ ^ 2 ≤ C * ‖∑ j, h j * h j‖

private lemma groth_improve {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hcfc : ∀ x ∈ M, ∀ f : ℝ → ℝ, cfc f x ∈ M)
    {u : (K →L[ℂ] K) →L[ℂ] E} {B : ℝ} (hB : 0 ≤ B) (hu : ∀ x ∈ M, ‖u x‖ ≤ B * ‖x‖)
    {C : ℝ} (hC : 0 ≤ C) (hadm : GrothAdm M u C) :
    GrothAdm M u (2 * B ^ 2 + 3 / 8 * C) := by
  intro n h hM hsa
  by_cases hS0 : ‖∑ j, h j * h j‖ = 0
  · have := hadm n h hM hsa
    rw [hS0, mul_zero] at this ⊢
    exact this
  obtain ⟨ι, inst, x, hcard, hxM, hxsa, hux, -, h4⟩ := groth_signs M u n h hM hsa
  have hN4 := groth_norm_fourth h hsa
  set s := ‖∑ j, h j * h j‖ with hs
  have hspos : 0 < s := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hS0)
  set N := Fintype.card ι
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hcard
  choose f hf1 hf2 using fun i => groth_trunc (hxsa i) hspos
  let y : ι → K →L[ℂ] K := fun i => cfc (f i) (x i)
  let r : ι → K →L[ℂ] K := fun i => x i - y i
  have hyM : ∀ i, y i ∈ M := fun i => hcfc _ (hxM i) _
  have hrM : ∀ i, r i ∈ M := fun i => sub_mem (hxM i) (hyM i)
  have hysa : ∀ i, IsSelfAdjoint (y i) := fun i => IsSelfAdjoint.cfc
  have hrsa : ∀ i, IsSelfAdjoint (r i) := fun i => (hxsa i).sub (hysa i)
  have hy2 : ∀ i, ‖u (y i)‖ ^ 2 ≤ B ^ 2 * s := fun i => by
    have h1 : ‖u (y i)‖ ≤ B * Real.sqrt s :=
      (hu _ (hyM i)).trans (mul_le_mul_of_nonneg_left (hf1 i) hB)
    calc ‖u (y i)‖ ^ 2 ≤ (B * Real.sqrt s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = B ^ 2 * s := by rw [mul_pow, Real.sq_sqrt hspos.le]
  have hx2 : ∀ i, ‖u (x i)‖ ^ 2 ≤ 2 * (B ^ 2 * s) + 2 * ‖u (r i)‖ ^ 2 := fun i => by
    have h1 : u (x i) = u (y i) + u (r i) := by rw [← map_add]; congr 1; simp [r]
    have h2 := groth_parallelogram (u (y i)) (u (r i))
    rw [h1]
    nlinarith [hy2 i, sq_nonneg ‖u (y i) - u (r i)‖]
  have hrr0 : 0 ≤ ∑ i, r i * r i := Finset.sum_nonneg fun i _ => by
    have := star_mul_self_nonneg (r i)
    rwa [(hrsa i).star_eq] at this
  have hrr : ‖∑ i, r i * r i‖ ≤ (16 * s)⁻¹ * (N * (3 * s ^ 2)) := by
    have h1 : ∑ i, r i * r i ≤ (16 * s)⁻¹ • ∑ i, x i * x i * (x i * x i) := by
      rw [Finset.smul_sum]; exact Finset.sum_le_sum fun i _ => hf2 i
    have h2 := h1.trans (smul_le_smul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ (16 * s)⁻¹))
    refine (CStarAlgebra.norm_le_norm_of_nonneg_of_le hrr0 h2).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (16 * s)⁻¹)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (norm_nsmul_le).trans ?_
    exact mul_le_mul_of_nonneg_left hN4 hNpos.le
  have hur : ∑ i, ‖u (r i)‖ ^ 2 ≤ C * ‖∑ i, r i * r i‖ := by
    let e := Fintype.equivFin ι
    have := hadm N (fun j => r (e.symm j)) (fun j => hrM _) (fun j => hrsa _)
    rw [e.symm.sum_comp (fun i => ‖u (r i)‖ ^ 2), e.symm.sum_comp (fun i => r i * r i)] at this
    exact this
  have hsum : (N : ℝ) * ∑ j, ‖u (h j)‖ ^ 2 ≤ N * ((2 * B ^ 2 + 3 / 8 * C) * s) := by
    rw [← hux]
    calc ∑ i, ‖u (x i)‖ ^ 2 ≤ ∑ i, (2 * (B ^ 2 * s) + 2 * ‖u (r i)‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => hx2 i
      _ = N * (2 * (B ^ 2 * s)) + 2 * ∑ i, ‖u (r i)‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Finset.mul_sum]
      _ ≤ N * (2 * (B ^ 2 * s)) + 2 * (C * ((16 * s)⁻¹ * (N * (3 * s ^ 2)))) := by
          have := hur.trans (mul_le_mul_of_nonneg_left hrr hC)
          linarith
      _ = N * ((2 * B ^ 2 + 3 / 8 * C) * s) := by field_simp; ring
  exact le_of_mul_le_mul_left hsum hNpos

private lemma groth_four {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hcfc : ∀ x ∈ M, ∀ f : ℝ → ℝ, cfc f x ∈ M)
    {u : (K →L[ℂ] K) →L[ℂ] E} {B : ℝ} (hB : 0 ≤ B) (hu : ∀ x ∈ M, ‖u x‖ ≤ B * ‖x‖)
    {C : ℝ} (hC : 0 ≤ C) (hadm : GrothAdm M u C) : GrothAdm M u (4 * B ^ 2) := by
  have hiter : ∀ k : ℕ, GrothAdm M u (4 * B ^ 2 + (3 / 8 : ℝ) ^ k * C) := by
    intro k
    induction k with
    | zero =>
      intro n h hM hsa
      refine (hadm n h hM hsa).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      nlinarith [sq_nonneg B]
    | succ k ih =>
      intro n h hM hsa
      refine (groth_improve hcfc hB hu (by positivity) ih n h hM hsa).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [pow_succ (3 / 8 : ℝ) k]
      nlinarith [sq_nonneg B]
  intro n h hM hsa
  have hlim : Filter.Tendsto (fun k : ℕ => (4 * B ^ 2 + (3 / 8 : ℝ) ^ k * C) * ‖∑ j, h j * h j‖)
      Filter.atTop (nhds ((4 * B ^ 2 + 0 * C) * ‖∑ j, h j * h j‖)) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const C).const_add
      _).mul_const _
  have := ge_of_tendsto' hlim (fun k => hiter k n h hM hsa)
  simpa using this

private lemma groth_functional {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (φ : (K →L[ℂ] K) →L[ℂ] ℂ) {B : ℝ} (hB : 0 ≤ B) (hφ : ∀ x ∈ M, ‖φ x‖ ≤ B * ‖x‖)
    (n : ℕ) (h : Fin n → K →L[ℂ] K) (hM : ∀ j, h j ∈ M) (hsa : ∀ j, IsSelfAdjoint (h j)) :
    ∑ j, ‖φ (h j)‖ ^ 2 ≤ B ^ 2 * ‖∑ j, h j * h j‖ := by
  set L := ∑ j, ‖φ (h j)‖ ^ 2 with hL
  set S := ∑ j, h j * h j with hS
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun j _ => sq_nonneg _
  let z : K →L[ℂ] K := ∑ j, (starRingEnd ℂ (φ (h j))) • h j
  have hzM : z ∈ M := sum_mem fun j _ => M.smul_mem (hM j) _
  have hφz : φ z = (L : ℂ) := by
    simp only [z, map_sum, map_smul, smul_eq_mul, hL, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hrow : ∀ ξ : K, ∑ j, ‖h j ξ‖ ^ 2 ≤ ‖S‖ * ‖ξ‖ ^ 2 := by
    intro ξ
    have h1 : ∑ j, ‖h j ξ‖ ^ 2 = (⟪S ξ, ξ⟫_ℂ).re := by
      rw [hS, _root_.sum_apply, sum_inner, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hadj : ContinuousLinearMap.adjoint (h j) = h j := hsa j
      have h2 : ⟪(h j * h j) ξ, ξ⟫_ℂ = ⟪h j ξ, h j ξ⟫_ℂ := by
        change ⟪h j (h j ξ), ξ⟫_ℂ = _
        conv_lhs => rw [← hadj]
        rw [adjoint_inner_left, hadj]
      rw [h2, inner_self_eq_norm_sq_to_K]
      change _ = (((‖h j ξ‖ : ℝ) : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [h1]
    calc (⟪S ξ, ξ⟫_ℂ).re ≤ ‖⟪S ξ, ξ⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖S ξ‖ * ‖ξ‖ := norm_inner_le_norm _ _
      _ ≤ ‖S‖ * ‖ξ‖ * ‖ξ‖ := mul_le_mul_of_nonneg_right (S.le_opNorm ξ) (norm_nonneg _)
      _ = ‖S‖ * ‖ξ‖ ^ 2 := by ring
  have hz : ‖z‖ ≤ Real.sqrt (L * ‖S‖) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro ξ
    have h1 : ‖z ξ‖ ≤ ∑ j, ‖φ (h j)‖ * ‖h j ξ‖ := by
      simp only [z, _root_.sum_apply]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      apply Finset.sum_congr rfl
      intro j _
      change ‖(starRingEnd ℂ (φ (h j))) • (h j ξ)‖ = _
      rw [norm_smul, RCLike.norm_conj]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖φ (h j)‖) (fun j => ‖h j ξ‖)
    have h3 : ‖z ξ‖ ^ 2 ≤ L * ‖S‖ * ‖ξ‖ ^ 2 := by
      calc ‖z ξ‖ ^ 2 ≤ (∑ j, ‖φ (h j)‖ * ‖h j ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ L * ∑ j, ‖h j ξ‖ ^ 2 := h2
        _ ≤ L * (‖S‖ * ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_left (hrow ξ) hL0
        _ = _ := by ring
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hL0 (norm_nonneg _))]
    exact h3
  have hfin : L ≤ B * Real.sqrt (L * ‖S‖) := by
    have h1 := (hφ z hzM).trans (mul_le_mul_of_nonneg_left hz hB)
    rwa [hφz, Complex.norm_real, Real.norm_of_nonneg hL0] at h1
  have hsq : L ^ 2 ≤ B ^ 2 * (L * ‖S‖) := by
    calc L ^ 2 ≤ (B * Real.sqrt (L * ‖S‖)) ^ 2 := pow_le_pow_left₀ hL0 hfin 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt (mul_nonneg hL0 (norm_nonneg _))]
  rcases hL0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have : L * L ≤ L * (B ^ 2 * ‖S‖) := by nlinarith
    exact le_of_mul_le_mul_left this h0

private lemma groth_finite [FiniteDimensional ℂ E] {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    {u : (K →L[ℂ] K) →L[ℂ] E} {B : ℝ} (hB : 0 ≤ B) (hu : ∀ x ∈ M, ‖u x‖ ≤ B * ‖x‖) :
    GrothAdm M u (Module.finrank ℂ E * B ^ 2) := by
  intro n h hM hsa
  let b := stdOrthonormalBasis ℂ E
  have hb : ∀ i, ∑ j, ‖⟪b i, u (h j)⟫_ℂ‖ ^ 2 ≤ B ^ 2 * ‖∑ j, h j * h j‖ := by
    intro i
    refine groth_functional ((innerSL ℂ (b i)).comp u) hB ?_ n h hM hsa
    intro x hx
    change ‖⟪b i, u x⟫_ℂ‖ ≤ _
    refine (norm_inner_le_norm _ _).trans ?_
    rw [b.orthonormal.1 i, one_mul]
    exact hu x hx
  calc ∑ j, ‖u (h j)‖ ^ 2 = ∑ j, ∑ i, ‖⟪b i, u (h j)⟫_ℂ‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ => (b.sum_sq_norm_inner_right (u (h j))).symm
    _ = ∑ i, ∑ j, ‖⟪b i, u (h j)⟫_ℂ‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ _i : Fin (Module.finrank ℂ E), B ^ 2 * ‖∑ j, h j * h j‖ :=
        Finset.sum_le_sum fun i _ => hb i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Self-adjoint noncommutative little Grothendieck inequality with constant `4`. -/
private lemma groth_main {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hVNA : Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M)
    (u : (K →L[ℂ] K) →L[ℂ] K) (B : ℝ) (hB : 0 ≤ B) (hu : ∀ x ∈ M, ‖u x‖ ≤ B * ‖x‖)
    (n : ℕ) (h : Fin n → K →L[ℂ] K) (hM : ∀ j, h j ∈ M) (hsa : ∀ j, IsSelfAdjoint (h j)) :
    ∑ j, ‖u (h j)‖ ^ 2 ≤ 4 * B ^ 2 * ‖∑ j, h j * h j‖ := by
  have hcfc : ∀ x ∈ M, ∀ f : ℝ → ℝ, cfc f x ∈ M := by
    intro x hx f
    change cfc f x ∈ (M : Set (K →L[ℂ] K))
    rw [← hVNA]
    intro Z hZ
    exact (Commute.cfc_real (a := x) (b := Z) (hZ x hx) f).eq.symm
  let V : Submodule ℂ K := Submodule.span ℂ (Set.range fun j => u (h j))
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let u' : (K →L[ℂ] K) →L[ℂ] V := V.orthogonalProjectionOnto.comp u
  have hu' : ∀ x ∈ M, ‖u' x‖ ≤ B * ‖x‖ := fun x hx =>
    (V.norm_orthogonalProjectionOnto_apply_le (u x)).trans (hu x hx)
  have heq : ∀ j, ‖u' (h j)‖ = ‖u (h j)‖ := fun j => by
    have hm : u (h j) ∈ V := Submodule.subset_span ⟨j, rfl⟩
    change ‖V.starProjection (u (h j))‖ = _
    rw [Submodule.starProjection_eq_self_iff.mpr hm]
  have := groth_four hcfc hB hu' (by positivity) (groth_finite hB hu') n h hM hsa
  simpa only [heq] using this

end Groth

section SecB

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def diagOp (n : ℕ) (T : H →L[ℂ] H) :
    PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => T.comp (PiLp.proj 2 (fun _ : Fin n => H) i))

private lemma diagOp_apply (n : ℕ) (T : H →L[ℂ] H) (w : PiLp 2 (fun _ : Fin n => H)) (i : Fin n) :
    diagOp n T w i = T (w i) := rfl

private lemma diagOp_adjoint (n : ℕ) (X : H →L[ℂ] H) :
    ContinuousLinearMap.adjoint (diagOp n X) = diagOp n (ContinuousLinearMap.adjoint X) := by
  apply ContinuousLinearMap.ext
  intro w₁
  apply ext_inner_right ℂ
  intro w₂
  rw [adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact (adjoint_inner_left X (w₂ i) (w₁ i)).symm

private lemma diagOp_mul (n : ℕ) (X Y : H →L[ℂ] H) :
    diagOp n (X * Y) = diagOp n X * diagOp n Y := by
  ext w i; rfl

private lemma diagOp_one (n : ℕ) :
    diagOp n (1 : H →L[ℂ] H) = 1 := by
  ext w i; rfl

private lemma isSelfAdjoint_starProjection_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (L : Submodule ℂ E) [L.HasOrthogonalProjection] :
    IsSelfAdjoint L.starProjection := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  exact Submodule.inner_starProjection_left_eq_right L x y

private lemma isStarProjection_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (L : Submodule ℂ E) [L.HasOrthogonalProjection] :
    IsStarProjection L.starProjection :=
  ⟨Submodule.isIdempotentElem_starProjection L, isSelfAdjoint_starProjection_sub L⟩

private lemma starProjection_norm_apply_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {P : E →L[ℂ] E} (hP : IsStarProjection P) (x : E) :
    ‖P x‖ ≤ ‖x‖ := by
  have hsa : ContinuousLinearMap.adjoint P = P := hP.isSelfAdjoint
  have hsq : ‖P x‖ ^ 2 ≤ ‖P x‖ * ‖x‖ := by
    have h1 : (‖P x‖ : ℝ) ^ 2 = RCLike.re ⟪P x, P x⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]
      change ‖P x‖ ^ 2 = (((‖P x‖ : ℝ) : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have h2 : ⟪P x, P x⟫_ℂ = ⟪P x, x⟫_ℂ := by
      calc ⟪P x, P x⟫_ℂ = ⟪ContinuousLinearMap.adjoint P (P x), x⟫_ℂ := by
            rw [← adjoint_inner_left]
        _ = ⟪(P * P) x, x⟫_ℂ := by rw [hsa]; rfl
        _ = ⟪P x, x⟫_ℂ := by rw [hP.isIdempotentElem.eq]
    rw [h1, h2]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_cases hx : ‖P x‖ = 0
  · rw [hx]; exact norm_nonneg x
  · have hpos : 0 < ‖P x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    nlinarith

private lemma isClosed_centralizer_wot (M : Set (H →L[ℂ] H)) :
    IsClosed (ContinuousLinearMapWOT.ofCLM '' Set.centralizer M : Set (H →WOT[ℂ] H)) := by
  have heq : (ContinuousLinearMapWOT.ofCLM '' Set.centralizer M : Set (H →WOT[ℂ] H)) =
      ⋂ Y ∈ M, ⋂ a : H, ⋂ b : H,
        {A : H →WOT[ℂ] H |
          (innerSL ℂ b) (A (Y a)) = (innerSL ℂ (ContinuousLinearMap.adjoint Y b)) (A a)} := by
    ext A
    simp only [Set.mem_image, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro ⟨X, hX, rfl⟩ Y hY a b
      have hYX : Y * X = X * Y := hX Y hY
      change ⟪b, X (Y a)⟫_ℂ = ⟪ContinuousLinearMap.adjoint Y b, X a⟫_ℂ
      rw [adjoint_inner_left]
      exact congrArg (fun f : H →L[ℂ] H => ⟪b, f a⟫_ℂ) hYX.symm
    · intro h
      refine ⟨A.toCLM, ?_, rfl⟩
      intro Y hY
      ext a
      apply ext_inner_left ℂ
      intro b
      have hab := h Y hY a b
      change ⟪b, A.toCLM (Y a)⟫_ℂ = ⟪ContinuousLinearMap.adjoint Y b, A.toCLM a⟫_ℂ at hab
      rw [adjoint_inner_left] at hab
      exact hab.symm
  rw [heq]
  apply isClosed_biInter
  intro Y _
  apply isClosed_iInter
  intro a
  apply isClosed_iInter
  intro b
  exact isClosed_eq
    (ContinuousLinearMapWOT.continuous_dual_apply (Y a) (innerSL ℂ b))
    (ContinuousLinearMapWOT.continuous_dual_apply a (innerSL ℂ (ContinuousLinearMap.adjoint Y b)))

private lemma isCompact_closedBall_wot (T : H →L[ℂ] H) {r : ℝ} (hr : 0 ≤ r) :
    IsCompact (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r : Set (H →WOT[ℂ] H)) := by
  have hshift : (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r : Set (H →WOT[ℂ] H)) =
      (fun A : H →WOT[ℂ] H => ContinuousLinearMapWOT.ofCLM T + A) ''
        (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) r) := by
    ext A
    simp only [Set.mem_image, Metric.mem_closedBall, dist_eq_norm, sub_zero]
    constructor
    · rintro ⟨X, hX, rfl⟩
      refine ⟨ContinuousLinearMapWOT.ofCLM (X - T), ⟨X - T, hX, rfl⟩, ?_⟩
      apply ContinuousLinearMapWOT.toCLM_injective
      change T + (X - T) = X
      abel
    · rintro ⟨_, ⟨Z, hZ, rfl⟩, rfl⟩
      refine ⟨T + Z, ?_, ?_⟩
      · simpa using hZ
      · rfl
  rw [hshift]
  apply IsCompact.image _ (continuous_const.add continuous_id)
  set K : Set (H →WOT[ℂ] H) := ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) r
  set ind := ContinuousLinearMapWOT.inducingFn (RingHom.id ℂ) H H
  rw [(ContinuousLinearMapWOT.isInducing_inducingFn (σ := RingHom.id ℂ) (E := H) (F := H)).isCompact_iff]
  set B : Set ((H × StrongDual ℂ H) → ℂ) :=
    Set.univ.pi (fun p => Metric.closedBall (0 : ℂ) (r * ‖p.1‖ * ‖p.2‖))
  have hB_cpct : IsCompact B := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hsub : ind '' K ⊆ B := by
    rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩ p _
    simp only [Metric.mem_closedBall, dist_zero_right] at hA ⊢
    change ‖p.2 (A p.1)‖ ≤ r * ‖p.1‖ * ‖p.2‖
    calc ‖p.2 (A p.1)‖ ≤ ‖p.2‖ * ‖A p.1‖ := p.2.le_opNorm _
      _ ≤ ‖p.2‖ * (‖A‖ * ‖p.1‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖p.2‖ * (r * ‖p.1‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) (norm_nonneg _)
      _ = r * ‖p.1‖ * ‖p.2‖ := by ring
  have hclosed : IsClosed (ind '' K) := by
    rw [← closure_subset_iff_isClosed]
    intro φ hφ
    have hpt : ∀ (F : ((H × StrongDual ℂ H) → ℂ) → ℂ), Continuous F →
        (∀ A : H →L[ℂ] H, ‖A‖ ≤ r → F (ind (ContinuousLinearMapWOT.ofCLM A)) = 0) →
        F φ = 0 := by
      intro F hF hzero
      have hmem : φ ∈ closure (F ⁻¹' {0}) := by
        apply closure_mono _ hφ
        rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
        simp only [Metric.mem_closedBall, dist_zero_right] at hA
        exact hzero A hA
      have hcl : IsClosed (F ⁻¹' {0}) := isClosed_singleton.preimage hF
      rw [hcl.closure_eq] at hmem
      exact hmem
    have hbound : ∀ x y, ‖φ (x, y)‖ ≤ r * ‖x‖ * ‖y‖ := by
      intro x y
      have hcl : IsClosed {ψ : (H × StrongDual ℂ H) → ℂ | ‖ψ (x, y)‖ ≤ r * ‖x‖ * ‖y‖} :=
        isClosed_le (continuous_norm.comp (continuous_apply (x, y))) continuous_const
      have hmem : φ ∈ closure {ψ : (H × StrongDual ℂ H) → ℂ | ‖ψ (x, y)‖ ≤ r * ‖x‖ * ‖y‖} := by
        apply closure_mono _ hφ
        rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
        have hb := hsub ⟨ContinuousLinearMapWOT.ofCLM A, ⟨A, hA, rfl⟩, rfl⟩ (x, y) trivial
        simpa [Metric.mem_closedBall, dist_zero_right] using hb
      rw [hcl.closure_eq] at hmem
      exact hmem
    have hadd_x : ∀ x₁ x₂ y, φ (x₁ + x₂, y) = φ (x₁, y) + φ (x₂, y) := fun x₁ x₂ y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x₁ + x₂, y) - (ψ (x₁, y) + ψ (x₂, y)))
        ((continuous_apply _).sub ((continuous_apply _).add (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn, map_add])
    have hsmul_x : ∀ (c : ℂ) x y, φ (c • x, y) = c * φ (x, y) := fun c x y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (c • x, y) - c * ψ (x, y))
        ((continuous_apply _).sub (continuous_const.mul (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn, map_smul])
    have hadd_y : ∀ x y₁ y₂, φ (x, y₁ + y₂) = φ (x, y₁) + φ (x, y₂) := fun x y₁ y₂ =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x, y₁ + y₂) - (ψ (x, y₁) + ψ (x, y₂)))
        ((continuous_apply _).sub ((continuous_apply _).add (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn])
    have hsmul_y : ∀ (c : ℂ) x y, φ (x, c • y) = c * φ (x, y) := fun c x y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x, c • y) - c * ψ (x, y))
        ((continuous_apply _).sub (continuous_const.mul (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn])
    let lfun : H → StrongDual ℂ H := fun x =>
      LinearMap.mkContinuous
        { toFun := fun z => star (φ (x, innerSL ℂ z))
          map_add' := fun z₁ z₂ => by simp [map_add, hadd_y]
          map_smul' := fun c z => by
            simp only [map_smulₛₗ, RingHom.id_apply, starRingEnd_apply, hsmul_y, star_mul',
              star_star, smul_eq_mul] }
        (r * ‖x‖)
        (fun z => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_star]
          have := hbound x (innerSL ℂ z)
          rwa [innerSL_apply_norm] at this)
    let Af : H → H := fun x => (InnerProductSpace.toDual ℂ H).symm (lfun x)
    have hAf_inner : ∀ x z : H, ⟪z, Af x⟫_ℂ = φ (x, innerSL ℂ z) := by
      intro x z
      have h1 : ⟪Af x, z⟫_ℂ = lfun x z := InnerProductSpace.toDual_symm_apply
      have h2 : ⟪z, Af x⟫_ℂ = star (⟪Af x, z⟫_ℂ) := (inner_conj_symm z (Af x)).symm
      rw [h2, h1]
      change star (star (φ (x, innerSL ℂ z))) = φ (x, innerSL ℂ z)
      exact star_star _
    let A : H →L[ℂ] H := LinearMap.mkContinuous
      { toFun := Af
        map_add' := fun x₁ x₂ => by
          apply ext_inner_left ℂ
          intro z
          rw [inner_add_right, hAf_inner, hAf_inner, hAf_inner, hadd_x]
        map_smul' := fun c x => by
          apply ext_inner_left ℂ
          intro z
          rw [inner_smul_right, hAf_inner, hAf_inner, hsmul_x]; rfl }
      r
      (fun x => by
        change ‖Af x‖ ≤ r * ‖x‖
        have h1 : ‖Af x‖ = ‖lfun x‖ := (InnerProductSpace.toDual ℂ H).symm.norm_map _
        rw [h1]
        exact LinearMap.mkContinuous_norm_le _ (mul_nonneg hr (norm_nonneg x)) _)
    have hAn : ‖A‖ ≤ r := LinearMap.mkContinuous_norm_le _ hr _
    refine ⟨ContinuousLinearMapWOT.ofCLM A, ⟨A, by simpa [Metric.mem_closedBall] using hAn, rfl⟩, ?_⟩
    funext ⟨x, y⟩
    set z : H := (InnerProductSpace.toDual ℂ H).symm y
    have hy_eq : y = innerSL ℂ z := by
      ext w
      change y w = ⟪z, w⟫_ℂ
      exact (InnerProductSpace.toDual_symm_apply).symm
    rw [hy_eq]
    exact hAf_inner x z
  exact hB_cpct.of_isClosed_subset hclosed hsub

private lemma wot_functional_eq_fin_sum (f : StrongDual ℂ (H →WOT[ℂ] H)) :
    ∃ (m : ℕ) (x y : Fin m → H), ∀ A : H →L[ℂ] H,
      f (ContinuousLinearMapWOT.ofCLM A) = ∑ i : Fin m, ⟪y i, A (x i)⟫_ℂ := by
  classical
  have hmem : f ⁻¹' Metric.ball (0 : ℂ) 1 ∈ nhds (0 : H →WOT[ℂ] H) :=
    f.continuous.continuousAt.preimage_mem_nhds (by simp [Metric.ball_mem_nhds])
  rw [(ContinuousLinearMapWOT.hasBasis_seminorms (σ := RingHom.id ℂ) (E := H) (F := H)).mem_iff] at hmem
  rcases hmem with ⟨U, hU, hsub⟩
  rw [SeminormFamily.basisSets_iff] at hU
  rcases hU with ⟨s, r, hr, rfl⟩
  let Φ : (H →WOT[ℂ] H) →ₗ[ℂ] (s → ℂ) :=
    { toFun := fun A p => p.1.2 (A p.1.1)
      map_add' := fun A B => by ext p; simp
      map_smul' := fun c A => by ext p; simp }
  have hker : LinearMap.ker Φ ≤ LinearMap.ker f.toLinearMap := by
    intro A hA
    rw [LinearMap.mem_ker] at hA ⊢
    by_contra hfA
    have hfpos : 0 < ‖f A‖ := norm_pos_iff.mpr hfA
    set c : ℂ := ((‖f A‖⁻¹ * 2 : ℝ) : ℂ)
    have hcA : c • A ∈ (s.sup (ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H)).ball 0 r := by
      rw [Seminorm.mem_ball_zero]
      have hsup0 : (s.sup (ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H)) (c • A) = 0 := by
        apply le_antisymm _ (apply_nonneg _ _)
        rw [Seminorm.finset_sup_apply]
        have hle_nn : (s.sup (fun p => (⟨ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H p (c • A),
            apply_nonneg _ _⟩ : NNReal))) ≤ (0 : NNReal) := by
          apply Finset.sup_le
          intro p hp
          change ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H p (c • A) ≤ 0
          have hp0 : p.2 (A p.1) = 0 := congrFun hA ⟨p, hp⟩
          change ‖p.2 ((c • A) p.1)‖ ≤ 0
          have : p.2 ((c • A) p.1) = c * p.2 (A p.1) := by simp
          rw [this, hp0, mul_zero, norm_zero]
        exact_mod_cast hle_nn
      rw [hsup0]
      exact hr
    have hball := hsub hcA
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, map_smul, norm_smul] at hball
    have hc_norm : ‖c‖ = ‖f A‖⁻¹ * 2 := by
      simp [c, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hfpos.le) (by norm_num : (0 : ℝ) ≤ 2))]
    rw [hc_norm, mul_assoc, mul_comm 2, ← mul_assoc, inv_mul_cancel₀ hfpos.ne', one_mul] at hball
    linarith
  let fQ : ((H →WOT[ℂ] H) ⧸ LinearMap.ker Φ) →ₗ[ℂ] ℂ :=
    Submodule.liftQ (LinearMap.ker Φ) f.toLinearMap hker
  let eRange : ((H →WOT[ℂ] H) ⧸ LinearMap.ker Φ) ≃ₗ[ℂ] LinearMap.range Φ := Φ.quotKerEquivRange
  let fR : LinearMap.range Φ →ₗ[ℂ] ℂ := fQ.comp eRange.symm.toLinearMap
  obtain ⟨g, hg⟩ := LinearMap.exists_extend fR
  let eFin : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  refine ⟨Fintype.card s, fun i => (eFin.symm i).1.1,
    fun i => star (g (Pi.single (M := fun _ : s => ℂ) (eFin.symm i) (1 : ℂ))) •
      (InnerProductSpace.toDual ℂ H).symm (eFin.symm i).1.2, ?_⟩
  intro A
  have hf_eq : f (ContinuousLinearMapWOT.ofCLM A) = g (Φ (ContinuousLinearMapWOT.ofCLM A)) := by
    have h1 : f (ContinuousLinearMapWOT.ofCLM A) =
        fR (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A)) := by
      change f.toLinearMap (ContinuousLinearMapWOT.ofCLM A) =
        fQ (eRange.symm (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A)))
      have h2 : eRange.symm (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A)) =
          Submodule.Quotient.mk (ContinuousLinearMapWOT.ofCLM A) := by
        apply eRange.injective
        rw [LinearEquiv.apply_symm_apply]
        rfl
      rw [h2]
      rfl
    rw [h1]
    exact (LinearMap.congr_fun hg (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A))).symm
  rw [hf_eq]
  have hpi : Φ (ContinuousLinearMapWOT.ofCLM A) =
      ∑ p : s, (Φ (ContinuousLinearMapWOT.ofCLM A) p) • Pi.single (M := fun _ : s => ℂ) p (1 : ℂ) := by
    ext q
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hpi, map_sum]
  rw [← eFin.symm.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_smul, smul_eq_mul, inner_smul_left, star_star, Φ, LinearMap.coe_mk, AddHom.coe_mk]
  have hdual : ⟪(InnerProductSpace.toDual ℂ H).symm (eFin.symm i).1.2, A (eFin.symm i).1.1⟫_ℂ =
      (eFin.symm i).1.2 (A (eFin.symm i).1.1) := InnerProductSpace.toDual_symm_apply
  rw [hdual, mul_comm, ← Complex.star_def, star_star]
  rfl

private lemma finite_rank_svd_normalize {m : ℕ} (x y : Fin m → H) (T : H →L[ℂ] H)
    {S : Set (H →L[ℂ] H)} {r' δ : ℝ} (hr'0 : 0 < r') (hδ : 0 < δ)
    (hann : ∀ X ∈ S, ∑ i : Fin m, ⟪y i, X (x i)⟫_ℂ = 0)
    (hsep : ∀ Z : H →L[ℂ] H, ‖Z‖ ≤ 1 →
      r' * ‖∑ i : Fin m, ⟪y i, Z (x i)⟫_ℂ‖ ≤ ‖∑ i : Fin m, ⟪y i, T (x i)⟫_ℂ‖ - δ) :
    ∃ (n : ℕ) (u v : Fin n → H),
      (∑ j, ‖u j‖ ^ 2 ≤ 1) ∧ (∑ j, ‖v j‖ ^ 2 ≤ 1) ∧
      (∀ X ∈ S, ∑ j, ⟪X (u j), v j⟫_ℂ = 0) ∧
      r' < ‖∑ j, ⟪T (u j), v j⟫_ℂ‖ := by
  let φ : (H →L[ℂ] H) → ℂ := fun A => ∑ i : Fin m, ⟪y i, A (x i)⟫_ℂ
  let F : H →L[ℂ] H := ∑ i : Fin m, (innerSL ℂ (y i)).smulRight (x i)
  have hF_apply : ∀ w : H, F w = ∑ i : Fin m, ⟪y i, w⟫_ℂ • x i := by
    intro w; simp [F]
  let W : Submodule ℂ H := Submodule.span ℂ (Set.range y)
  haveI : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range y)
  have hFadj_mem : ∀ z : H, ContinuousLinearMap.adjoint F z ∈ W := by
    intro z
    have hFadj : ContinuousLinearMap.adjoint F z = ∑ i : Fin m, ⟪x i, z⟫_ℂ • y i := by
      apply ext_inner_right ℂ
      intro w
      rw [adjoint_inner_left, hF_apply, inner_sum, sum_inner]
      apply Finset.sum_congr rfl
      intro i _
      simp only [inner_smul_right, inner_smul_left, inner_conj_symm]
      ring
    rw [hFadj]
    exact Submodule.sum_mem W fun i _ => Submodule.smul_mem W _ (Submodule.subset_span ⟨i, rfl⟩)
  let G : W →ₗ[ℂ] W :=
    { toFun := fun w => ⟨ContinuousLinearMap.adjoint F (F w.1), hFadj_mem _⟩
      map_add' := fun w₁ w₂ => by ext; simp [map_add]
      map_smul' := fun c w => by ext; simp [map_smul] }
  have hG_sym : G.IsSymmetric := by
    intro w₁ w₂
    change ⟪ContinuousLinearMap.adjoint F (F w₁.1), w₂.1⟫_ℂ =
      ⟪w₁.1, ContinuousLinearMap.adjoint F (F w₂.1)⟫_ℂ
    rw [adjoint_inner_left, adjoint_inner_right]
  set d : ℕ := Module.finrank ℂ W
  let b : OrthonormalBasis (Fin d) ℂ W := hG_sym.eigenvectorBasis rfl
  let ev : Fin d → ℝ := hG_sym.eigenvalues rfl
  have hGb : ∀ j : Fin d, G (b j) = (ev j : ℂ) • b j := fun j => by
    apply b.repr.injective
    ext k
    rw [hG_sym.eigenvectorBasis_apply_self_apply rfl (b j) k, map_smul, PiLp.smul_apply]
    simp only [smul_eq_mul]
    rw [b.repr_self]
    by_cases hkj : k = j
    · subst hkj; simp [ev]
    · simp [EuclideanSpace.single_apply, hkj]
  have hFF : ∀ j k : Fin d, ⟪F (b j).1, F (b k).1⟫_ℂ = if j = k then (ev j : ℂ) else 0 := by
    intro j k
    have h1 : ⟪F (b j).1, F (b k).1⟫_ℂ = ⟪(G (b j)).1, (b k).1⟫_ℂ := by
      rw [← adjoint_inner_left]; rfl
    rw [h1, hGb j]
    change ⟪(ev j : ℂ) • (b j), b k⟫_ℂ = _
    rw [inner_smul_left, Complex.conj_ofReal, orthonormal_iff_ite.mp b.orthonormal j k]
    split_ifs <;> simp
  have hev_nn : ∀ j : Fin d, 0 ≤ ev j := by
    intro j
    have h1 := hFF j j
    simp only [↓reduceIte] at h1
    have hre := congrArg Complex.re h1
    rw [inner_self_eq_norm_sq_to_K] at hre
    change (((‖F (b j).1‖ : ℝ) : ℂ) ^ 2).re = ev j at hre
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    rw [← hre]
    exact sq_nonneg _
  let σ : Fin d → ℝ := fun j => Real.sqrt (ev j)
  have hσ_sq : ∀ j : Fin d, σ j ^ 2 = ev j := fun j => Real.sq_sqrt (hev_nn j)
  have hσ_nn : ∀ j : Fin d, 0 ≤ σ j := fun j => Real.sqrt_nonneg _
  have hF_norm : ∀ j : Fin d, ‖F (b j).1‖ = σ j := by
    intro j
    have h1 := hFF j j
    simp only [↓reduceIte] at h1
    have hre := congrArg Complex.re h1
    rw [inner_self_eq_norm_sq_to_K] at hre
    change (((‖F (b j).1‖ : ℝ) : ℂ) ^ 2).re = ev j at hre
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    rw [← hσ_sq j] at hre
    nlinarith [norm_nonneg (F (b j).1), hσ_nn j]
  let gvec : Fin d → H := fun j => if σ j = 0 then 0 else ((σ j : ℂ)⁻¹) • F (b j).1
  have hg_inner : ∀ j k : Fin d, ⟪gvec j, gvec k⟫_ℂ = if j = k ∧ σ j ≠ 0 then 1 else 0 := by
    intro j k
    by_cases hj : σ j = 0
    · simp [gvec, hj]
    by_cases hk : σ k = 0
    · by_cases hjk : j = k
      · subst hjk; exact absurd hk hj
      · simp [gvec, hj, hk, hjk]
    simp only [gvec, hj, hk, ↓reduceIte, inner_smul_left, inner_smul_right, hFF j k]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, hj, ne_eq, not_false_eq_true, and_self, map_inv₀, Complex.conj_ofReal]
      rw [← hσ_sq j]
      have hσc : (σ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj
      push_cast
      field_simp [hσc]
    · simp [hjk]
  have hg_norm_le : ∀ j : Fin d, ‖gvec j‖ ≤ 1 := by
    intro j
    by_cases hj : σ j = 0
    · simp [gvec, hj]
    · simp only [gvec, hj, ↓reduceIte, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (hσ_nn j), hF_norm j, inv_mul_cancel₀ hj, le_refl]
  have hφ_svd : ∀ A : H →L[ℂ] H, φ A = ∑ j : Fin d, (σ j : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ := by
    intro A
    have hstep1 : ∑ j : Fin d, (σ j : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ =
        ∑ j : Fin d, ⟪(b j).1, A (F (b j).1)⟫_ℂ := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : σ j = 0
      · have hFj0 : F (b j).1 = 0 := norm_eq_zero.mp (by rw [hF_norm j, hj])
        simp [gvec, hj, hFj0]
      · simp only [gvec, hj, ↓reduceIte, map_smul, inner_smul_right]
        have hσc : (σ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj
        rw [← mul_assoc, mul_inv_cancel₀ hσc, one_mul]
    rw [hstep1]
    simp_rw [hF_apply, map_sum, map_smul, inner_sum, inner_smul_right]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    have hyi_mem : y i ∈ W := Submodule.subset_span ⟨i, rfl⟩
    have hyi_rep : (⟨y i, hyi_mem⟩ : W) = ∑ j : Fin d, ⟪b j, ⟨y i, hyi_mem⟩⟫_ℂ • b j :=
      (b.sum_repr' ⟨y i, hyi_mem⟩).symm
    have hyi_eq : y i = ∑ j : Fin d, ⟪(b j).1, y i⟫_ℂ • (b j).1 := by
      have := congrArg Subtype.val hyi_rep
      simpa using this
    conv_lhs => rw [hyi_eq]
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_smul_left, inner_conj_symm]
  let Z : H →L[ℂ] H := ∑ j : Fin d, (innerSL ℂ (gvec j)).smulRight (b j).1
  have hZ_norm : ‖Z‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    rw [one_mul]
    have hZw : Z w = ∑ j : Fin d, ⟪gvec j, w⟫_ℂ • (b j).1 := by simp [Z]
    have hZw_sq : ‖Z w‖ ^ 2 = ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 := by
      have h1 : ‖(∑ j : Fin d, ⟪gvec j, w⟫_ℂ • b j : W)‖ ^ 2 = ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 := by
        have h2 := b.repr.norm_map (∑ j : Fin d, ⟪gvec j, w⟫_ℂ • b j)
        rw [← h2, PiLp.norm_sq_eq_of_L2]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
        have hsum : ∑ k : Fin d, (b.repr (⟪gvec k, w⟫_ℂ • b k)) j = ⟪gvec j, w⟫_ℂ := by
          rw [Finset.sum_eq_single j]
          · simp [b.repr_self]
          · intro k _ hkj
            simp [map_smul, b.repr_self, EuclideanSpace.single_apply, Ne.symm hkj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        exact congrArg (fun z => ‖z‖ ^ 2) hsum
      simpa [hZw] using h1
    have hbessel : ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      let J : Set (Fin d) := {j | σ j ≠ 0}
      have horth : Orthonormal ℂ (fun j : J => gvec j.1) := by
        rw [orthonormal_iff_ite]
        intro j k
        rw [hg_inner j.1 k.1]
        by_cases hjk : j = k
        · subst hjk
          have hj2 : σ j.1 ≠ 0 := j.2
          simp [hj2]
        · have hne : j.1 ≠ k.1 := fun h => hjk (Subtype.ext h)
          simp [hjk, hne]
      have hsum_eq : ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 =
          ∑ j : J, ‖⟪gvec j.1, w⟫_ℂ‖ ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => σ j ≠ 0)]
        have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin d => ¬ σ j ≠ 0), ‖⟪gvec j, w⟫_ℂ‖ ^ 2 = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hσ0 : σ j = 0 := by simpa using (Finset.mem_filter.mp hj).2
          simp [gvec, hσ0]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun (j : Fin d) (hj : j ∈ Finset.univ.filter (fun j => σ j ≠ 0)) =>
            (⟨j, (Finset.mem_filter.mp hj).2⟩ : J)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro j _; exact ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
        · intro _ _; rfl
      rw [hsum_eq]
      exact horth.sum_inner_products_le w
    have hle_sq : ‖Z w‖ ^ 2 ≤ ‖w‖ ^ 2 := hZw_sq.le.trans hbessel
    nlinarith [norm_nonneg (Z w), norm_nonneg w]
  set C : ℝ := ∑ j : Fin d, σ j
  have hφZ : φ Z = (C : ℂ) := by
    rw [hφ_svd Z]
    simp only [C, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : σ j = 0
    · simp [hj]
    · have hZg : Z (gvec j) = (b j).1 := by
        simp only [Z, ContinuousLinearMap.sum_apply, smulRight_apply, innerSL_apply_apply]
        rw [Finset.sum_eq_single j]
        · rw [hg_inner j j]; simp [hj]
        · intro k _ hkj
          rw [hg_inner k j]; simp [hkj]
        · intro hmj; exact absurd (Finset.mem_univ j) hmj
      rw [hZg]
      have hb1 : ⟪(b j).1, (b j).1⟫_ℂ = 1 := by
        have h1 : ‖(b j).1‖ = 1 := b.orthonormal.1 j
        rw [inner_self_eq_norm_sq_to_K, h1]
        simp
      rw [hb1, mul_one]
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun j _ => hσ_nn j
  have hsepZ := hsep Z hZ_norm
  have hφZ_norm : ‖φ Z‖ = C := by
    rw [hφZ, Complex.norm_real, Real.norm_of_nonneg hC_nn]
  rw [hφZ_norm] at hsepZ
  have hφT_pos : 0 < ‖φ T‖ := by
    have : 0 ≤ r' * C := mul_nonneg hr'0.le hC_nn
    linarith
  have hC_pos : 0 < C := by
    by_contra hC0
    have hCeq0 : C = 0 := le_antisymm (not_lt.mp hC0) hC_nn
    have hσ0 : ∀ j : Fin d, σ j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hσ_nn k)).mp hCeq0 j (Finset.mem_univ j)
    have hφT0 : φ T = 0 := by rw [hφ_svd T]; simp [hσ0]
    rw [hφT0, norm_zero] at hφT_pos
    exact lt_irrefl 0 hφT_pos
  let u : Fin d → H := fun j => ((Real.sqrt (σ j / C) : ℝ) : ℂ) • gvec j
  let v : Fin d → H := fun j => ((Real.sqrt (σ j / C) : ℝ) : ℂ) • (b j).1
  refine ⟨d, u, v, ?_, ?_, ?_, ?_⟩
  · calc ∑ j : Fin d, ‖u j‖ ^ 2
        = ∑ j : Fin d, (Real.sqrt (σ j / C) * ‖gvec j‖) ^ 2 := by
            apply Finset.sum_congr rfl; intro j _
            simp [u, norm_smul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ ∑ j : Fin d, (σ j / C) := by
            apply Finset.sum_le_sum; intro j _
            rw [mul_pow, Real.sq_sqrt (div_nonneg (hσ_nn j) hC_pos.le)]
            have hg2 : ‖gvec j‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (gvec j), hg_norm_le j]
            nlinarith [div_nonneg (hσ_nn j) hC_pos.le]
      _ = 1 := by rw [← Finset.sum_div, div_self hC_pos.ne']
  · apply le_of_eq
    calc ∑ j : Fin d, ‖v j‖ ^ 2
        = ∑ j : Fin d, (σ j / C) := by
            apply Finset.sum_congr rfl; intro j _
            have hb1 : ‖(b j).1‖ = 1 := b.orthonormal.1 j
            have hvj : ‖v j‖ = Real.sqrt (σ j / C) := by
              dsimp only [v]
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hb1, mul_one]
            rw [hvj]
            exact Real.sq_sqrt (div_nonneg (hσ_nn j) hC_pos.le)
      _ = 1 := by rw [← Finset.sum_div, div_self hC_pos.ne']
  · have hsum_uv : ∀ A : H →L[ℂ] H, ∑ j : Fin d, ⟪v j, A (u j)⟫_ℂ = ((C⁻¹ : ℝ) : ℂ) * φ A := by
      intro A
      rw [hφ_svd A, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [u, v, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ) =
          ((σ j / C : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (hσ_nn j) hC_pos.le)]
      calc ((Real.sqrt (σ j / C) : ℝ) : ℂ) * (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ)
          = (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ)) * ⟪(b j).1, A (gvec j)⟫_ℂ := by ring
        _ = ((σ j / C : ℝ) : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ := by rw [hsq]
        _ = ((C⁻¹ : ℝ) : ℂ) * ((σ j : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ) := by push_cast; ring
    intro X hX
    have h1 : ∑ j : Fin d, ⟪v j, X (u j)⟫_ℂ = 0 := by
      rw [hsum_uv X]
      have hφX : φ X = 0 := hann X hX
      rw [hφX, mul_zero]
    have h2 : ∑ j : Fin d, ⟪X (u j), v j⟫_ℂ = star (∑ j : Fin d, ⟪v j, X (u j)⟫_ℂ) := by
      rw [star_sum]; apply Finset.sum_congr rfl; intro j _; exact (inner_conj_symm _ _).symm
    rw [h2, h1, star_zero]
  · have hsum_uv : ∑ j : Fin d, ⟪v j, T (u j)⟫_ℂ = ((C⁻¹ : ℝ) : ℂ) * φ T := by
      rw [hφ_svd T, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [u, v, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ) =
          ((σ j / C : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (hσ_nn j) hC_pos.le)]
      calc ((Real.sqrt (σ j / C) : ℝ) : ℂ) * (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ⟪(b j).1, T (gvec j)⟫_ℂ)
          = (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ)) * ⟪(b j).1, T (gvec j)⟫_ℂ := by ring
        _ = ((σ j / C : ℝ) : ℂ) * ⟪(b j).1, T (gvec j)⟫_ℂ := by rw [hsq]
        _ = ((C⁻¹ : ℝ) : ℂ) * ((σ j : ℂ) * ⟪(b j).1, T (gvec j)⟫_ℂ) := by push_cast; ring
    have h2 : ∑ j : Fin d, ⟪T (u j), v j⟫_ℂ = star (∑ j : Fin d, ⟪v j, T (u j)⟫_ℂ) := by
      rw [star_sum]; apply Finset.sum_congr rfl; intro j _; exact (inner_conj_symm _ _).symm
    rw [h2, norm_star, hsum_uv, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hC_pos.le)]
    rw [lt_inv_mul_iff₀' hC_pos]
    linarith

private def centralizerStarSubalgebra (M : StarSubalgebra ℂ (H →L[ℂ] H)) :
    StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := Set.centralizer (M : Set (H →L[ℂ] H))
  mul_mem' := fun {a b} ha hb X hX => by
    rw [← mul_assoc, ha X hX, mul_assoc, hb X hX, ← mul_assoc]
  one_mem' := fun X _ => by simp
  add_mem' := fun {a b} ha hb X hX => by rw [mul_add, add_mul, ha X hX, hb X hX]
  zero_mem' := fun X _ => by simp
  algebraMap_mem' := fun c X _ => by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  star_mem' := fun {a} ha X hX => by
    have h := congrArg star (ha (star X) (star_mem hX))
    simpa [star_mul] using h.symm

private lemma exists_finite_rank_annihilator
    (M : StarSubalgebra ℂ (H →L[ℂ] H))
    (T : H →L[ℂ] H) {r' : ℝ} (hr'0 : 0 < r')
    (hr' : r' < sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (H →L[ℂ] H)))) :
    ∃ (n : ℕ) (u v : Fin n → H),
      (∑ i, ‖u i‖ ^ 2 ≤ 1) ∧ (∑ i, ‖v i‖ ^ 2 ≤ 1) ∧
      (∀ Z ∈ Set.centralizer (M : Set (H →L[ℂ] H)), ∑ i, ⟪Z (u i), v i⟫_ℂ = 0) ∧
      r' < ‖∑ i, ⟪T (u i), v i⟫_ℂ‖ := by
  let S : StarSubalgebra ℂ (H →L[ℂ] H) := centralizerStarSubalgebra M
  set sW : Set (H →WOT[ℂ] H) := ContinuousLinearMapWOT.ofCLM '' (S : Set (H →L[ℂ] H))
  set tW : Set (H →WOT[ℂ] H) := ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r'
  have hs_conv : Convex ℝ sW := by
    intro a ha b hb u v hu hv huv
    rcases ha with ⟨X, hX, rfl⟩
    rcases hb with ⟨Y, hY, rfl⟩
    refine ⟨(u : ℂ) • X + (v : ℂ) • Y, S.add_mem (S.smul_mem hX _) (S.smul_mem hY _), ?_⟩
    apply ContinuousLinearMapWOT.toCLM_injective
    ext z; simp [Complex.real_smul]
  have hs_closed : IsClosed sW := isClosed_centralizer_wot (M : Set (H →L[ℂ] H))
  have ht_conv : Convex ℝ tW := by
    intro a ha b hb u v hu hv huv
    rcases ha with ⟨X, hX, rfl⟩
    rcases hb with ⟨Y, hY, rfl⟩
    refine ⟨u • X + v • Y, (convex_closedBall T r') hX hY hu hv huv, ?_⟩
    rfl
  have ht_cpct : IsCompact tW := isCompact_closedBall_wot T hr'0.le
  have hdisj : Disjoint sW tW := by
    rw [Set.disjoint_left]
    rintro _ ⟨X, hX, rfl⟩ ⟨Y, hY, hXY⟩
    have heq : X = Y := ContinuousLinearMapWOT.ofCLM_injective hXY.symm
    subst heq
    have hdist : ‖T - X‖ ≤ r' := by
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hY
      exact hY
    have hinf_le : sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (H →L[ℂ] H))) ≤ ‖T - X‖ :=
      csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨X, hX, rfl⟩
    linarith
  obtain ⟨f, a, b, hfa, hab, hfb⟩ :=
    RCLike.geometric_hahn_banach_closed_compact (𝕜 := ℂ) hs_conv hs_closed ht_conv ht_cpct hdisj
  have hfS : ∀ X ∈ S, f (ContinuousLinearMapWOT.ofCLM X) = 0 := by
    intro X hX
    by_contra hne
    set c : ℂ := ((a + 1 : ℝ) : ℂ) * (f (ContinuousLinearMapWOT.ofCLM X))⁻¹
    have hcX : c • X ∈ S := S.smul_mem hX c
    have h1 := hfa (ContinuousLinearMapWOT.ofCLM (c • X)) ⟨c • X, hcX, rfl⟩
    have h2 : f (ContinuousLinearMapWOT.ofCLM (c • X)) = ((a + 1 : ℝ) : ℂ) := by
      change f (c • ContinuousLinearMapWOT.ofCLM X) = _
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one]
    rw [h2, RCLike.re_to_complex, Complex.ofReal_re] at h1
    linarith
  have ha_pos : 0 < a := by
    have h0 := hfa (ContinuousLinearMapWOT.ofCLM 0) ⟨0, S.zero_mem, rfl⟩
    rw [hfS 0 S.zero_mem, map_zero] at h0
    exact h0
  have hb_pos : 0 < b := lt_trans ha_pos hab
  obtain ⟨m, x, y, hf_rep⟩ := wot_functional_eq_fin_sum f
  apply finite_rank_svd_normalize x y T hr'0 hb_pos
  · intro X hX
    rw [← hf_rep X, hfS X hX]
  · intro Z hZ
    rw [← hf_rep Z, ← hf_rep T]
    by_cases hfZ : f (ContinuousLinearMapWOT.ofCLM Z) = 0
    · rw [hfZ, norm_zero, mul_zero]
      have hT := hfb (ContinuousLinearMapWOT.ofCLM T) ⟨T, Metric.mem_closedBall_self hr'0.le, rfl⟩
      have hle : RCLike.re (f (ContinuousLinearMapWOT.ofCLM T)) ≤ ‖f (ContinuousLinearMapWOT.ofCLM T)‖ :=
        Complex.re_le_norm (f (ContinuousLinearMapWOT.ofCLM T))
      linarith
    have hfZ_pos : 0 < ‖f (ContinuousLinearMapWOT.ofCLM Z)‖ := norm_pos_iff.mpr hfZ
    set phase : ℂ := star (f (ContinuousLinearMapWOT.ofCLM Z)) / (‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℂ)
    have hphase_norm : ‖phase‖ = 1 := by
      simp [phase, norm_div, norm_star, Real.norm_of_nonneg hfZ_pos.le, div_self hfZ_pos.ne']
    set W_op : H →L[ℂ] H := T - ((r' : ℂ) * phase) • Z
    have hW_ball : W_op ∈ Metric.closedBall T r' := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have : W_op - T = -(((r' : ℂ) * phase) • Z) := by simp [W_op]
      rw [this, norm_neg, norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr'0.le,
        hphase_norm, mul_one]
      calc r' * ‖Z‖ ≤ r' * 1 := mul_le_mul_of_nonneg_left hZ hr'0.le
        _ = r' := mul_one r'
    have hW_gt := hfb (ContinuousLinearMapWOT.ofCLM W_op) ⟨W_op, hW_ball, rfl⟩
    have hfW : f (ContinuousLinearMapWOT.ofCLM W_op) =
        f (ContinuousLinearMapWOT.ofCLM T) - ((r' * ‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℝ) : ℂ) := by
      have hW_eq : ContinuousLinearMapWOT.ofCLM W_op =
          ContinuousLinearMapWOT.ofCLM T - ((r' : ℂ) * phase) • ContinuousLinearMapWOT.ofCLM Z := rfl
      rw [hW_eq, map_sub, map_smul, smul_eq_mul]
      congr 1
      have hmul : phase * f (ContinuousLinearMapWOT.ofCLM Z) = (‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℂ) := by
        simp only [phase]
        have h1 : star (f (ContinuousLinearMapWOT.ofCLM Z)) * f (ContinuousLinearMapWOT.ofCLM Z) =
            ((‖f (ContinuousLinearMapWOT.ofCLM Z)‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [div_mul_eq_mul_div, h1]
        have hne : (‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfZ_pos.ne'
        push_cast
        field_simp [hne]
      rw [mul_assoc, hmul, Complex.ofReal_mul]
    rw [hfW, map_sub] at hW_gt
    simp only [RCLike.re_to_complex, Complex.ofReal_re] at hW_gt
    have hle : (f (ContinuousLinearMapWOT.ofCLM T)).re ≤ ‖f (ContinuousLinearMapWOT.ofCLM T)‖ :=
      Complex.re_le_norm (f (ContinuousLinearMapWOT.ofCLM T))
    linarith

private lemma exists_block_commutant_proj
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (n : ℕ) (u v : Fin n → H)
    (hann : ∀ X ∈ S, ∑ i, ⟪X (u i), v i⟫_ℂ = 0) :
    ∃ (Q_big : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H))
      (Q : Matrix (Fin n) (Fin n) (H →L[ℂ] H)),
      ‖Q_big‖ ≤ 1 ∧
      (∀ i j, Q i j ∈ Set.centralizer (S : Set (H →L[ℂ] H))) ∧
      (∀ w i, Q_big w i = ∑ j : Fin n, Q i j (w j)) ∧
      (∀ T : H →L[ℂ] H, ∑ i, ⟪T (u i), v i⟫_ℂ =
        ⟪(diagOp n T * Q_big - Q_big * diagOp n T) (WithLp.toLp 2 u), WithLp.toLp 2 v⟫_ℂ) := by
  set u_vec : PiLp 2 (fun _ : Fin n => H) := WithLp.toLp 2 u
  set v_vec : PiLp 2 (fun _ : Fin n => H) := WithLp.toLp 2 v
  let L_gen : Set (PiLp 2 (fun _ : Fin n => H)) := {w | ∃ X ∈ S, w = diagOp n X u_vec}
  let L_sub : Submodule ℂ (PiLp 2 (fun _ : Fin n => H)) := (Submodule.span ℂ L_gen).topologicalClosure
  haveI : CompleteSpace L_sub := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  haveI : L_sub.HasOrthogonalProjection := inferInstance
  let Q_big : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) := L_sub.starProjection
  have hQ_proj : IsStarProjection Q_big := isStarProjection_sub L_sub
  have hQ_norm : ‖Q_big‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w; rw [one_mul]; exact starProjection_norm_apply_le hQ_proj w
  have hu_mem : u_vec ∈ L_sub :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, S.one_mem, by simp [diagOp_one]⟩)
  have hQu : Q_big u_vec = u_vec := Submodule.starProjection_eq_self_iff.mpr hu_mem
  have hv_orth : v_vec ∈ L_subᗮ := by
    intro w hw
    have hcl : IsClosed {z : PiLp 2 (fun _ : Fin n => H) | ⟪z, v_vec⟫_ℂ = 0} :=
      isClosed_singleton.preimage (continuous_id.inner continuous_const)
    have hspan : (Submodule.span ℂ L_gen : Set (PiLp 2 (fun _ : Fin n => H))) ⊆
        {z | ⟪z, v_vec⟫_ℂ = 0} := by
      intro z hz
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by
          change ⟪a, v_vec⟫_ℂ = 0 at ha; change ⟪b, v_vec⟫_ℂ = 0 at hb
          change ⟪a + b, v_vec⟫_ℂ = 0; rw [inner_add_left, ha, hb, add_zero])
        (fun c a _ ha => by
          change ⟪a, v_vec⟫_ℂ = 0 at ha
          change ⟪c • a, v_vec⟫_ℂ = 0; rw [inner_smul_left, ha, mul_zero]) hz
      rintro _ ⟨X, hX, rfl⟩
      show ⟪diagOp n X u_vec, v_vec⟫_ℂ = 0
      rw [PiLp.inner_apply]
      exact hann X hX
    have := closure_mono hspan hw
    rwa [hcl.closure_eq] at this
  have hQv : Q_big v_vec = 0 := L_sub.starProjection_apply_eq_zero_iff.mpr hv_orth
  have hL_inv : ∀ X ∈ S, ∀ z ∈ L_sub, diagOp n X z ∈ L_sub := by
    intro X hX z hz
    have hpre : (Submodule.span ℂ L_gen : Set _) ⊆ (diagOp n X) ⁻¹' (L_sub : Set _) := by
      intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by simp only [Set.mem_preimage, map_add]; exact L_sub.add_mem ha hb)
        (fun c a _ ha => by simp only [Set.mem_preimage, map_smul]; exact L_sub.smul_mem c ha) hw
      rintro _ ⟨Y, hY, rfl⟩
      show diagOp n X (diagOp n Y u_vec) ∈ L_sub
      have hmul : diagOp n X (diagOp n Y u_vec) = diagOp n (X * Y) u_vec := by
        rw [diagOp_mul]; rfl
      rw [hmul]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨X * Y, S.mul_mem hX hY, rfl⟩)
    have hcl : IsClosed ((diagOp n X) ⁻¹' (L_sub : Set _)) :=
      (Submodule.isClosed_topologicalClosure _).preimage (diagOp n X).continuous
    have := closure_mono hpre hz
    rwa [hcl.closure_eq] at this
  have hQ_comm : ∀ X ∈ S, Commute Q_big (diagOp n X) := by
    intro X hX
    have hL_orth_inv : ∀ z ∈ L_subᗮ, diagOp n X z ∈ L_subᗮ := by
      intro z hz w hw
      have hXw : diagOp n (star X) w ∈ L_sub := hL_inv (star X) (star_mem hX) w hw
      have hadj : ContinuousLinearMap.adjoint (diagOp n X) w = diagOp n (star X) w := by
        rw [diagOp_adjoint]; rfl
      calc ⟪w, diagOp n X z⟫_ℂ = ⟪ContinuousLinearMap.adjoint (diagOp n X) w, z⟫_ℂ :=
            (adjoint_inner_left _ _ _).symm
        _ = ⟪diagOp n (star X) w, z⟫_ℂ := by rw [hadj]
        _ = 0 := hz _ hXw
    apply ContinuousLinearMap.ext
    intro w
    set p := Q_big w
    set q := w - p
    have hp : p ∈ L_sub := Submodule.starProjection_apply_mem L_sub w
    have hq : q ∈ L_subᗮ := Submodule.sub_starProjection_mem_orthogonal w
    have hw : w = p + q := (add_sub_cancel p w).symm
    have hXq0 : Q_big (diagOp n X q) = 0 :=
      L_sub.starProjection_apply_eq_zero_iff.mpr (hL_orth_inv q hq)
    have hQq0 : Q_big q = 0 := L_sub.starProjection_apply_eq_zero_iff.mpr hq
    have hQp : Q_big p = p := Submodule.starProjection_eq_self_iff.mpr hp
    have hQXp : Q_big (diagOp n X p) = diagOp n X p :=
      Submodule.starProjection_eq_self_iff.mpr (hL_inv X hX p hp)
    change Q_big (diagOp n X w) = diagOp n X (Q_big w)
    rw [hw, map_add, map_add, map_add, hQXp, hXq0, add_zero, hQp, hQq0, add_zero]
  let incl : Fin n → (H →L[ℂ] PiLp 2 (fun _ : Fin n => H)) := fun j =>
    LinearMap.mkContinuous
      { toFun := fun x => WithLp.toLp 2 (Pi.single (M := fun _ => H) j x)
        map_add' := fun x y => by
          ext i; simp only [PiLp.add_apply, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp
        map_smul' := fun c x => by
          ext i; simp only [PiLp.smul_apply, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp }
      1
      (fun x => by
        rw [one_mul]
        have hsq : ‖WithLp.toLp 2 (Pi.single (M := fun _ => H) j x)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne hij]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        have hnn1 : 0 ≤ ‖WithLp.toLp 2 (Pi.single (M := fun _ => H) j x)‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖x‖ := norm_nonneg x
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        nlinarith)
  let proj : Fin n → (PiLp 2 (fun _ : Fin n => H) →L[ℂ] H) := fun i =>
    LinearMap.mkContinuous
      { toFun := fun w => w i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1
      (fun w => by
        rw [one_mul]
        have hsq : ‖w i‖ ^ 2 ≤ ‖w‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          exact Finset.single_le_sum (f := fun k => ‖w k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
        have hnn1 : 0 ≤ ‖w i‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖w‖ := norm_nonneg w
        change ‖w i‖ ≤ ‖w‖
        nlinarith)
  let Q : Matrix (Fin n) (Fin n) (H →L[ℂ] H) := fun i j => (proj i).comp (Q_big.comp (incl j))
  refine ⟨Q_big, Q, hQ_norm, ?_, ?_, ?_⟩
  · intro i j X hX
    ext x
    have h1 : diagOp n X (incl j x) = incl j (X x) := by
      ext k; simp only [diagOp_apply, incl, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
        AddHom.coe_mk, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp
    have h2 : proj i (diagOp n X (Q_big (incl j x))) = X (proj i (Q_big (incl j x))) := rfl
    have hcomm := congrArg (fun f : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) =>
      f (incl j x)) (hQ_comm X hX).eq
    change X (proj i (Q_big (incl j x))) = proj i (Q_big (incl j (X x)))
    rw [← h2, ← h1]
    exact congrArg (proj i) hcomm.symm
  · intro w i
    have hw_sum : w = ∑ j : Fin n, incl j (w j) := by
      ext k
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
      · simp [incl]
      · intro j _ hjk
        change (WithLp.toLp 2 (Pi.single (M := fun _ => H) j (w j))).ofLp k = 0
        simp [Pi.single_eq_of_ne (Ne.symm hjk)]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    conv_lhs => rw [hw_sum, map_sum]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  · intro T
    have h1 : ⟪(diagOp n T * Q_big - Q_big * diagOp n T) u_vec, v_vec⟫_ℂ =
        ⟪diagOp n T u_vec, v_vec⟫_ℂ := by
      change ⟪diagOp n T (Q_big u_vec) - Q_big (diagOp n T u_vec), v_vec⟫_ℂ =
        ⟪diagOp n T u_vec, v_vec⟫_ℂ
      rw [hQu, inner_sub_left]
      have h2 : ⟪Q_big (diagOp n T u_vec), v_vec⟫_ℂ = 0 := by
        have hsa : ContinuousLinearMap.adjoint Q_big = Q_big := hQ_proj.isSelfAdjoint
        rw [← adjoint_inner_right, hsa, hQv, inner_zero_right]
      rw [h2, sub_zero]
    rw [h1, PiLp.inner_apply]
    rfl


end SecB

section SecC

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private def commSeminorm (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) : ℝ :=
  sSup {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖}

omit [CompleteSpace K] in
private lemma commSeminorm_nonneg (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    0 ≤ commSeminorm M T := by
  apply Real.sSup_nonneg
  rintro r ⟨_, _, _, rfl⟩
  exact norm_nonneg _

omit [CompleteSpace K] in
private lemma commSeminorm_bddAbove (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    BddAbove {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖} := by
  refine ⟨2 * ‖T‖, ?_⟩
  rintro r ⟨Y, -, hY, rfl⟩
  calc ‖T * Y - Y * T‖ ≤ ‖T * Y‖ + ‖Y * T‖ := norm_sub_le _ _
    _ ≤ ‖T‖ * ‖Y‖ + ‖Y‖ * ‖T‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖T‖ * ‖Y‖ := by ring
    _ ≤ 2 * ‖T‖ * 1 := mul_le_mul_of_nonneg_left hY (mul_nonneg (by norm_num) (norm_nonneg T))
    _ = 2 * ‖T‖ := mul_one _

private lemma norm_comm_le_commSeminorm {M : StarSubalgebra ℂ (K →L[ℂ] K)} {T Y : K →L[ℂ] K}
    (hY : Y ∈ M) (hYn : ‖Y‖ ≤ 1) :
    ‖T * Y - Y * T‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T :=
  le_csSup (commSeminorm_bddAbove _ _) ⟨Y, hY, hYn, rfl⟩

private lemma norm_comm_le_commSeminorm_mul {M : StarSubalgebra ℂ (K →L[ℂ] K)} {T Y : K →L[ℂ] K}
    (hY : Y ∈ M) :
    ‖T * Y - Y * T‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T * ‖Y‖ := by
  by_cases h0 : Y = 0
  · simp [h0]
  have hpos : 0 < ‖Y‖ := norm_pos_iff.mpr h0
  set Y1 : K →L[ℂ] K := ((‖Y‖⁻¹ : ℝ) : ℂ) • Y
  have hY1M : Y1 ∈ M := M.smul_mem hY _
  have hY1n : ‖Y1‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  have hb := norm_comm_le_commSeminorm (T := T) hY1M hY1n
  have hrew : T * Y1 - Y1 * T = ((‖Y‖⁻¹ : ℝ) : ℂ) • (T * Y - Y * T) := by
    simp only [Y1, mul_smul_comm, smul_mul_assoc, smul_sub]
  rw [hrew, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at hb
  rwa [inv_mul_le_iff₀ hpos, mul_comm] at hb

private lemma norm_le_of_selfAdjoint_abs_re_inner_le {D : K →L[ℂ] K} (hD : IsSelfAdjoint D)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ x : K, |RCLike.re ⟪D x, x⟫_ℂ| ≤ c * ‖x‖ ^ 2) :
    ‖D‖ ≤ c := by
  have hsym : ∀ x y : K, ⟪D x, y⟫_ℂ = ⟪x, D y⟫_ℂ := fun x y => by
    have hsa : ContinuousLinearMap.adjoint D = D := hD
    rw [← adjoint_inner_right, hsa]
  have hre : ∀ x y : K, RCLike.re ⟪D x, y⟫_ℂ ≤ c / 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    intro x y
    have hpol : 4 * RCLike.re ⟪D x, y⟫_ℂ =
        RCLike.re ⟪D (x + y), x + y⟫_ℂ - RCLike.re ⟪D (x - y), x - y⟫_ℂ := by
      have h1 : ⟪D (x + y), x + y⟫_ℂ = ⟪D x, x⟫_ℂ + ⟪D x, y⟫_ℂ + ⟪D y, x⟫_ℂ + ⟪D y, y⟫_ℂ := by
        simp [map_add, inner_add_left, inner_add_right]; ring
      have h2 : ⟪D (x - y), x - y⟫_ℂ = ⟪D x, x⟫_ℂ - ⟪D x, y⟫_ℂ - ⟪D y, x⟫_ℂ + ⟪D y, y⟫_ℂ := by
        simp [map_sub, inner_sub_left, inner_sub_right]; ring
      have h3 : RCLike.re ⟪D y, x⟫_ℂ = RCLike.re ⟪D x, y⟫_ℂ := by
        rw [hsym y x, ← inner_conj_symm]
        exact Complex.conj_re _
      rw [h1, h2]
      simp only [map_add, map_sub, h3]
      ring
    have hb1 := (le_abs_self _).trans (h (x + y))
    have hb2 := (neg_le_abs _).trans (h (x - y))
    have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      have := parallelogram_law_with_norm ℂ x y
      nlinarith
    nlinarith
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  by_cases hDx : D x = 0
  · simp [hDx, mul_nonneg hc (norm_nonneg x)]
  by_cases hx : x = 0
  · simp [hx]
  have hDx_pos : 0 < ‖D x‖ := norm_pos_iff.mpr hDx
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set y : K := ((‖x‖ / ‖D x‖ : ℝ) : ℂ) • D x
  have hy_norm : ‖y‖ = ‖x‖ := by
    simp [y, norm_smul, abs_of_nonneg (div_nonneg hx_pos.le hDx_pos.le)]
    field_simp
  have hinner : RCLike.re ⟪D x, y⟫_ℂ = ‖x‖ * ‖D x‖ := by
    simp only [y, inner_smul_right, inner_self_eq_norm_sq_to_K]
    change ((((‖x‖ / ‖D x‖ : ℝ) : ℂ) * ((‖D x‖ : ℂ) ^ 2)).re) = ‖x‖ * ‖D x‖
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp
  have hbound := hre x y
  rw [hinner, hy_norm] at hbound
  nlinarith

private lemma re_inner_self_eq_norm_sq (x : K) :
    (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  change (((‖x‖ : ℝ) : ℂ) ^ 2).re = ‖x‖ ^ 2
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- Regularized square root and inverse square root of a positive operator `A ∈ M` via `cfc`. -/
private lemma exists_reg_sqrt {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hVNA : Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M)
    {A : K →L[ℂ] K} (hAM : A ∈ M) (hA_nonneg : 0 ≤ A) (hA_sa : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h hinv : K →L[ℂ] K,
      h ∈ M ∧ hinv ∈ M ∧ IsSelfAdjoint h ∧ IsSelfAdjoint hinv ∧
      h * h = A + ((ε ^ 2 : ℝ) : ℂ) • (1 : K →L[ℂ] K) ∧
      hinv * h = 1 ∧ h * hinv = 1 := by
  let f : ℝ → ℝ := fun s => Real.sqrt (max 0 s + ε ^ 2)
  let g : ℝ → ℝ := fun s => (Real.sqrt (max 0 s + ε ^ 2))⁻¹
  have hpos : ∀ s : ℝ, 0 < max 0 s + ε ^ 2 := fun s =>
    add_pos_of_nonneg_of_pos (le_max_left 0 s) (sq_pos_of_pos hε)
  have hf_cont : Continuous f :=
    Real.continuous_sqrt.comp ((continuous_const.max continuous_id).add continuous_const)
  have hg_cont : Continuous g :=
    hf_cont.inv₀ (fun s => (Real.sqrt_pos.mpr (hpos s)).ne')
  let h : K →L[ℂ] K := cfc f A
  let hinv : K →L[ℂ] K := cfc g A
  have hhM : h ∈ M := by
    change h ∈ (M : Set (K →L[ℂ] K))
    rw [← hVNA]
    intro Z hZ
    exact (Commute.cfc_real (a := A) (b := Z) (hZ A hAM) f).eq.symm
  have hhinvM : hinv ∈ M := by
    change hinv ∈ (M : Set (K →L[ℂ] K))
    rw [← hVNA]
    intro Z hZ
    exact (Commute.cfc_real (a := A) (b := Z) (hZ A hAM) g).eq.symm
  have hh_sa : IsSelfAdjoint h := IsSelfAdjoint.cfc (a := A) (f := f)
  have hhinv_sa : IsSelfAdjoint hinv := IsSelfAdjoint.cfc (a := A) (f := g)
  have hhh : h * h = A + ((ε ^ 2 : ℝ) : ℂ) • (1 : K →L[ℂ] K) := by
    have hmul : h * h = cfc (fun s => f s * f s) A :=
      (cfc_mul (R := ℝ) (a := A) (f := f) (g := f)
        (hf := hf_cont.continuousOn) (hg := hf_cont.continuousOn)).symm
    have hcongr : cfc (fun s => f s * f s) A = cfc (fun s : ℝ => s + ε ^ 2) A := by
      apply cfc_congr
      intro s hs
      have hs0 : 0 ≤ s := spectrum_nonneg_of_nonneg hA_nonneg hs
      simp only [f, max_eq_right hs0]
      exact Real.mul_self_sqrt (add_nonneg hs0 (sq_nonneg ε))
    have hadd : cfc (fun s : ℝ => s + ε ^ 2) A = A + algebraMap ℝ (K →L[ℂ] K) (ε ^ 2) := by
      have h0 := cfc_add_const (R := ℝ) (ε ^ 2) (fun s : ℝ => s) A
      rw [h0, cfc_id' ℝ A]
    have halg : algebraMap ℝ (K →L[ℂ] K) (ε ^ 2) = ((ε ^ 2 : ℝ) : ℂ) • (1 : K →L[ℂ] K) := by
      rw [Algebra.algebraMap_eq_smul_one]
      ext x
      change (ε ^ 2 : ℝ) • x = ((ε ^ 2 : ℝ) : ℂ) • x
      exact (Complex.coe_smul _ _).symm
    rw [hmul, hcongr, hadd, halg]
  have hhinv_h : hinv * h = 1 := by
    have hmul : hinv * h = cfc (fun s => g s * f s) A :=
      (cfc_mul (R := ℝ) (a := A) (f := g) (g := f)
        (hf := hg_cont.continuousOn) (hg := hf_cont.continuousOn)).symm
    have hcongr : cfc (fun s => g s * f s) A = cfc (fun _ : ℝ => (1 : ℝ)) A := by
      apply cfc_congr
      intro s _
      exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hpos s)).ne'
    rw [hmul, hcongr, cfc_const_one ℝ A]
  have hh_hinv : h * hinv = 1 := by
    have hmul : h * hinv = cfc (fun s => f s * g s) A :=
      (cfc_mul (R := ℝ) (a := A) (f := f) (g := g)
        (hf := hf_cont.continuousOn) (hg := hg_cont.continuousOn)).symm
    have hcongr : cfc (fun s => f s * g s) A = cfc (fun _ : ℝ => (1 : ℝ)) A := by
      apply cfc_congr
      intro s _
      exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hpos s)).ne'
    rw [hmul, hcongr, cfc_const_one ℝ A]
  exact ⟨h, hinv, hhM, hhinvM, hh_sa, hhinv_sa, hhh, hhinv_h, hh_hinv⟩

private lemma inner_star_mul_self (a : K →L[ℂ] K) (z : K) :
    ⟪(star a * a) z, z⟫_ℂ = ⟪a z, a z⟫_ℂ := by
  change ⟪ContinuousLinearMap.adjoint a (a z), z⟫_ℂ = ⟪a z, a z⟫_ℂ
  rw [adjoint_inner_left]

private lemma column_derivation_bound
    [TopologicalSpace.SeparableSpace K]
    {C : ℝ} (hC : 0 < C)
    (h1 : ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      [TopologicalSpace.SeparableSpace K] (M : StarSubalgebra ℂ (K →L[ℂ] K)),
      Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M →
      ∀ (u : (K →L[ℂ] K) →L[ℂ] K) (B : ℝ), 0 ≤ B →
        (∀ x ∈ M, ‖u x‖ ≤ B * ‖x‖) →
        ∀ (n : ℕ) (h : Fin n → K →L[ℂ] K),
          (∀ j, h j ∈ M) → (∀ j, IsSelfAdjoint (h j)) →
          ∑ j : Fin n, ‖u (h j)‖ ^ 2 ≤ C * B ^ 2 * ‖∑ j : Fin n, h j * h j‖)
    {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hVNA : Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M)
    (T : K →L[ℂ] K) (η : K) (n : ℕ) (c : Fin n → K →L[ℂ] K)
    (hcM : ∀ j, c j ∈ M) (hcol : ∀ z : K, ∑ j : Fin n, ‖c j z‖ ^ 2 ≤ ‖z‖ ^ 2) :
    ∑ j : Fin n, ‖(T * c j - c j * T) η‖ ^ 2 ≤
      2 * (1 + C) * (commSeminorm (M : Set (K →L[ℂ] K)) T * ‖η‖) ^ 2 := by
  set δ := commSeminorm (M : Set (K →L[ℂ] K)) T
  have hδ_nn : 0 ≤ δ := commSeminorm_nonneg _ _
  have hB_nn : 0 ≤ δ * ‖η‖ := mul_nonneg hδ_nn (norm_nonneg η)
  let u_map : (K →L[ℂ] K) →L[ℂ] K :=
    LinearMap.mkContinuous
      { toFun := fun Y => (T * Y - Y * T) η
        map_add' := fun X Y => by
          simp [mul_add, add_mul, sub_add_sub_comm]
        map_smul' := fun r X => by
          have : T * (r • X) - (r • X) * T = r • (T * X - X * T) := by
            rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
          change (T * (r • X) - (r • X) * T) η = r • ((T * X - X * T) η)
          rw [this]; rfl }
      (2 * ‖T‖ * ‖η‖)
      (fun Y => by
        change ‖(T * Y - Y * T) η‖ ≤ 2 * ‖T‖ * ‖η‖ * ‖Y‖
        calc ‖(T * Y - Y * T) η‖ ≤ ‖T * Y - Y * T‖ * ‖η‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖T * Y‖ + ‖Y * T‖) * ‖η‖ :=
              mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg η)
          _ ≤ (‖T‖ * ‖Y‖ + ‖Y‖ * ‖T‖) * ‖η‖ :=
              mul_le_mul_of_nonneg_right (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
                (norm_nonneg η)
          _ = 2 * ‖T‖ * ‖η‖ * ‖Y‖ := by ring)
  have hu_bound : ∀ x ∈ M, ‖u_map x‖ ≤ (δ * ‖η‖) * ‖x‖ := by
    intro x hx
    change ‖(T * x - x * T) η‖ ≤ (δ * ‖η‖) * ‖x‖
    calc ‖(T * x - x * T) η‖ ≤ ‖T * x - x * T‖ * ‖η‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (δ * ‖x‖) * ‖η‖ :=
          mul_le_mul_of_nonneg_right (norm_comm_le_commSeminorm_mul hx) (norm_nonneg η)
      _ = (δ * ‖η‖) * ‖x‖ := by ring
  have heps : ∀ ε : ℝ, 0 < ε →
      ∑ j : Fin n, ‖(T * c j - c j * T) η‖ ^ 2 ≤
        2 * (1 + C) * (δ * ‖η‖) ^ 2 * (1 + (n : ℝ) * ε ^ 2) := by
    intro ε hε
    have hex : ∀ j : Fin n, ∃ h hinv : K →L[ℂ] K,
        h ∈ M ∧ hinv ∈ M ∧ IsSelfAdjoint h ∧ IsSelfAdjoint hinv ∧
        h * h = star (c j) * c j + ((ε ^ 2 : ℝ) : ℂ) • (1 : K →L[ℂ] K) ∧
        hinv * h = 1 ∧ h * hinv = 1 := fun j =>
      exists_reg_sqrt hVNA (mul_mem (star_mem (hcM j)) (hcM j))
        (star_mul_self_nonneg (c j)) (IsSelfAdjoint.star_mul_self (c j)) hε
    choose h hinv hhM hhinvM hh_sa hhinv_sa hhh hhinv_h hh_hinv using hex
    let v : Fin n → K →L[ℂ] K := fun j => c j * hinv j
    have hvM : ∀ j, v j ∈ M := fun j => M.mul_mem (hcM j) (hhinvM j)
    have hh_norm_sq : ∀ (j : Fin n) (z : K), ‖h j z‖ ^ 2 = ‖c j z‖ ^ 2 + ε ^ 2 * ‖z‖ ^ 2 := by
      intro j z
      have h1_eq : ⟪h j z, h j z⟫_ℂ = ⟪(h j * h j) z, z⟫_ℂ := by
        have hsa : ContinuousLinearMap.adjoint (h j) = h j := hh_sa j
        calc ⟪h j z, h j z⟫_ℂ = ⟪ContinuousLinearMap.adjoint (h j) (h j z), z⟫_ℂ := by
              rw [← adjoint_inner_left]
          _ = ⟪(h j * h j) z, z⟫_ℂ := by rw [hsa]; rfl
      have hre := congrArg Complex.re h1_eq
      rw [re_inner_self_eq_norm_sq, hhh j] at hre
      simp only [_root_.add_apply, _root_.smul_apply,
        one_apply_eq_self, inner_add_left, inner_smul_left,
        inner_star_mul_self, Complex.add_re, Complex.conj_ofReal,
        Complex.re_ofReal_mul, re_inner_self_eq_norm_sq] at hre
      exact hre
    have hv_norm : ∀ j, ‖v j‖ ≤ 1 := by
      intro j
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro z; rw [one_mul]
      have hsq : ‖v j z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        have h1_le : ‖c j (hinv j z)‖ ^ 2 ≤ ‖h j (hinv j z)‖ ^ 2 := by
          rw [hh_norm_sq j (hinv j z)]
          linarith [mul_nonneg (sq_nonneg ε) (sq_nonneg ‖hinv j z‖)]
        have h2_eq : h j (hinv j z) = z := by
          change (h j * hinv j) z = z
          rw [hh_hinv j]; rfl
        rw [h2_eq] at h1_le
        exact h1_le
      nlinarith [norm_nonneg (v j z), norm_nonneg z]
    have hvc : ∀ j, c j = v j * h j := fun j => by
      dsimp only [v]
      rw [mul_assoc, hhinv_h j, mul_one]
    have hterm_le : ∀ j, ‖(T * c j - c j * T) η‖ ^ 2 ≤
        2 * δ ^ 2 * ‖h j η‖ ^ 2 + 2 * ‖u_map (h j)‖ ^ 2 := by
      intro j
      have hderiv : T * c j - c j * T =
          (T * v j - v j * T) * h j + v j * (T * h j - h j * T) := by
        rw [hvc j]; noncomm_ring
      have htri : ‖(T * c j - c j * T) η‖ ≤
          ‖(T * v j - v j * T) (h j η)‖ + ‖v j ((T * h j - h j * T) η)‖ := by
        rw [hderiv]; exact norm_add_le _ _
      have hb1 : ‖(T * v j - v j * T) (h j η)‖ ≤ δ * ‖h j η‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_comm_le_commSeminorm (hvM j) (hv_norm j)) (norm_nonneg _))
      have hb2 : ‖v j ((T * h j - h j * T) η)‖ ≤ ‖u_map (h j)‖ := by
        calc ‖v j ((T * h j - h j * T) η)‖ ≤ ‖v j‖ * ‖(T * h j - h j * T) η‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * ‖u_map (h j)‖ :=
              mul_le_mul_of_nonneg_right (hv_norm j) (norm_nonneg _)
          _ = ‖u_map (h j)‖ := one_mul _
      have hle : ‖(T * c j - c j * T) η‖ ≤ δ * ‖h j η‖ + ‖u_map (h j)‖ :=
        htri.trans (add_le_add hb1 hb2)
      nlinarith [norm_nonneg ((T * c j - c j * T) η),
        mul_nonneg hδ_nn (norm_nonneg (h j η)), norm_nonneg (u_map (h j)),
        sq_nonneg (δ * ‖h j η‖ - ‖u_map (h j)‖)]
    have hsum_h_eta : ∑ j : Fin n, ‖h j η‖ ^ 2 ≤ (1 + (n : ℝ) * ε ^ 2) * ‖η‖ ^ 2 := by
      calc ∑ j : Fin n, ‖h j η‖ ^ 2
          = ∑ j : Fin n, (‖c j η‖ ^ 2 + ε ^ 2 * ‖η‖ ^ 2) :=
              Finset.sum_congr rfl fun j _ => hh_norm_sq j η
        _ = (∑ j : Fin n, ‖c j η‖ ^ 2) + (n : ℝ) * (ε ^ 2 * ‖η‖ ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
        _ ≤ ‖η‖ ^ 2 + (n : ℝ) * (ε ^ 2 * ‖η‖ ^ 2) := by linarith [hcol η]
        _ = (1 + (n : ℝ) * ε ^ 2) * ‖η‖ ^ 2 := by ring
    have hsum_h2_norm : ‖∑ j : Fin n, h j * h j‖ ≤ 1 + (n : ℝ) * ε ^ 2 := by
      have hsa_sum : IsSelfAdjoint (∑ j : Fin n, h j * h j) := by
        change star (∑ j : Fin n, h j * h j) = ∑ j : Fin n, h j * h j
        rw [star_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [star_mul, (hh_sa j).star_eq]
      apply norm_le_of_selfAdjoint_abs_re_inner_le hsa_sum (by positivity)
      intro z
      have hinner_eq : RCLike.re ⟪(∑ j : Fin n, h j * h j) z, z⟫_ℂ =
          ∑ j : Fin n, ‖h j z‖ ^ 2 := by
        rw [_root_.sum_apply, sum_inner, map_sum]
        apply Finset.sum_congr rfl; intro j _
        have hsa : ContinuousLinearMap.adjoint (h j) = h j := hh_sa j
        have h1_eq : ⟪(h j * h j) z, z⟫_ℂ = ⟪h j z, h j z⟫_ℂ := by
          calc ⟪(h j * h j) z, z⟫_ℂ = ⟪ContinuousLinearMap.adjoint (h j) (h j z), z⟫_ℂ := by
                rw [hsa]; rfl
            _ = ⟪h j z, h j z⟫_ℂ := adjoint_inner_left _ _ _
        rw [h1_eq]
        exact re_inner_self_eq_norm_sq (h j z)
      rw [hinner_eq]
      have hnn : 0 ≤ ∑ j : Fin n, ‖h j z‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      rw [abs_of_nonneg hnn]
      calc ∑ j : Fin n, ‖h j z‖ ^ 2
          = ∑ j : Fin n, (‖c j z‖ ^ 2 + ε ^ 2 * ‖z‖ ^ 2) :=
              Finset.sum_congr rfl fun j _ => hh_norm_sq j z
        _ = (∑ j : Fin n, ‖c j z‖ ^ 2) + (n : ℝ) * (ε ^ 2 * ‖z‖ ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
        _ ≤ ‖z‖ ^ 2 + (n : ℝ) * (ε ^ 2 * ‖z‖ ^ 2) := by linarith [hcol z]
        _ = (1 + (n : ℝ) * ε ^ 2) * ‖z‖ ^ 2 := by ring
    have hnclgi : ∑ j : Fin n, ‖u_map (h j)‖ ^ 2 ≤
        C * (δ * ‖η‖) ^ 2 * (1 + (n : ℝ) * ε ^ 2) :=
      (h1 K M hVNA u_map (δ * ‖η‖) hB_nn hu_bound n h hhM hh_sa).trans
        (mul_le_mul_of_nonneg_left hsum_h2_norm (mul_nonneg hC.le (sq_nonneg _)))
    calc ∑ j : Fin n, ‖(T * c j - c j * T) η‖ ^ 2
        ≤ ∑ j : Fin n, (2 * δ ^ 2 * ‖h j η‖ ^ 2 + 2 * ‖u_map (h j)‖ ^ 2) :=
            Finset.sum_le_sum fun j _ => hterm_le j
      _ = 2 * δ ^ 2 * (∑ j : Fin n, ‖h j η‖ ^ 2) + 2 * (∑ j : Fin n, ‖u_map (h j)‖ ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * δ ^ 2 * ((1 + (n : ℝ) * ε ^ 2) * ‖η‖ ^ 2) +
            2 * (C * (δ * ‖η‖) ^ 2 * (1 + (n : ℝ) * ε ^ 2)) :=
            add_le_add
              (mul_le_mul_of_nonneg_left hsum_h_eta (mul_nonneg (by norm_num) (sq_nonneg δ)))
              (mul_le_mul_of_nonneg_left hnclgi (by norm_num))
      _ = 2 * (1 + C) * (δ * ‖η‖) ^ 2 * (1 + (n : ℝ) * ε ^ 2) := by ring
  by_contra hlt
  push Not at hlt
  set L := ∑ j : Fin n, ‖(T * c j - c j * T) η‖ ^ 2
  set R := 2 * (1 + C) * (δ * ‖η‖) ^ 2
  have hR_nn : 0 ≤ R := by positivity
  set d := L - R
  have hd_pos : 0 < d := by linarith
  set denom := 2 * (R * (n : ℝ) + 1)
  have hdenom_pos : 0 < denom := by positivity
  set ε := Real.sqrt (d / denom)
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (div_pos hd_pos hdenom_pos)
  have hε_sq : ε ^ 2 = d / denom := Real.sq_sqrt (div_nonneg hd_pos.le hdenom_pos.le)
  have hbd := heps ε hε_pos
  have hR_n : R * ((n : ℝ) * ε ^ 2) ≤ d / 2 := by
    rw [hε_sq]
    have hle : R * (n : ℝ) ≤ R * (n : ℝ) + 1 := by linarith
    have hmul : R * ((n : ℝ) * (d / denom)) = (R * (n : ℝ)) * d / (2 * (R * (n : ℝ) + 1)) := by
      dsimp only [denom]; ring
    rw [hmul, div_le_div_iff₀ hdenom_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  linarith

private lemma amplified_comm_bound_of_cyclic
    [TopologicalSpace.SeparableSpace K]
    {C : ℝ} (hC : 0 < C)
    (h1 : ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      [TopologicalSpace.SeparableSpace K] (M : StarSubalgebra ℂ (K →L[ℂ] K)),
      Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M →
      ∀ (u : (K →L[ℂ] K) →L[ℂ] K) (B : ℝ), 0 ≤ B →
        (∀ x ∈ M, ‖u x‖ ≤ B * ‖x‖) →
        ∀ (n : ℕ) (h : Fin n → K →L[ℂ] K),
          (∀ j, h j ∈ M) → (∀ j, IsSelfAdjoint (h j)) →
          ∑ j : Fin n, ‖u (h j)‖ ^ 2 ≤ C * B ^ 2 * ‖∑ j : Fin n, h j * h j‖)
    {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hVNA : Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M)
    {ξ : K} (hCyc : DenseRange (fun x : M => (x : K →L[ℂ] K) ξ))
    (T : K →L[ℂ] K) (n : ℕ) (X : Matrix (Fin n) (Fin n) (K →L[ℂ] K))
    (D Q : PiLp 2 (fun _ : Fin n => K) →L[ℂ] PiLp 2 (fun _ : Fin n => K))
    (hX : ∀ i j, X i j ∈ M) (hD : ∀ w i, D w i = T (w i))
    (hQ : ∀ w i, Q w i = ∑ j, X i j (w j)) :
    ‖D * Q - Q * D‖ ≤
      2 * Real.sqrt (2 * (1 + C)) * commSeminorm (M : Set (K →L[ℂ] K)) T * ‖Q‖ := by
  set δ := commSeminorm (M : Set (K →L[ℂ] K)) T
  set K_col := Real.sqrt (2 * (1 + C))
  set B := 2 * K_col * δ
  have hδ_nn : 0 ≤ δ := commSeminorm_nonneg _ _
  have hK_nn : 0 ≤ K_col := Real.sqrt_nonneg _
  have hB_nn : 0 ≤ B := by positivity
  by_cases hQ0 : Q = 0
  · simp [hQ0]
  have hQ_pos : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  have hinner_bound : ∀ w v : PiLp 2 (fun _ : Fin n => K),
      ‖⟪(D * Q - Q * D) w, v⟫_ℂ‖ ≤ B * ‖Q‖ * ‖w‖ * ‖v‖ := by
    intro w v
    have heps : ∀ ε : ℝ, 0 < ε →
        ‖⟪(D * Q - Q * D) w, v⟫_ℂ‖ ≤
          B * ‖Q‖ * ‖w‖ * ‖v‖ +
            (B * ‖Q‖ * (Real.sqrt (n : ℝ) + ‖ξ‖) +
              ‖D * Q - Q * D‖ * Real.sqrt (n : ℝ)) * ‖v‖ * ε := by
      intro ε hε
      have happrox : ∀ j : Fin n, ∃ a : M, ‖w j - (a : K →L[ℂ] K) ξ‖ < ε := by
        intro j
        obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp hCyc (w j) ε hε
        exact ⟨a, by simpa [dist_eq_norm, norm_sub_rev] using ha⟩
      choose a_sub ha_dist using happrox
      let a : Fin n → K →L[ℂ] K := fun j => (a_sub j : K →L[ℂ] K)
      have haM : ∀ j, a j ∈ M := fun j => (a_sub j).2
      let w' : PiLp 2 (fun _ : Fin n => K) := WithLp.toLp 2 (fun j => a j ξ)
      have hw_diff : ‖w - w'‖ ≤ Real.sqrt (n : ℝ) * ε := by
        have hsq : ‖w - w'‖ ^ 2 ≤ (Real.sqrt (n : ℝ) * ε) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
          calc ∑ j : Fin n, ‖(w - w') j‖ ^ 2
              = ∑ j : Fin n, ‖w j - a j ξ‖ ^ 2 := rfl
            _ ≤ ∑ _j : Fin n, ε ^ 2 :=
                Finset.sum_le_sum fun j _ =>
                  pow_le_pow_left₀ (norm_nonneg _) (ha_dist j).le 2
            _ = (n : ℝ) * ε ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        nlinarith [norm_nonneg (w - w'), mul_nonneg (Real.sqrt_nonneg (n : ℝ)) hε.le]
      have hw'_le : ‖w'‖ ≤ ‖w‖ + Real.sqrt (n : ℝ) * ε := by
        have h1_tri : ‖w'‖ ≤ ‖w‖ + ‖w - w'‖ := by
          calc ‖w'‖ = ‖w - (w - w')‖ := by abel_nf
            _ ≤ ‖w‖ + ‖w - w'‖ := norm_sub_le _ _
        linarith
      let A : K →L[ℂ] K := ∑ j : Fin n, star (a j) * a j
      have hAM : A ∈ M := M.sum_mem fun j _ => M.mul_mem (M.star_mem' (haM j)) (haM j)
      have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun j _ => star_mul_self_nonneg (a j)
      have hA_sa : IsSelfAdjoint A := by
        change star (∑ j : Fin n, star (a j) * a j) = ∑ j : Fin n, star (a j) * a j
        rw [star_sum]
        apply Finset.sum_congr rfl; intro j _
        exact (IsSelfAdjoint.star_mul_self (a j)).star_eq
      obtain ⟨h, hinv, hhM, hhinvM, hh_sa, _hhinv_sa, hhh, hhinv_h, hh_hinv⟩ :=
        exists_reg_sqrt hVNA hAM hA_nonneg hA_sa hε
      have hh_norm_sq : ∀ z : K, ‖h z‖ ^ 2 = (∑ j : Fin n, ‖a j z‖ ^ 2) + ε ^ 2 * ‖z‖ ^ 2 := by
        intro z
        have h1_eq : ⟪h z, h z⟫_ℂ = ⟪(h * h) z, z⟫_ℂ := by
          have hsa : ContinuousLinearMap.adjoint h = h := hh_sa
          calc ⟪h z, h z⟫_ℂ = ⟪ContinuousLinearMap.adjoint h (h z), z⟫_ℂ := by
                rw [← adjoint_inner_left]
            _ = ⟪(h * h) z, z⟫_ℂ := by rw [hsa]; rfl
        have hre := congrArg Complex.re h1_eq
        rw [re_inner_self_eq_norm_sq, hhh] at hre
        simp only [A, _root_.add_apply, _root_.sum_apply,
          _root_.smul_apply, one_apply_eq_self,
          inner_add_left, sum_inner, inner_smul_left, inner_star_mul_self,
          Complex.add_re, Complex.re_sum, Complex.conj_ofReal,
          Complex.re_ofReal_mul, re_inner_self_eq_norm_sq] at hre
        exact hre
      let ta : Fin n → K →L[ℂ] K := fun j => a j * hinv
      have htaM : ∀ j, ta j ∈ M := fun j => M.mul_mem (haM j) hhinvM
      set η : K := h ξ
      have hta_eta : ∀ j, ta j η = a j ξ := fun j => by
        change (a j * hinv * h) ξ = a j ξ
        rw [mul_assoc, hhinv_h, mul_one]
      have hta_col : ∀ z : K, ∑ j : Fin n, ‖ta j z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        intro z
        have h1_le : ∑ j : Fin n, ‖a j (hinv z)‖ ^ 2 ≤ ‖h (hinv z)‖ ^ 2 := by
          rw [hh_norm_sq (hinv z)]
          linarith [mul_nonneg (sq_nonneg ε) (sq_nonneg ‖hinv z‖)]
        have h2_eq : h (hinv z) = z := by
          change (h * hinv) z = z; rw [hh_hinv]; rfl
        rw [h2_eq] at h1_le
        exact h1_le
      have hη_le : ‖η‖ ≤ ‖w‖ + (Real.sqrt (n : ℝ) + ‖ξ‖) * ε := by
        have hsq : ‖η‖ ^ 2 = ‖w'‖ ^ 2 + ε ^ 2 * ‖ξ‖ ^ 2 := by
          rw [hh_norm_sq ξ, PiLp.norm_sq_eq_of_L2]
        have h1_le : ‖η‖ ≤ ‖w'‖ + ε * ‖ξ‖ := by
          nlinarith [norm_nonneg η, norm_nonneg w', mul_nonneg hε.le (norm_nonneg ξ)]
        linarith
      let y : Fin n → K →L[ℂ] K := fun i => ((‖Q‖⁻¹ : ℝ) : ℂ) • ∑ j : Fin n, X i j * ta j
      have hyM : ∀ i, y i ∈ M := fun i =>
        M.smul_mem (M.sum_mem fun j _ => M.mul_mem (hX i j) (htaM j)) _
      have hy_col : ∀ z : K, ∑ i : Fin n, ‖y i z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        intro z
        let vz : PiLp 2 (fun _ : Fin n => K) := WithLp.toLp 2 (fun j => ta j z)
        have hQvz : ∀ i, Q vz i = (∑ j : Fin n, X i j * ta j) z := by
          intro i
          rw [hQ vz i, _root_.sum_apply]
          rfl
        have hQvz_sq : ∑ i : Fin n, ‖(∑ j : Fin n, X i j * ta j) z‖ ^ 2 ≤ ‖Q‖ ^ 2 * ‖z‖ ^ 2 := by
          calc ∑ i : Fin n, ‖(∑ j : Fin n, X i j * ta j) z‖ ^ 2
              = ∑ i : Fin n, ‖Q vz i‖ ^ 2 := Finset.sum_congr rfl fun i _ => by rw [hQvz i]
            _ = ‖Q vz‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
            _ ≤ (‖Q‖ * ‖vz‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (Q.le_opNorm vz) 2
            _ = ‖Q‖ ^ 2 * (∑ j : Fin n, ‖ta j z‖ ^ 2) := by
                rw [mul_pow, PiLp.norm_sq_eq_of_L2]
            _ ≤ ‖Q‖ ^ 2 * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left (hta_col z) (sq_nonneg ‖Q‖)
        calc ∑ i : Fin n, ‖y i z‖ ^ 2
            = ∑ i : Fin n, (‖Q‖⁻¹ ^ 2 * ‖(∑ j : Fin n, X i j * ta j) z‖ ^ 2) := by
                apply Finset.sum_congr rfl; intro i _
                dsimp only [y]
                rw [_root_.smul_apply, norm_smul, Complex.norm_real,
                  Real.norm_of_nonneg (inv_nonneg.mpr hQ_pos.le), mul_pow]
          _ = ‖Q‖⁻¹ ^ 2 * ∑ i : Fin n, ‖(∑ j : Fin n, X i j * ta j) z‖ ^ 2 := by
                rw [← Finset.mul_sum]
          _ ≤ ‖Q‖⁻¹ ^ 2 * (‖Q‖ ^ 2 * ‖z‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hQvz_sq (sq_nonneg _)
          _ = ‖z‖ ^ 2 := by field_simp [hQ_pos.ne']
      let d_ta_vec : PiLp 2 (fun _ : Fin n => K) :=
        WithLp.toLp 2 (fun j => (T * ta j - ta j * T) η)
      have hdecomp : ⟪(D * Q - Q * D) w', v⟫_ℂ =
          ((‖Q‖ : ℝ) : ℂ) * (∑ i : Fin n, ⟪(T * y i - y i * T) η, v i⟫_ℂ) -
            ⟪Q d_ta_vec, v⟫_ℂ := by
        rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _
        have hLHS_i : ((D * Q - Q * D) w') i =
            ∑ j : Fin n, (T * X i j - X i j * T) (ta j η) := by
          change D (Q w') i - Q (D w') i = _
          rw [hD (Q w') i, hQ w' i, hQ (D w') i, map_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro j _
          rw [hD w' j]
          change T (X i j (a j ξ)) - X i j (T (a j ξ)) = T (X i j (ta j η)) - X i j (T (ta j η))
          rw [hta_eta j]
        have hRHS1_i : ((‖Q‖ : ℝ) : ℂ) • ((T * y i - y i * T) η) =
            ∑ j : Fin n, (T * (X i j * ta j) - (X i j * ta j) * T) η := by
          have hcomm_y : ((‖Q‖ : ℝ) : ℂ) • (T * y i - y i * T) =
              ∑ j : Fin n, (T * (X i j * ta j) - (X i j * ta j) * T) := by
            dsimp only [y]
            rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul,
              ← Complex.ofReal_mul, mul_inv_cancel₀ hQ_pos.ne', Complex.ofReal_one, one_smul,
              Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
          simpa using congrArg (fun F : K →L[ℂ] K => F η) hcomm_y
        have hRHS2_i : Q d_ta_vec i = ∑ j : Fin n, (X i j * (T * ta j - ta j * T)) η := by
          rw [hQ d_ta_vec i]; rfl
        have hvec_eq : ((D * Q - Q * D) w') i =
            ((‖Q‖ : ℝ) : ℂ) • ((T * y i - y i * T) η) - Q d_ta_vec i := by
          rw [hLHS_i, hRHS1_i, hRHS2_i, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro j _
          have hid : (T * X i j - X i j * T) * ta j =
              (T * (X i j * ta j) - (X i j * ta j) * T) - X i j * (T * ta j - ta j * T) := by
            noncomm_ring
          exact congrArg (fun F : K →L[ℂ] K => F η) hid
        rw [hvec_eq, inner_sub_left, inner_smul_left, Complex.conj_ofReal]
      have hcol_y : ∑ i : Fin n, ‖(T * y i - y i * T) η‖ ^ 2 ≤ (K_col * δ * ‖η‖) ^ 2 := by
        have hb := column_derivation_bound hC h1 hVNA T η n y hyM hy_col
        have hsq : K_col ^ 2 = 2 * (1 + C) := Real.sq_sqrt (by positivity)
        calc ∑ i : Fin n, ‖(T * y i - y i * T) η‖ ^ 2
            ≤ 2 * (1 + C) * (δ * ‖η‖) ^ 2 := hb
          _ = K_col ^ 2 * (δ * ‖η‖) ^ 2 := by rw [hsq]
          _ = (K_col * δ * ‖η‖) ^ 2 := by ring
      have hcol_ta : ∑ j : Fin n, ‖(T * ta j - ta j * T) η‖ ^ 2 ≤ (K_col * δ * ‖η‖) ^ 2 := by
        have hb := column_derivation_bound hC h1 hVNA T η n ta htaM hta_col
        have hsq : K_col ^ 2 = 2 * (1 + C) := Real.sq_sqrt (by positivity)
        calc ∑ j : Fin n, ‖(T * ta j - ta j * T) η‖ ^ 2
            ≤ 2 * (1 + C) * (δ * ‖η‖) ^ 2 := hb
          _ = K_col ^ 2 * (δ * ‖η‖) ^ 2 := by rw [hsq]
          _ = (K_col * δ * ‖η‖) ^ 2 := by ring
      have hterm1 : ‖((‖Q‖ : ℝ) : ℂ) * (∑ i : Fin n, ⟪(T * y i - y i * T) η, v i⟫_ℂ)‖ ≤
          K_col * δ * ‖Q‖ * ‖η‖ * ‖v‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hQ_pos.le]
        let dy_vec : PiLp 2 (fun _ : Fin n => K) :=
          WithLp.toLp 2 (fun i => (T * y i - y i * T) η)
        have hsum_inner : ∑ i : Fin n, ⟪(T * y i - y i * T) η, v i⟫_ℂ = ⟪dy_vec, v⟫_ℂ := by
          rw [PiLp.inner_apply]
        have hdy_le : ‖dy_vec‖ ≤ K_col * δ * ‖η‖ := by
          have hsq : ‖dy_vec‖ ^ 2 ≤ (K_col * δ * ‖η‖) ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]; exact hcol_y
          nlinarith [norm_nonneg dy_vec, mul_nonneg (mul_nonneg hK_nn hδ_nn) (norm_nonneg η)]
        rw [hsum_inner]
        calc ‖Q‖ * ‖⟪dy_vec, v⟫_ℂ‖ ≤ ‖Q‖ * (‖dy_vec‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hQ_pos.le
          _ ≤ ‖Q‖ * ((K_col * δ * ‖η‖) * ‖v‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdy_le (norm_nonneg v)) hQ_pos.le
          _ = K_col * δ * ‖Q‖ * ‖η‖ * ‖v‖ := by ring
      have hterm2 : ‖⟪Q d_ta_vec, v⟫_ℂ‖ ≤ K_col * δ * ‖Q‖ * ‖η‖ * ‖v‖ := by
        have hdta_le : ‖d_ta_vec‖ ≤ K_col * δ * ‖η‖ := by
          have hsq : ‖d_ta_vec‖ ^ 2 ≤ (K_col * δ * ‖η‖) ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]; exact hcol_ta
          nlinarith [norm_nonneg d_ta_vec, mul_nonneg (mul_nonneg hK_nn hδ_nn) (norm_nonneg η)]
        calc ‖⟪Q d_ta_vec, v⟫_ℂ‖ ≤ ‖Q d_ta_vec‖ * ‖v‖ := norm_inner_le_norm _ _
          _ ≤ (‖Q‖ * ‖d_ta_vec‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (Q.le_opNorm _) (norm_nonneg v)
          _ ≤ (‖Q‖ * (K_col * δ * ‖η‖)) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdta_le hQ_pos.le) (norm_nonneg v)
          _ = K_col * δ * ‖Q‖ * ‖η‖ * ‖v‖ := by ring
      have hw'_bound : ‖⟪(D * Q - Q * D) w', v⟫_ℂ‖ ≤ B * ‖Q‖ * ‖η‖ * ‖v‖ := by
        rw [hdecomp]
        calc ‖((‖Q‖ : ℝ) : ℂ) * (∑ i : Fin n, ⟪(T * y i - y i * T) η, v i⟫_ℂ) - ⟪Q d_ta_vec, v⟫_ℂ‖
            ≤ ‖((‖Q‖ : ℝ) : ℂ) * (∑ i : Fin n, ⟪(T * y i - y i * T) η, v i⟫_ℂ)‖ +
                ‖⟪Q d_ta_vec, v⟫_ℂ‖ := norm_sub_le _ _
          _ ≤ K_col * δ * ‖Q‖ * ‖η‖ * ‖v‖ + K_col * δ * ‖Q‖ * ‖η‖ * ‖v‖ :=
              add_le_add hterm1 hterm2
          _ = B * ‖Q‖ * ‖η‖ * ‖v‖ := by dsimp only [B]; ring
      have hdiff_bound : ‖⟪(D * Q - Q * D) (w - w'), v⟫_ℂ‖ ≤
          ‖D * Q - Q * D‖ * Real.sqrt (n : ℝ) * ‖v‖ * ε := by
        calc ‖⟪(D * Q - Q * D) (w - w'), v⟫_ℂ‖
            ≤ ‖(D * Q - Q * D) (w - w')‖ * ‖v‖ := norm_inner_le_norm _ _
          _ ≤ (‖D * Q - Q * D‖ * ‖w - w'‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right ((D * Q - Q * D).le_opNorm _) (norm_nonneg v)
          _ ≤ (‖D * Q - Q * D‖ * (Real.sqrt (n : ℝ) * ε)) * ‖v‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hw_diff (norm_nonneg _)) (norm_nonneg v)
          _ = ‖D * Q - Q * D‖ * Real.sqrt (n : ℝ) * ‖v‖ * ε := by ring
      have hsplit : ⟪(D * Q - Q * D) w, v⟫_ℂ =
          ⟪(D * Q - Q * D) w', v⟫_ℂ + ⟪(D * Q - Q * D) (w - w'), v⟫_ℂ := by
        rw [← inner_add_left, ← map_add, add_sub_cancel]
      calc ‖⟪(D * Q - Q * D) w, v⟫_ℂ‖
          ≤ ‖⟪(D * Q - Q * D) w', v⟫_ℂ‖ + ‖⟪(D * Q - Q * D) (w - w'), v⟫_ℂ‖ := by
              rw [hsplit]; exact norm_add_le _ _
        _ ≤ B * ‖Q‖ * ‖η‖ * ‖v‖ + ‖D * Q - Q * D‖ * Real.sqrt (n : ℝ) * ‖v‖ * ε :=
              add_le_add hw'_bound hdiff_bound
        _ ≤ B * ‖Q‖ * (‖w‖ + (Real.sqrt (n : ℝ) + ‖ξ‖) * ε) * ‖v‖ +
              ‖D * Q - Q * D‖ * Real.sqrt (n : ℝ) * ‖v‖ * ε := by
              have hmul_nn : 0 ≤ B * ‖Q‖ := mul_nonneg hB_nn hQ_pos.le
              have hle1 : B * ‖Q‖ * ‖η‖ * ‖v‖ ≤
                  B * ‖Q‖ * (‖w‖ + (Real.sqrt (n : ℝ) + ‖ξ‖) * ε) * ‖v‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le hmul_nn) (norm_nonneg v)
              linarith
        _ = B * ‖Q‖ * ‖w‖ * ‖v‖ +
              (B * ‖Q‖ * (Real.sqrt (n : ℝ) + ‖ξ‖) +
                ‖D * Q - Q * D‖ * Real.sqrt (n : ℝ)) * ‖v‖ * ε := by ring
    by_contra hlt
    push Not at hlt
    set L := ‖⟪(D * Q - Q * D) w, v⟫_ℂ‖
    set R := B * ‖Q‖ * ‖w‖ * ‖v‖
    set M_const := (B * ‖Q‖ * (Real.sqrt (n : ℝ) + ‖ξ‖) +
      ‖D * Q - Q * D‖ * Real.sqrt (n : ℝ)) * ‖v‖
    have hM_nn : 0 ≤ M_const := by positivity
    set ε := (L - R) / (2 * (M_const + 1))
    have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
    have hbd := heps ε hε_pos
    have hMeps : M_const * ε ≤ (L - R) / 2 := by
      dsimp only [ε]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    linarith
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB_nn hQ_pos.le)
  intro w
  set y := (D * Q - Q * D) w
  have hb := hinner_bound w y
  have hnorm_inner : ‖⟪y, y⟫_ℂ‖ = ‖y‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [hnorm_inner] at hb
  by_cases hy : ‖y‖ = 0
  · rw [hy]; exact mul_nonneg (mul_nonneg hB_nn hQ_pos.le) (norm_nonneg w)
  have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
  nlinarith


end SecC

end

end OMA.P_mo_478297_R1_H2_R1_H4_R1_H2

open scoped InnerProductSpace in
private theorem OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.dist_of_amp (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (M : StarSubalgebra ℂ (K →L[ℂ] K))
    (hVNA : Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M)
    (T : K →L[ℂ] K) (B : ℝ) (hB : 0 ≤ B)
    (hamp : ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) (K →L[ℂ] K))
        (D Q : PiLp 2 (fun _ : Fin n => K) →L[ℂ] PiLp 2 (fun _ : Fin n => K)),
        (∀ i j, X i j ∈ M) → (∀ w i, D w i = T (w i)) →
        (∀ w i, Q w i = ∑ j, X i j (w j)) →
        ‖D * Q - Q * D‖ ≤ B * ‖Q‖) :
    sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (K →L[ℂ] K))) ≤ B := by
  by_contra hlt
  push Not at hlt
  set d := sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (K →L[ℂ] K)))
  set r' := (B + d) / 2
  have hr'_pos : 0 < r' := by dsimp only [r']; linarith
  have hr'_gt : B < r' := by dsimp only [r']; linarith
  have hr'_lt : r' < d := by dsimp only [r']; linarith
  obtain ⟨n, u, v, hu, hv, hann, hT_gt⟩ :=
    OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.exists_finite_rank_annihilator M T hr'_pos hr'_lt
  let S : StarSubalgebra ℂ (K →L[ℂ] K) :=
    OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.centralizerStarSubalgebra M
  obtain ⟨Q_big, Q, hQ_norm, hQ_cent, hQ_entry, hT_comm⟩ :=
    OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.exists_block_commutant_proj S n u v hann
  have hQ_M : ∀ i j, Q i j ∈ M := by
    intro i j
    change Q i j ∈ (M : Set (K →L[ℂ] K))
    rw [← hVNA]
    exact hQ_cent i j
  have hcomm_le :
      ‖OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T * Q_big -
        Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T‖ ≤ B := by
    calc ‖OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T * Q_big -
            Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T‖
        ≤ B * ‖Q_big‖ :=
          hamp n Q (OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T) Q_big hQ_M
            (OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp_apply n T) hQ_entry
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left hQ_norm hB
      _ = B := mul_one B
  have hu_norm : ‖WithLp.toLp 2 u‖ ≤ 1 := by
    have hsq : ‖WithLp.toLp 2 u‖ ^ 2 ≤ 1 := by rw [PiLp.norm_sq_eq_of_L2]; exact hu
    nlinarith [norm_nonneg (WithLp.toLp 2 u)]
  have hv_norm : ‖WithLp.toLp 2 v‖ ≤ 1 := by
    have hsq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ 1 := by rw [PiLp.norm_sq_eq_of_L2]; exact hv
    nlinarith [norm_nonneg (WithLp.toLp 2 v)]
  have hval_le : ‖∑ i, ⟪T (u i), v i⟫_ℂ‖ ≤
      ‖OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T * Q_big -
        Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T‖ := by
    rw [hT_comm T]
    calc ‖⟪(OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T * Q_big -
              Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T)
            (WithLp.toLp 2 u), WithLp.toLp 2 v⟫_ℂ‖
        ≤ ‖(OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T * Q_big -
              Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T)
            (WithLp.toLp 2 u)‖ * ‖WithLp.toLp 2 v‖ := norm_inner_le_norm _ _
      _ ≤ (‖OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T * Q_big -
              Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T‖ *
            ‖WithLp.toLp 2 u‖) * ‖WithLp.toLp 2 v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (‖OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T * Q_big -
              Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T‖ * 1) * 1 := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hu_norm (norm_nonneg _)
          · exact hv_norm
          · exact norm_nonneg _
          · exact mul_nonneg (norm_nonneg _) zero_le_one
      _ = ‖OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T * Q_big -
            Q_big * OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.diagOp n T‖ := by ring
  linarith

theorem OMA.solution : OMA.R_mo_478297_R1_H2_R1_H4_R1.H2 := by
  refine ⟨2 * Real.sqrt (2 * (1 + 4)), by positivity, ?_⟩
  intro K _ _ _ _ M hVNA _hFac _hDiffuse _hFin hCyc T _hT_sa
  obtain ⟨ξ, hCyc⟩ := hCyc
  apply OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.dist_of_amp K M hVNA T
    (2 * Real.sqrt (2 * (1 + 4)) * OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.commSeminorm (M : Set (K →L[ℂ] K)) T)
    (mul_nonneg (by positivity) (OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.commSeminorm_nonneg _ _))
  intro n X D Q hX hD hQ
  exact OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.amplified_comm_bound_of_cyclic (by norm_num)
    (fun K _ _ _ _ M hV u B hB hu n h hM hsa =>
      OMA.P_mo_478297_R1_H2_R1_H4_R1_H2.groth_main hV u B hB hu n h hM hsa) hVNA hCyc T n X D Q hX hD hQ
