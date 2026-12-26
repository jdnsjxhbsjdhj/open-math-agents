import OMAStatements.S_tcs500_2229_qma_versus_qma2
import Mathlib

namespace OMA.S_tcs500_2229_qma_versus_qma2

open scoped BigOperators

/-! ### Section 1: Basic Quadratic Form & Complex Inner-Product Lemmas -/

def qform {α : Type*} [Fintype α] (M : Matrix α α ℂ) (ψ : α → ℂ) : ℂ :=
  ∑ p : α, ∑ q : α, star (ψ p) * M p q * ψ q

lemma acceptProb_eq_re {α : Type*} [Fintype α] (M : Matrix α α ℂ) (ψ : α → ℂ) :
    acceptProb M ψ = (qform M ψ).re := rfl

lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma qform_zero_vec {α : Type*} [Fintype α] (M : Matrix α α ℂ) :
    qform M 0 = 0 := by
  simp [qform]

lemma acceptProb_zero_vec {α : Type*} [Fintype α] (M : Matrix α α ℂ) :
    acceptProb M 0 = 0 := by
  simp [acceptProb]

lemma qform_real_smul {α : Type*} [Fintype α] (M : Matrix α α ℂ) (c : ℝ) (ψ : α → ℂ) :
    qform M (fun x => (c : ℂ) * ψ x) = ((c ^ 2 : ℝ) : ℂ) * qform M ψ := by
  unfold qform
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
  push_cast
  ring

lemma acceptProb_real_smul {α : Type*} [Fintype α] (M : Matrix α α ℂ) (c : ℝ) (ψ : α → ℂ) :
    acceptProb M (fun x => (c : ℂ) * ψ x) = c ^ 2 * acceptProb M ψ := by
  rw [acceptProb_eq_re, qform_real_smul, Complex.re_ofReal_mul]
  rfl

lemma qform_one {α : Type*} [Fintype α] [DecidableEq α] (ψ : α → ℂ) :
    qform (1 : Matrix α α ℂ) ψ = ((∑ x : α, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
  unfold qform
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_eq_single p]
  · simp only [↓reduceIte]
    exact star_mul_self_eq_norm_sq (ψ p)
  · intro q _ hqp; simp [Ne.symm hqp]
  · intro hp; exact absurd (Finset.mem_univ p) hp

lemma qform_add {α : Type*} [Fintype α] (A B : Matrix α α ℂ) (ψ : α → ℂ) :
    qform (A + B) ψ = qform A ψ + qform B ψ := by
  unfold qform
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  simp only [Matrix.add_apply]
  ring

lemma qform_sub {α : Type*} [Fintype α] (A B : Matrix α α ℂ) (ψ : α → ℂ) :
    qform (A - B) ψ = qform A ψ - qform B ψ := by
  unfold qform
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  simp only [Matrix.sub_apply]
  ring

lemma qform_smul {α : Type*} [Fintype α] (c : ℂ) (A : Matrix α α ℂ) (ψ : α → ℂ) :
    qform (c • A) ψ = c * qform A ψ := by
  unfold qform
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

/-! ### Section 2: Exact `QMA ⊆ QMA(2)` Embedding (`embedLeft`) -/

lemma isUnitState_tensorProd {d₁ d₂ : ℕ} {u : Fin d₁ → ℂ} {v : Fin d₂ → ℂ}
    (hu : IsUnitState u) (hv : IsUnitState v) :
    IsUnitState (tensorProd u v) := by
  unfold IsUnitState tensorProd at *
  rw [Fintype.sum_prod_type]
  have hfact : ∑ i : Fin d₁, ∑ j : Fin d₂, ‖u i * v j‖ ^ 2 =
      (∑ i : Fin d₁, ‖u i‖ ^ 2) * (∑ j : Fin d₂, ‖v j‖ ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [norm_mul, mul_pow]
  rw [hfact, hu, hv, mul_one]

lemma qform_embedLeft {d₁ d₂ : ℕ} (M₁ : Matrix (Fin d₁) (Fin d₁) ℂ)
    (ψ : Fin d₁ × Fin d₂ → ℂ) :
    qform (embedLeft M₁) ψ = ∑ j : Fin d₂, qform M₁ (fun i => ψ (i, j)) := by
  unfold qform embedLeft
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  refine Finset.sum_congr rfl (fun i₁ _ => ?_)
  rw [Fintype.sum_prod_type]
  simp only [Matrix.of_apply]
  have hinner : ∀ k₁ : Fin d₁,
      ∑ k₂ : Fin d₂, star (ψ (i₁, j)) * (if j = k₂ then M₁ i₁ k₁ else 0) * ψ (k₁, k₂) =
        star (ψ (i₁, j)) * M₁ i₁ k₁ * ψ (k₁, j) := by
    intro k₁
    rw [Finset.sum_eq_single j]
    · simp
    · intro k₂ _ hk2; simp [Ne.symm hk2]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hinner]

lemma acceptProb_embedLeft {d₁ d₂ : ℕ} (M₁ : Matrix (Fin d₁) (Fin d₁) ℂ)
    (ψ : Fin d₁ × Fin d₂ → ℂ) :
    acceptProb (embedLeft M₁) ψ = ∑ j : Fin d₂, acceptProb M₁ (fun i => ψ (i, j)) := by
  rw [acceptProb_eq_re, qform_embedLeft, Complex.re_sum]
  rfl

theorem qma_subset_qma2 (d₁ d₂ : ℕ) (M₁ : Matrix (Fin d₁) (Fin d₁) ℂ) :
    (∀ (u : Fin d₁ → ℂ) (v : Fin d₂ → ℂ),
      IsUnitState u → IsUnitState v →
      IsUnitState (tensorProd u v) ∧
      acceptProb (embedLeft M₁) (tensorProd u v) = acceptProb M₁ u) ∧
    (∀ (s : ℝ), (∀ u : Fin d₁ → ℂ, IsUnitState u → acceptProb M₁ u ≤ s) →
      ∀ ψ : Fin d₁ × Fin d₂ → ℂ, IsUnitState ψ →
        acceptProb (embedLeft M₁) ψ ≤ s) := by
  constructor
  · intro u v hu hv
    refine ⟨isUnitState_tensorProd hu hv, ?_⟩
    rw [acceptProb_embedLeft]
    have hfiber : ∀ j : Fin d₂,
        acceptProb M₁ (fun i => tensorProd u v (i, j)) = ‖v j‖ ^ 2 * acceptProb M₁ u := by
      intro j
      unfold acceptProb tensorProd
      have hq : ∑ p : Fin d₁, ∑ q : Fin d₁, star (u p * v j) * M₁ p q * (u q * v j) =
          ((‖v j‖ ^ 2 : ℝ) : ℂ) * ∑ p : Fin d₁, ∑ q : Fin d₁, star (u p) * M₁ p q * u q := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        rw [star_mul', ← star_mul_self_eq_norm_sq (v j)]
        ring
      rw [hq, Complex.re_ofReal_mul]
    simp_rw [hfiber]
    rw [← Finset.sum_mul, hv, one_mul]
  · intro s hs ψ hψ
    rw [acceptProb_embedLeft]
    have hfiber_le : ∀ j : Fin d₂,
        acceptProb M₁ (fun i => ψ (i, j)) ≤ s * ∑ i : Fin d₁, ‖ψ (i, j)‖ ^ 2 := by
      intro j
      set N : ℝ := ∑ i : Fin d₁, ‖ψ (i, j)‖ ^ 2
      have hNnn : 0 ≤ N := Finset.sum_nonneg (fun i _ => sq_nonneg _)
      by_cases hN0 : N = 0
      · have hzero : (fun i : Fin d₁ => ψ (i, j)) = 0 := by
          ext i
          have hle : ‖ψ (i, j)‖ ^ 2 ≤ N :=
            Finset.single_le_sum (f := fun k => ‖ψ (k, j)‖ ^ 2)
              (fun k _ => sq_nonneg _) (Finset.mem_univ i)
          have hsq0 : ‖ψ (i, j)‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
          have hn0 : ‖ψ (i, j)‖ = 0 := by nlinarith [norm_nonneg (ψ (i, j))]
          exact norm_eq_zero.mp hn0
        rw [hzero, acceptProb_zero_vec, hN0, mul_zero]
      · have hNpos : 0 < N := lt_of_le_of_ne hNnn (Ne.symm hN0)
        have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
        let u : Fin d₁ → ℂ := fun i => ((1 / Real.sqrt N : ℝ) : ℂ) * ψ (i, j)
        have hu_unit : IsUnitState u := by
          unfold IsUnitState
          have hterm : ∀ i : Fin d₁, ‖u i‖ ^ 2 = (1 / N) * ‖ψ (i, j)‖ ^ 2 := by
            intro i
            dsimp only [u]
            rw [norm_mul, mul_pow, Complex.norm_real,
              Real.norm_of_nonneg (by positivity), one_div, inv_pow,
              Real.sq_sqrt (le_of_lt hNpos), one_div]
          simp_rw [hterm]
          rw [← Finset.mul_sum]
          change (1 / N) * N = 1
          field_simp [ne_of_gt hNpos]
        have hscale : (fun i : Fin d₁ => ψ (i, j)) = fun i => ((Real.sqrt N : ℝ) : ℂ) * u i := by
          ext i
          dsimp only [u]
          rw [← mul_assoc, ← Complex.ofReal_mul]
          have h1 : Real.sqrt N * (1 / Real.sqrt N) = 1 := by field_simp [ne_of_gt hsqrt_pos]
          rw [h1, Complex.ofReal_one, one_mul]
        rw [hscale, acceptProb_real_smul, Real.sq_sqrt (le_of_lt hNpos)]
        have hle := hs u hu_unit
        nlinarith
    calc ∑ j : Fin d₂, acceptProb M₁ (fun i => ψ (i, j))
        ≤ ∑ j : Fin d₂, s * ∑ i : Fin d₁, ‖ψ (i, j)‖ ^ 2 :=
          Finset.sum_le_sum (fun j _ => hfiber_le j)
      _ = s * ∑ j : Fin d₂, ∑ i : Fin d₁, ‖ψ (i, j)‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = s * ∑ i : Fin d₁, ∑ j : Fin d₂, ‖ψ (i, j)‖ ^ 2 := by rw [Finset.sum_comm]
      _ = s * 1 := by
          have h1 : ∑ i : Fin d₁, ∑ j : Fin d₂, ‖ψ (i, j)‖ ^ 2 = 1 := by
            rw [← Fintype.sum_prod_type (fun p : Fin d₁ × Fin d₂ => ‖ψ p‖ ^ 2)]; exact hψ
          rw [h1]
      _ = s := mul_one s

/-! ### Section 3: SWAP Test & Symmetric/Antisymmetric Projector Algebra -/

lemma swapMat_mul_self (d : ℕ) : swapMat d * swapMat d = 1 := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.one_apply, swapMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (p.2, p.1)]
  · simp [Prod.ext_iff]
  · intro r _ hr
    have : ¬ (p.2, p.1) = r := fun h => hr h.symm
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma swapMat_conjTranspose (d : ℕ) : (swapMat d).conjTranspose = swapMat d := by
  ext p q
  simp only [Matrix.conjTranspose_apply, swapMat, Matrix.of_apply]
  have hiff : (q.2, q.1) = p ↔ (p.2, p.1) = q := by
    cases p; cases q; simp [Prod.ext_iff, eq_comm, and_comm]
  by_cases h : (p.2, p.1) = q
  · rw [if_pos h, if_pos (hiff.mpr h), star_one]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mp h')), star_zero]

lemma qform_swapMat_tensorProd {d : ℕ} (u v : Fin d → ℂ) :
    qform (swapMat d) (tensorProd u v) = ((‖ip u v‖ ^ 2 : ℝ) : ℂ) := by
  unfold qform swapMat tensorProd
  simp only [Matrix.of_apply]
  have hrow : ∀ p : Fin d × Fin d,
      ∑ q : Fin d × Fin d,
        star (u p.1 * v p.2) * (if (p.2, p.1) = q then 1 else 0) * (u q.1 * v q.2) =
      (star (u p.1) * v p.1) * (star (v p.2) * u p.2) := by
    intro p
    rw [Finset.sum_eq_single (p.2, p.1)]
    · simp only [↓reduceIte, mul_one, star_mul']
      ring
    · intro q _ hq
      have : ¬ (p.2, p.1) = q := fun h => hq h.symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hrow]
  rw [Fintype.sum_prod_type]
  have hfact : ∑ i : Fin d, ∑ j : Fin d, (star (u i) * v i) * (star (v j) * u j) =
      (∑ i : Fin d, star (u i) * v i) * (∑ j : Fin d, star (v j) * u j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
  rw [hfact]
  have hconj : (∑ j : Fin d, star (v j) * u j) = star (ip u v) := by
    unfold ip
    rw [star_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [star_mul', star_star, mul_comm]
  rw [hconj, mul_comm]
  exact star_mul_self_eq_norm_sq (ip u v)

theorem swap_test_spec (d : ℕ) :
    symProj d + antiProj d = 1 ∧
    symProj d * symProj d = symProj d ∧
    antiProj d * antiProj d = antiProj d ∧
    (symProj d).conjTranspose = symProj d ∧
    (antiProj d).conjTranspose = antiProj d ∧
    ∀ (u v : Fin d → ℂ), IsUnitState u → IsUnitState v →
      acceptProb (symProj d) (tensorProd u v) = (1 + ‖ip u v‖ ^ 2) / 2 ∧
      acceptProb (antiProj d) (tensorProd u v) = (1 - ‖ip u v‖ ^ 2) / 2 := by
  have h12star : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.star_def, Complex.conj_ofReal]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold symProj antiProj
    ext p q
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      smul_eq_mul]
    ring
  · unfold symProj
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_add, add_mul, add_mul,
      one_mul, one_mul, mul_one, swapMat_mul_self d]
    ext p q
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    ring
  · unfold antiProj
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_sub, sub_mul, sub_mul,
      one_mul, one_mul, mul_one, swapMat_mul_self d]
    ext p q
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
    ring
  · unfold symProj
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      swapMat_conjTranspose d, h12star]
  · unfold antiProj
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      swapMat_conjTranspose d, h12star]
  · intro u v hu hv
    have hunit : IsUnitState (tensorProd u v) := isUnitState_tensorProd hu hv
    have hq1 : qform (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (tensorProd u v) = 1 := by
      rw [qform_one, hunit]; norm_num
    have hqS : qform (swapMat d) (tensorProd u v) = ((‖ip u v‖ ^ 2 : ℝ) : ℂ) :=
      qform_swapMat_tensorProd u v
    constructor
    · rw [acceptProb_eq_re, symProj, qform_smul, qform_add, hq1, hqS]
      have hcast : (1 / 2 : ℂ) * (1 + ((‖ip u v‖ ^ 2 : ℝ) : ℂ)) =
          (((1 + ‖ip u v‖ ^ 2) / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.ofReal_re]
    · rw [acceptProb_eq_re, antiProj, qform_smul, qform_sub, hq1, hqS]
      have hcast : (1 / 2 : ℂ) * (1 - ((‖ip u v‖ ^ 2 : ℝ) : ℂ)) =
          (((1 - ‖ip u v‖ ^ 2) / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.ofReal_re]

/-! ### Section 4: Universal Entangled-vs-Product Separation (`ω_ent = 1` vs `ω_prod = 1/2`) -/

theorem entangled_vs_product_separation (d : ℕ) (hd : 2 ≤ d) :
    (∀ (u v : Fin d → ℂ), IsUnitState u → IsUnitState v →
      acceptProb (antiProj d) (tensorProd u v) ≤ 1 / 2) ∧
    (∃ (u v : Fin d → ℂ), IsUnitState u ∧ IsUnitState v ∧
      acceptProb (antiProj d) (tensorProd u v) = 1 / 2) ∧
    IsUnitState (singletState d hd) ∧
    acceptProb (antiProj d) (singletState d hd) = 1 := by
  have hswap := (swap_test_spec d).2.2.2.2.2
  let e0 : Fin d := ⟨0, by omega⟩
  let e1 : Fin d := ⟨1, by omega⟩
  have he01 : e0 ≠ e1 := by intro h; have := congrArg Fin.val h; simp [e0, e1] at this
  have hunit_singlet : IsUnitState (singletState d hd) := by
    unfold IsUnitState
    have hp01 : (e0, e1) ≠ (e1, e0) := fun h => he01 (congrArg Prod.fst h)
    have hnorm : ∀ p : Fin d × Fin d,
        ‖singletState d hd p‖ ^ 2 =
        if p = (e0, e1) then (1 / 2 : ℝ) else if p = (e1, e0) then (1 / 2 : ℝ) else 0 := by
      intro p
      unfold singletState
      by_cases h1 : p = (e0, e1)
      · rw [if_pos h1, if_pos h1, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), one_div, inv_pow, Real.sq_sqrt (by norm_num), one_div]
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : p = (e1, e0)
        · rw [if_pos h2, if_pos h2, mul_neg, mul_one, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), one_div, inv_pow, Real.sq_sqrt (by norm_num), one_div]
        · rw [if_neg h2, if_neg h2, mul_zero, norm_zero, zero_pow (by norm_num)]
    simp_rw [hnorm]
    have hsplit : ∀ p : Fin d × Fin d,
        (if p = (e0, e1) then (1 / 2 : ℝ) else if p = (e1, e0) then (1 / 2 : ℝ) else 0) =
        (if p = (e0, e1) then (1 / 2 : ℝ) else 0) + (if p = (e1, e0) then (1 / 2 : ℝ) else 0) := by
      intro p
      by_cases h1 : p = (e0, e1)
      · subst h1; simp [hp01]
      · simp [h1]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    simp
    norm_num
  refine ⟨?_, ?_, hunit_singlet, ?_⟩
  · intro u v hu hv
    rw [(hswap u v hu hv).2]
    nlinarith [sq_nonneg ‖ip u v‖]
  · let u : Fin d → ℂ := fun i => if i = e0 then 1 else 0
    let v : Fin d → ℂ := fun i => if i = e1 then 1 else 0
    have hu : IsUnitState u := by
      unfold IsUnitState
      have : ∀ i : Fin d, ‖u i‖ ^ 2 = if i = e0 then (1 : ℝ) else 0 := by
        intro i; dsimp only [u]; split_ifs <;> norm_num
      simp_rw [this]
      simp
    have hv : IsUnitState v := by
      unfold IsUnitState
      have : ∀ i : Fin d, ‖v i‖ ^ 2 = if i = e1 then (1 : ℝ) else 0 := by
        intro i; dsimp only [v]; split_ifs <;> norm_num
      simp_rw [this]
      simp
    have hip0 : ip u v = 0 := by
      unfold ip
      refine Finset.sum_eq_zero (fun i _ => ?_)
      dsimp only [u, v]
      by_cases h0 : i = e0
      · subst h0; simp [he01]
      · simp [h0]
    refine ⟨u, v, hu, hv, ?_⟩
    rw [(hswap u v hu hv).2, hip0]
    norm_num
  · have hanti_sym : ∀ p : Fin d × Fin d,
        singletState d hd (p.2, p.1) = - singletState d hd p := by
      intro p
      unfold singletState
      by_cases h1 : p = (e0, e1)
      · subst h1
        have h2 : (e1, e0) ≠ (e0, e1) := fun h => he01 (congrArg Prod.fst h).symm
        rw [if_neg h2, if_pos rfl, if_pos rfl]; ring
      · by_cases h2 : p = (e1, e0)
        · subst h2
          rw [if_pos rfl, if_neg h1, if_pos rfl]; ring
        · have h1' : (p.2, p.1) ≠ (e0, e1) := by
            intro heq; apply h2; cases p; simp [Prod.ext_iff] at heq ⊢; exact ⟨heq.2, heq.1⟩
          have h2' : (p.2, p.1) ≠ (e1, e0) := by
            intro heq; apply h1; cases p; simp [Prod.ext_iff] at heq ⊢; exact ⟨heq.2, heq.1⟩
          rw [if_neg h1', if_neg h2', if_neg h1, if_neg h2]; ring
    have hqS : qform (swapMat d) (singletState d hd) = -1 := by
      unfold qform swapMat
      simp only [Matrix.of_apply]
      have hrow : ∀ p : Fin d × Fin d,
          ∑ q : Fin d × Fin d,
            star (singletState d hd p) * (if (p.2, p.1) = q then 1 else 0) * singletState d hd q =
          - ((‖singletState d hd p‖ ^ 2 : ℝ) : ℂ) := by
        intro p
        rw [Finset.sum_eq_single (p.2, p.1)]
        · simp only [↓reduceIte, mul_one, hanti_sym p, mul_neg, star_mul_self_eq_norm_sq]
        · intro q _ hq
          have : ¬ (p.2, p.1) = q := fun h => hq h.symm
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hrow]
      rw [Finset.sum_neg_distrib, ← Complex.ofReal_sum, hunit_singlet]
      norm_num
    have hq1 : qform (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (singletState d hd) = 1 := by
      rw [qform_one, hunit_singlet]; norm_num
    rw [acceptProb_eq_re, antiProj, qform_smul, qform_sub, hq1, hqS]
    norm_num

/-! ### Section 5: Pure-Product Optimality over Separable Mixed States (`SEP`) -/

theorem separable_mixture_pure_optimal (d₁ d₂ m : ℕ)
    (M : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ)
    (w : Fin m → ℝ) (u : Fin m → (Fin d₁ → ℂ)) (v : Fin m → (Fin d₂ → ℂ))
    (hw_nn : ∀ r, 0 ≤ w r) (hw_sum : ∑ r : Fin m, w r = 1) :
    ∃ r : Fin m,
      ∑ j : Fin m, w j * acceptProb M (tensorProd (u j) (v j)) ≤
        acceptProb M (tensorProd (u r) (v r)) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hw_sum
    norm_num at hw_sum
  let f : Fin m → ℝ := fun j => acceptProb M (tensorProd (u j) (v j))
  obtain ⟨r, _, hrmax⟩ := Finset.exists_max_image Finset.univ f hne
  refine ⟨r, ?_⟩
  calc ∑ j : Fin m, w j * f j
      ≤ ∑ j : Fin m, w j * f r :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hrmax j (Finset.mem_univ j)) (hw_nn j))
    _ = (∑ j : Fin m, w j) * f r := (Finset.sum_mul _ _ _).symm
    _ = f r := by rw [hw_sum, one_mul]

/-! ### Main Theorem -/

theorem main_proof :
    (∀ (d₁ d₂ : ℕ) (M₁ : Matrix (Fin d₁) (Fin d₁) ℂ),
      (∀ (u : Fin d₁ → ℂ) (v : Fin d₂ → ℂ),
        IsUnitState u → IsUnitState v →
        IsUnitState (tensorProd u v) ∧
        acceptProb (embedLeft M₁) (tensorProd u v) = acceptProb M₁ u) ∧
      (∀ (s : ℝ), (∀ u : Fin d₁ → ℂ, IsUnitState u → acceptProb M₁ u ≤ s) →
        ∀ ψ : Fin d₁ × Fin d₂ → ℂ, IsUnitState ψ →
          acceptProb (embedLeft M₁) ψ ≤ s)) ∧
    (∀ (d : ℕ),
      symProj d + antiProj d = 1 ∧
      symProj d * symProj d = symProj d ∧
      antiProj d * antiProj d = antiProj d ∧
      (symProj d).conjTranspose = symProj d ∧
      (antiProj d).conjTranspose = antiProj d ∧
      ∀ (u v : Fin d → ℂ), IsUnitState u → IsUnitState v →
        acceptProb (symProj d) (tensorProd u v) = (1 + ‖ip u v‖ ^ 2) / 2 ∧
        acceptProb (antiProj d) (tensorProd u v) = (1 - ‖ip u v‖ ^ 2) / 2) ∧
    (∀ (d : ℕ) (hd : 2 ≤ d),
      (∀ (u v : Fin d → ℂ), IsUnitState u → IsUnitState v →
        acceptProb (antiProj d) (tensorProd u v) ≤ 1 / 2) ∧
      (∃ (u v : Fin d → ℂ), IsUnitState u ∧ IsUnitState v ∧
        acceptProb (antiProj d) (tensorProd u v) = 1 / 2) ∧
      IsUnitState (singletState d hd) ∧
      acceptProb (antiProj d) (singletState d hd) = 1) ∧
    (∀ (d₁ d₂ m : ℕ) (M : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ)
      (w : Fin m → ℝ) (u : Fin m → (Fin d₁ → ℂ)) (v : Fin m → (Fin d₂ → ℂ)),
      (∀ r, 0 ≤ w r) → ∑ r : Fin m, w r = 1 →
      ∃ r : Fin m,
        ∑ j : Fin m, w j * acceptProb M (tensorProd (u j) (v j)) ≤
          acceptProb M (tensorProd (u r) (v r))) :=
  ⟨qma_subset_qma2, swap_test_spec, entangled_vs_product_separation,
    separable_mixture_pure_optimal⟩

end OMA.S_tcs500_2229_qma_versus_qma2

theorem OMA.solution :
    type_of% @OMA.S_tcs500_2229_qma_versus_qma2.main :=
  OMA.S_tcs500_2229_qma_versus_qma2.main_proof
