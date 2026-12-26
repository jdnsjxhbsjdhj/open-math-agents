import OMAStatements.S_tcs500_6933_classical_hardness_of_approximate_boson
import Mathlib

namespace OMA.S_tcs500_6933_classical_hardness_of_approximate_boson

open scoped BigOperators

/-! ### Section 1: Inner Product, `ℓ²` Norm, and Tensor-Power Linear Optics -/

/-- Standard Hilbert inner product `∑ x, conj(ψ x) * φ x` on `α → ℂ`. -/
def ip {α : Type*} [Fintype α] (ψ φ : α → ℂ) : ℂ :=
  ∑ x : α, star (ψ x) * φ x

/-- `n`-photon tensor power action `U^{⊗ n}` on `(Fin n → Fin m) → ℂ`. -/
def tensorPow {n m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)
    (ψ : (Fin n → Fin m) → ℂ) (f : Fin n → Fin m) : ℂ :=
  ∑ g : Fin n → Fin m, (∏ i : Fin n, U (f i) (g i)) * ψ g

lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma l2Norm_nonneg {α : Type*} [Fintype α] (v : α → ℂ) : 0 ≤ l2Norm v :=
  Real.sqrt_nonneg _

lemma l2Norm_sq {α : Type*} [Fintype α] (v : α → ℂ) :
    l2Norm v ^ 2 = ∑ x : α, ‖v x‖ ^ 2 := by
  unfold l2Norm
  exact Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

lemma ip_self_eq_l2Norm_sq {α : Type*} [Fintype α] (v : α → ℂ) :
    ip v v = ((l2Norm v ^ 2 : ℝ) : ℂ) := by
  rw [l2Norm_sq]
  unfold ip
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl (fun x _ => star_mul_self_eq_norm_sq (v x))

/-- Cauchy–Schwarz for nonnegative real vectors on a finite type. -/
lemma sum_mul_le_sqrt_mul_sqrt {α : Type*} [Fintype α] (a b : α → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) :
    ∑ x : α, a x * b x ≤ Real.sqrt (∑ x : α, a x ^ 2) * Real.sqrt (∑ x : α, b x ^ 2) := by
  have hsq : (∑ x : α, a x * b x) ^ 2 ≤ (∑ x : α, a x ^ 2) * (∑ x : α, b x ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hA : 0 ≤ ∑ x : α, a x ^ 2 := Finset.sum_nonneg (fun x _ => sq_nonneg (a x))
  have hB : 0 ≤ ∑ x : α, b x ^ 2 := Finset.sum_nonneg (fun x _ => sq_nonneg (b x))
  have hAB : 0 ≤ Real.sqrt (∑ x : α, a x ^ 2) * Real.sqrt (∑ x : α, b x ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hS : 0 ≤ ∑ x : α, a x * b x := Finset.sum_nonneg (fun x _ => mul_nonneg (ha x) (hb x))
  nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB, sq_nonneg (∑ x : α, a x * b x)]

/-- Triangle inequality for `l2Norm`. -/
lemma l2Norm_add_le {α : Type*} [Fintype α] (u v : α → ℂ) :
    l2Norm (u + v) ≤ l2Norm u + l2Norm v := by
  have h1 : l2Norm (u + v) ^ 2 ≤ (l2Norm u + l2Norm v) ^ 2 := by
    rw [l2Norm_sq]
    have hpt : ∑ x : α, ‖(u + v) x‖ ^ 2 ≤
        ∑ x : α, (‖u x‖ ^ 2 + 2 * (‖u x‖ * ‖v x‖) + ‖v x‖ ^ 2) := by
      refine Finset.sum_le_sum (fun x _ => ?_)
      have htri : ‖u x + v x‖ ≤ ‖u x‖ + ‖v x‖ := norm_add_le (u x) (v x)
      have hn : 0 ≤ ‖u x + v x‖ := norm_nonneg _
      have hnn : 0 ≤ ‖u x‖ + ‖v x‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
      change ‖u x + v x‖ ^ 2 ≤ _
      nlinarith
    have hcs : ∑ x : α, ‖u x‖ * ‖v x‖ ≤ l2Norm u * l2Norm v :=
      sum_mul_le_sqrt_mul_sqrt (fun x => ‖u x‖) (fun x => ‖v x‖)
        (fun x => norm_nonneg _) (fun x => norm_nonneg _)
    calc ∑ x : α, ‖(u + v) x‖ ^ 2
        ≤ ∑ x : α, (‖u x‖ ^ 2 + 2 * (‖u x‖ * ‖v x‖) + ‖v x‖ ^ 2) := hpt
      _ = (∑ x : α, ‖u x‖ ^ 2) + 2 * (∑ x : α, ‖u x‖ * ‖v x‖) + (∑ x : α, ‖v x‖ ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ = l2Norm u ^ 2 + 2 * (∑ x : α, ‖u x‖ * ‖v x‖) + l2Norm v ^ 2 := by
          rw [l2Norm_sq, l2Norm_sq]
      _ ≤ l2Norm u ^ 2 + 2 * (l2Norm u * l2Norm v) + l2Norm v ^ 2 := by linarith
      _ = (l2Norm u + l2Norm v) ^ 2 := by ring
  have hnn : 0 ≤ l2Norm u + l2Norm v := add_nonneg (l2Norm_nonneg u) (l2Norm_nonneg v)
  nlinarith [l2Norm_nonneg (u + v)]

/-- Unitarity of `U` implies `U^{⊗ n}` preserves the Hilbert inner product. -/
lemma ip_tensorPow_of_isUnitary {n m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : IsUnitary U) (ψ φ : (Fin n → Fin m) → ℂ) :
    ip (tensorPow U ψ) (tensorPow U φ) = ip ψ φ := by
  unfold ip tensorPow
  have hexpand :
      ∑ f : Fin n → Fin m,
        star (∑ g : Fin n → Fin m, (∏ i : Fin n, U (f i) (g i)) * ψ g) *
        (∑ h : Fin n → Fin m, (∏ i : Fin n, U (f i) (h i)) * φ h) =
      ∑ g : Fin n → Fin m, ∑ h : Fin n → Fin m,
        (star (ψ g) * φ h) *
        (∑ f : Fin n → Fin m, ∏ i : Fin n, (star (U (f i) (g i)) * U (f i) (h i))) := by
    calc ∑ f : Fin n → Fin m,
          star (∑ g : Fin n → Fin m, (∏ i : Fin n, U (f i) (g i)) * ψ g) *
          (∑ h : Fin n → Fin m, (∏ i : Fin n, U (f i) (h i)) * φ h)
        = ∑ f : Fin n → Fin m, ∑ g : Fin n → Fin m, ∑ h : Fin n → Fin m,
            (star (ψ g) * φ h) * (∏ i : Fin n, (star (U (f i) (g i)) * U (f i) (h i))) := by
          refine Finset.sum_congr rfl (fun f _ => ?_)
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun g _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun h _ => ?_)
          rw [star_mul, star_prod, Finset.prod_mul_distrib]
          ring
      _ = ∑ g : Fin n → Fin m, ∑ f : Fin n → Fin m, ∑ h : Fin n → Fin m,
            (star (ψ g) * φ h) * (∏ i : Fin n, (star (U (f i) (g i)) * U (f i) (h i))) :=
          Finset.sum_comm
      _ = ∑ g : Fin n → Fin m, ∑ h : Fin n → Fin m, ∑ f : Fin n → Fin m,
            (star (ψ g) * φ h) * (∏ i : Fin n, (star (U (f i) (g i)) * U (f i) (h i))) :=
          Finset.sum_congr rfl (fun g _ => Finset.sum_comm)
      _ = ∑ g : Fin n → Fin m, ∑ h : Fin n → Fin m,
            (star (ψ g) * φ h) *
            (∑ f : Fin n → Fin m, ∏ i : Fin n, (star (U (f i) (g i)) * U (f i) (h i))) :=
          Finset.sum_congr rfl (fun g _ => Finset.sum_congr rfl (fun h _ => (Finset.mul_sum _ _ _).symm))
  rw [hexpand]
  have hinner : ∀ g h : Fin n → Fin m,
      (∑ f : Fin n → Fin m, ∏ i : Fin n, (star (U (f i) (g i)) * U (f i) (h i))) =
      if g = h then 1 else 0 := by
    intro g h
    have hps : (∏ i : Fin n, ∑ k : Fin m, star (U k (g i)) * U k (h i)) =
        ∑ f : Fin n → Fin m, ∏ i : Fin n, (star (U (f i) (g i)) * U (f i) (h i)) :=
      Fintype.prod_sum (fun i k => star (U k (g i)) * U k (h i))
    rw [← hps]
    have hentry : ∀ i : Fin n, (∑ k : Fin m, star (U k (g i)) * U k (h i)) =
        if g i = h i then 1 else 0 := by
      intro i
      have hUij := congrFun (congrFun hU (g i)) (h i)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hUij
      exact hUij
    simp_rw [hentry]
    by_cases hgh : g = h
    · subst hgh; simp
    · rw [if_neg hgh]
      have hex : ∃ i : Fin n, g i ≠ h i := by
        by_contra hall
        push Not at hall
        exact hgh (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  simp_rw [hinner]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  simp

lemma l2Norm_tensorPow_of_isUnitary {n m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : IsUnitary U) (ψ : (Fin n → Fin m) → ℂ) :
    l2Norm (tensorPow U ψ) = l2Norm ψ := by
  have hsqC : ((l2Norm (tensorPow U ψ) ^ 2 : ℝ) : ℂ) = ((l2Norm ψ ^ 2 : ℝ) : ℂ) := by
    rw [← ip_self_eq_l2Norm_sq, ← ip_self_eq_l2Norm_sq]
    exact ip_tensorPow_of_isUnitary hU ψ ψ
  have hsq : l2Norm (tensorPow U ψ) ^ 2 = l2Norm ψ ^ 2 := by exact_mod_cast hsqC
  nlinarith [l2Norm_nonneg (tensorPow U ψ), l2Norm_nonneg ψ]

lemma l2Norm_mulVec_of_isUnitary {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : IsUnitary U) (v : Fin m → ℂ) :
    l2Norm (U.mulVec v) = l2Norm v := by
  have hsqC : ((l2Norm (U.mulVec v) ^ 2 : ℝ) : ℂ) = ((l2Norm v ^ 2 : ℝ) : ℂ) := by
    rw [← ip_self_eq_l2Norm_sq, ← ip_self_eq_l2Norm_sq]
    unfold ip
    calc ∑ i : Fin m, star ((U.mulVec v) i) * (U.mulVec v) i
        = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
            (star (v j) * v k) * (star (U i j) * U i k) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp only [Matrix.mulVec, dotProduct]
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [star_mul]; ring
      _ = ∑ j : Fin m, ∑ i : Fin m, ∑ k : Fin m,
            (star (v j) * v k) * (star (U i j) * U i k) := Finset.sum_comm
      _ = ∑ j : Fin m, ∑ k : Fin m, ∑ i : Fin m,
            (star (v j) * v k) * (star (U i j) * U i k) :=
          Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
      _ = ∑ j : Fin m, ∑ k : Fin m,
            (star (v j) * v k) * (∑ i : Fin m, star (U i j) * U i k) :=
          Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => (Finset.mul_sum _ _ _).symm))
      _ = ∑ j : Fin m, ∑ k : Fin m, (star (v j) * v k) * (if j = k then 1 else 0) := by
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
          have hUjk := congrFun (congrFun hU j) k
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hUjk
          rw [hUjk]
      _ = ∑ j : Fin m, star (v j) * v j := by
          refine Finset.sum_congr rfl (fun j _ => ?_); simp
  have hsq : l2Norm (U.mulVec v) ^ 2 = l2Norm v ^ 2 := by exact_mod_cast hsqC
  nlinarith [l2Norm_nonneg (U.mulVec v), l2Norm_nonneg v]

/-! ### Section 2: Boson Sampling Distribution & Unitary Permanent Bound -/

/-- Normalized symmetric input Fock state `|ι⟩` for an injective input configuration `ι`. -/
noncomputable def symInput {n m : ℕ} (ι : Fin n → Fin m) (g : Fin n → Fin m) : ℂ :=
  ((1 / Real.sqrt (Nat.factorial n : ℝ) : ℝ) : ℂ) *
    ∑ σ : Equiv.Perm (Fin n), if g = ι ∘ σ then (1 : ℂ) else 0

lemma tensorPow_symInput {n m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)
    (ι : Fin n → Fin m) (f : Fin n → Fin m) :
    tensorPow U (symInput ι) f =
      ((1 / Real.sqrt (Nat.factorial n : ℝ) : ℝ) : ℂ) * perm (Matrix.submatrix U f ι) := by
  unfold tensorPow symInput perm
  calc ∑ g : Fin n → Fin m,
        (∏ i : Fin n, U (f i) (g i)) *
        (((1 / Real.sqrt (Nat.factorial n : ℝ) : ℝ) : ℂ) *
          ∑ σ : Equiv.Perm (Fin n), if g = ι ∘ σ then (1 : ℂ) else 0)
      = ((1 / Real.sqrt (Nat.factorial n : ℝ) : ℝ) : ℂ) *
        ∑ g : Fin n → Fin m, ∑ σ : Equiv.Perm (Fin n),
          (∏ i : Fin n, U (f i) (g i)) * (if g = ι ∘ σ then (1 : ℂ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun g _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun σ _ => by ring)
    _ = ((1 / Real.sqrt (Nat.factorial n : ℝ) : ℝ) : ℂ) *
        ∑ σ : Equiv.Perm (Fin n), ∑ g : Fin n → Fin m,
          (∏ i : Fin n, U (f i) (g i)) * (if g = ι ∘ σ then (1 : ℂ) else 0) := by
        rw [Finset.sum_comm]
    _ = ((1 / Real.sqrt (Nat.factorial n : ℝ) : ℝ) : ℂ) *
        ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (Matrix.submatrix U f ι) i (σ i) := by
        congr 1
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        simp [Matrix.submatrix]

lemma norm_sq_tensorPow_symInput {n m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)
    (ι : Fin n → Fin m) (f : Fin n → Fin m) :
    ‖tensorPow U (symInput ι) f‖ ^ 2 = bosonProb U ι f := by
  rw [tensorPow_symInput, norm_mul, mul_pow, Complex.norm_real]
  have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  have hsqrt_pos : 0 < Real.sqrt (Nat.factorial n : ℝ) := Real.sqrt_pos.mpr hfact_pos
  rw [Real.norm_of_nonneg (by positivity), one_div, inv_pow, Real.sq_sqrt (le_of_lt hfact_pos)]
  unfold bosonProb
  ring

lemma l2Norm_symInput_eq_one {n m : ℕ} {ι : Fin n → Fin m} (hι : Function.Injective ι) :
    l2Norm (symInput ι) = 1 := by
  have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  have hsum : ∑ g : Fin n → Fin m, ‖symInput ι g‖ ^ 2 = 1 := by
    have hpt : ∀ g : Fin n → Fin m,
        ‖symInput ι g‖ ^ 2 =
        (1 / (Nat.factorial n : ℝ)) *
          ∑ σ : Equiv.Perm (Fin n), if g = ι ∘ σ then (1 : ℝ) else 0 := by
      intro g
      unfold symInput
      rw [norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), one_div, inv_pow,
        Real.sq_sqrt (le_of_lt hfact_pos), one_div]
      congr 1
      by_cases hex : ∃ σ₀ : Equiv.Perm (Fin n), g = ι ∘ σ₀
      · obtain ⟨σ₀, rfl⟩ := hex
        have huniq : ∀ σ : Equiv.Perm (Fin n), ι ∘ σ₀ = ι ∘ σ ↔ σ = σ₀ := by
          intro σ
          constructor
          · intro h
            apply Equiv.ext
            intro i
            exact hι (congrFun h i).symm
          · rintro rfl; rfl
        have h1 : (∑ σ : Equiv.Perm (Fin n), if ι ∘ σ₀ = ι ∘ σ then (1 : ℂ) else 0) = 1 := by
          simp [huniq]
        have h2 : (∑ σ : Equiv.Perm (Fin n), if ι ∘ σ₀ = ι ∘ σ then (1 : ℝ) else 0) = 1 := by
          simp [huniq]
        rw [h1, h2]; simp
      · have hnone : ∀ σ : Equiv.Perm (Fin n), g ≠ ι ∘ σ := fun σ h => hex ⟨σ, h⟩
        have h1 : (∑ σ : Equiv.Perm (Fin n), if g = ι ∘ σ then (1 : ℂ) else 0) = 0 := by
          simp [hnone]
        have h2 : (∑ σ : Equiv.Perm (Fin n), if g = ι ∘ σ then (1 : ℝ) else 0) = 0 := by
          simp [hnone]
        rw [h1, h2]; simp
    simp_rw [hpt]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hcard : ∑ σ : Equiv.Perm (Fin n), ∑ g : Fin n → Fin m,
        (if g = ι ∘ σ then (1 : ℝ) else 0) = (Nat.factorial n : ℝ) := by
      simp [Fintype.card_perm]
    rw [hcard]
    field_simp
  unfold l2Norm
  rw [hsum, Real.sqrt_one]

/-- Part 1a: `bosonProb U ι` is a valid probability distribution for any unitary `U`
and injective input `ι`. -/
theorem bosonProb_is_prob {n m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ) (ι : Fin n → Fin m)
    (hU : IsUnitary U) (hι : Function.Injective ι) :
    (∀ f, 0 ≤ bosonProb U ι f) ∧ ∑ f : Fin n → Fin m, bosonProb U ι f = 1 := by
  constructor
  · intro f
    unfold bosonProb
    exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  · simp_rw [← norm_sq_tensorPow_symInput U ι]
    rw [← l2Norm_sq, l2Norm_tensorPow_of_isUnitary hU, l2Norm_symInput_eq_one hι]
    norm_num

/-- Row permutation invariance of the permanent. -/
lemma perm_submatrix_perm_left {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (τ : Equiv.Perm (Fin n)) :
    perm (Matrix.submatrix U τ id) = perm U := by
  unfold perm
  simp only [Matrix.submatrix_apply, id_eq]
  rw [← Equiv.sum_comp (Equiv.mulRight τ) (fun σ => ∏ i : Fin n, U (τ i) (σ i))]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  exact (Equiv.prod_comp τ (fun i => U i (σ i))).trans (by
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rfl) |>.symm.trans (by
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp [Equiv.Perm.mul_apply]) |>.symm

/-- Part 1b: Every `n × n` unitary matrix satisfies `‖perm U‖ ≤ 1`. -/
theorem norm_perm_le_one {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : IsUnitary U) :
    ‖perm U‖ ≤ 1 := by
  have hprob := bosonProb_is_prob U id hU Function.injective_id
  have hsub : (Finset.univ.image (fun τ : Equiv.Perm (Fin n) => (τ : Fin n → Fin n))).sum
      (bosonProb U id) ≤ ∑ f : Fin n → Fin n, bosonProb U id f :=
    Finset.sum_le_univ_sum_of_nonneg hprob.1
  have hinj : Function.Injective (fun τ : Equiv.Perm (Fin n) => (τ : Fin n → Fin n)) :=
    fun _ _ h => Equiv.ext (congrFun h)
  rw [Finset.sum_image (fun _ _ _ _ h => hinj h), hprob.2] at hsub
  have hconst : ∀ τ : Equiv.Perm (Fin n),
      bosonProb U id (τ : Fin n → Fin n) = ‖perm U‖ ^ 2 / (Nat.factorial n : ℝ) := by
    intro τ
    unfold bosonProb
    rw [perm_submatrix_perm_left]
  simp_rw [hconst] at hsub
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hsub
  have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hsq : ‖perm U‖ ^ 2 ≤ 1 := by
    have : (Nat.factorial n : ℝ) * (‖perm U‖ ^ 2 / (Nat.factorial n : ℝ)) = ‖perm U‖ ^ 2 := by
      field_simp
    linarith
  nlinarith [norm_nonneg (perm U)]

/-! ### Section 3: Gate-Noise Total-Variation Sensitivity (`TVD ≤ n * ε`) -/

/-- Quantum-to-TVD inequality: for unit vectors `ψ, φ`, the TVD of their Born distributions
is bounded by `l2Norm (ψ - φ)`. -/
lemma tvDist_born_le_l2Norm_sub {α : Type*} [Fintype α] (ψ φ : α → ℂ)
    (hψ : l2Norm ψ = 1) (hφ : l2Norm φ = 1) :
    tvDist (fun x => ‖ψ x‖ ^ 2) (fun x => ‖φ x‖ ^ 2) ≤ l2Norm (ψ - φ) := by
  unfold tvDist
  have hpt : ∀ x : α, |‖ψ x‖ ^ 2 - ‖φ x‖ ^ 2| ≤ ‖(ψ - φ) x‖ * (‖ψ x‖ + ‖φ x‖) := by
    intro x
    have hdiff : ‖ψ x‖ ^ 2 - ‖φ x‖ ^ 2 = (‖ψ x‖ - ‖φ x‖) * (‖ψ x‖ + ‖φ x‖) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le (ψ x) (φ x))
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsum1 : ∑ x : α, |‖ψ x‖ ^ 2 - ‖φ x‖ ^ 2| ≤
      ∑ x : α, ‖(ψ - φ) x‖ * (‖ψ x‖ + ‖φ x‖) := Finset.sum_le_sum (fun x _ => hpt x)
  have hcs : ∑ x : α, ‖(ψ - φ) x‖ * (‖ψ x‖ + ‖φ x‖) ≤
      l2Norm (ψ - φ) * Real.sqrt (∑ x : α, (‖ψ x‖ + ‖φ x‖) ^ 2) :=
    sum_mul_le_sqrt_mul_sqrt (fun x => ‖(ψ - φ) x‖) (fun x => ‖ψ x‖ + ‖φ x‖)
      (fun x => norm_nonneg _) (fun x => add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hnorm2 : ∑ x : α, (‖ψ x‖ + ‖φ x‖) ^ 2 ≤ 4 := by
    calc ∑ x : α, (‖ψ x‖ + ‖φ x‖) ^ 2
        ≤ ∑ x : α, (2 * ‖ψ x‖ ^ 2 + 2 * ‖φ x‖ ^ 2) :=
          Finset.sum_le_sum (fun x _ => by nlinarith [sq_nonneg (‖ψ x‖ - ‖φ x‖)])
      _ = 2 * (∑ x : α, ‖ψ x‖ ^ 2) + 2 * (∑ x : α, ‖φ x‖ ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ = 2 * l2Norm ψ ^ 2 + 2 * l2Norm φ ^ 2 := by rw [l2Norm_sq, l2Norm_sq]
      _ = 4 := by rw [hψ, hφ]; norm_num
  have hsqrt2 : Real.sqrt (∑ x : α, (‖ψ x‖ + ‖φ x‖) ^ 2) ≤ 2 := by
    have : Real.sqrt (∑ x : α, (‖ψ x‖ + ‖φ x‖) ^ 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hnorm2
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hfinal : ∑ x : α, |‖ψ x‖ ^ 2 - ‖φ x‖ ^ 2| ≤ 2 * l2Norm (ψ - φ) := by
    calc ∑ x : α, |‖ψ x‖ ^ 2 - ‖φ x‖ ^ 2|
        ≤ l2Norm (ψ - φ) * Real.sqrt (∑ x : α, (‖ψ x‖ + ‖φ x‖) ^ 2) := le_trans hsum1 hcs
      _ ≤ l2Norm (ψ - φ) * 2 := mul_le_mul_of_nonneg_left hsqrt2 (l2Norm_nonneg _)
      _ = 2 * l2Norm (ψ - φ) := mul_comm _ _
  linarith

/-- Equivalence splitting `Fin (n + 1) → Fin m` into head `Fin m` and tail `Fin n → Fin m`. -/
def headTailEquiv (n m : ℕ) : (Fin (n + 1) → Fin m) ≃ Fin m × (Fin n → Fin m) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    ext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  right_inv p := by
    ext
    · rfl
    · rfl

lemma sum_headTail {n m : ℕ} {β : Type*} [AddCommMonoid β] (F : (Fin (n + 1) → Fin m) → β) :
    ∑ f : Fin (n + 1) → Fin m, F f =
      ∑ a : Fin m, ∑ f' : Fin n → Fin m, F (Fin.cons a f') := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp (headTailEquiv n m).symm F).symm

/-- `tensorPow` on `n + 1` photons factors into head matrix action and tail `tensorPow`. -/
lemma tensorPow_succ {n m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)
    (ψ : (Fin (n + 1) → Fin m) → ℂ) (a : Fin m) (f' : Fin n → Fin m) :
    tensorPow U ψ (Fin.cons a f') =
      ∑ b : Fin m, U a b * tensorPow U (fun g' => ψ (Fin.cons b g')) f' := by
  unfold tensorPow
  rw [sum_headTail]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun g' _ => ?_)
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

/-- Applying a matrix `A` with `‖A‖_{2→2} ≤ c` on the head mode of `(Fin (n+1) → Fin m) → ℂ`
scales the global `ℓ²` norm by at most `c`. -/
lemma l2Norm_headAction_le {n m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} {c : ℝ}
    (hc : 0 ≤ c) (hA : OpNormLe A c) (φ : (Fin (n + 1) → Fin m) → ℂ) :
    l2Norm (fun (f : Fin (n + 1) → Fin m) =>
      (A.mulVec (fun b => φ (Fin.cons b (fun i => f i.succ)))) (f 0)) ≤
      c * l2Norm φ := by
  let ψ : (Fin (n + 1) → Fin m) → ℂ :=
    fun f => (A.mulVec (fun b => φ (Fin.cons b (fun i => f i.succ)))) (f 0)
  change l2Norm ψ ≤ c * l2Norm φ
  have hfiber : ∀ f' : Fin n → Fin m,
      ∑ a : Fin m, ‖(A.mulVec (fun b => φ (Fin.cons b f'))) a‖ ^ 2 ≤
        c ^ 2 * ∑ b : Fin m, ‖φ (Fin.cons b f')‖ ^ 2 := by
    intro f'
    have h1 := hA (fun b => φ (Fin.cons b f'))
    have hnn1 : 0 ≤ l2Norm (A.mulVec (fun b => φ (Fin.cons b f'))) := l2Norm_nonneg _
    have hnn2 : 0 ≤ c * l2Norm (fun b => φ (Fin.cons b f')) := mul_nonneg hc (l2Norm_nonneg _)
    have hsq1 : l2Norm (A.mulVec (fun b => φ (Fin.cons b f'))) ^ 2 ≤
        (c * l2Norm (fun b => φ (Fin.cons b f'))) ^ 2 := by nlinarith
    rw [l2Norm_sq, mul_pow, l2Norm_sq] at hsq1
    exact hsq1
  have hpsi_eval : ∀ (a : Fin m) (f' : Fin n → Fin m),
      ψ (Fin.cons a f') = (A.mulVec (fun b => φ (Fin.cons b f'))) a := by
    intro a f'
    have htail : (fun i : Fin n => (Fin.cons a f' : Fin (n + 1) → Fin m) i.succ) = f' :=
      funext (fun i => by simp)
    simp only [ψ, htail, Fin.cons_zero]
  have hsq : l2Norm ψ ^ 2 ≤ (c * l2Norm φ) ^ 2 := by
    rw [l2Norm_sq, sum_headTail]
    simp_rw [hpsi_eval]
    rw [Finset.sum_comm]
    have hstep1 : ∑ f' : Fin n → Fin m, ∑ a : Fin m,
          ‖(A.mulVec (fun b => φ (Fin.cons b f'))) a‖ ^ 2 ≤
        ∑ f' : Fin n → Fin m, c ^ 2 * ∑ b : Fin m, ‖φ (Fin.cons b f')‖ ^ 2 :=
      Finset.sum_le_sum (fun f' _ => hfiber f')
    have hstep2 : ∑ f' : Fin n → Fin m, c ^ 2 * ∑ b : Fin m, ‖φ (Fin.cons b f')‖ ^ 2 =
        (c * l2Norm φ) ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm, ← sum_headTail (fun f => ‖φ f‖ ^ 2), ← l2Norm_sq]
      ring
    linarith
  nlinarith [l2Norm_nonneg ψ, mul_nonneg hc (l2Norm_nonneg φ)]

/-- Telescoping `ℓ²` perturbation bound for `n`-photon tensor powers:
`‖(U^{⊗ n} - V^{⊗ n}) ψ‖₂ ≤ n * ε * ‖ψ‖₂`. -/
theorem l2Norm_tensorPow_sub_le {m : ℕ} {U V : Matrix (Fin m) (Fin m) ℂ} {ε : ℝ}
    (hU : IsUnitary U) (hV : IsUnitary V) (hε : 0 ≤ ε) (hUV : OpNormLe (U - V) ε) :
    ∀ (n : ℕ) (ψ : (Fin n → Fin m) → ℂ),
      l2Norm (tensorPow U ψ - tensorPow V ψ) ≤ (n : ℝ) * ε * l2Norm ψ
  | 0, ψ => by
      have h0 : tensorPow U ψ - tensorPow V ψ = 0 := by
        ext f; simp [tensorPow]
      rw [h0]
      simp [l2Norm]
  | n + 1, ψ => by
      let φU : (Fin (n + 1) → Fin m) → ℂ :=
        fun f => tensorPow U (fun g' => ψ (Fin.cons (f 0) g')) (fun i => f i.succ)
      let φV : (Fin (n + 1) → Fin m) → ℂ :=
        fun f => tensorPow V (fun g' => ψ (Fin.cons (f 0) g')) (fun i => f i.succ)
      let term1 : (Fin (n + 1) → Fin m) → ℂ :=
        fun f => ((U - V).mulVec (fun b => φU (Fin.cons b (fun i => f i.succ)))) (f 0)
      let term2 : (Fin (n + 1) → Fin m) → ℂ :=
        fun f => (V.mulVec (fun b => (φU - φV) (Fin.cons b (fun i => f i.succ)))) (f 0)
      have hsplit : tensorPow U ψ - tensorPow V ψ = term1 + term2 := by
        ext f
        have hf : f = Fin.cons (f 0) (fun i => f i.succ) := (headTailEquiv n m).left_inv f |>.symm
        conv_lhs => rw [hf]
        simp only [Pi.sub_apply, Pi.add_apply, term1, term2, φU, φV]
        rw [tensorPow_succ U ψ, tensorPow_succ V ψ]
        simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Fin.cons_zero, Fin.cons_succ]
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun b _ => by ring)
      have hφU_norm : l2Norm φU = l2Norm ψ := by
        have hsq : l2Norm φU ^ 2 = l2Norm ψ ^ 2 := by
          rw [l2Norm_sq, l2Norm_sq, sum_headTail, sum_headTail]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          have hb := l2Norm_tensorPow_of_isUnitary hU (fun g' => ψ (Fin.cons b g'))
          have hsqb : l2Norm (tensorPow U (fun g' => ψ (Fin.cons b g'))) ^ 2 =
              l2Norm (fun g' => ψ (Fin.cons b g')) ^ 2 := by rw [hb]
          rw [l2Norm_sq, l2Norm_sq] at hsqb
          simpa [φU] using hsqb
        nlinarith [l2Norm_nonneg φU, l2Norm_nonneg ψ]
      have hterm1 : l2Norm term1 ≤ ε * l2Norm ψ := by
        calc l2Norm term1 ≤ ε * l2Norm φU := l2Norm_headAction_le hε hUV φU
          _ = ε * l2Norm ψ := by rw [hφU_norm]
      have hV_op : OpNormLe V 1 := by
        intro v; rw [one_mul, l2Norm_mulVec_of_isUnitary hV v]
      have hφdiff : l2Norm (φU - φV) ≤ (n : ℝ) * ε * l2Norm ψ := by
        have hsq : l2Norm (φU - φV) ^ 2 ≤ ((n : ℝ) * ε * l2Norm ψ) ^ 2 := by
          rw [l2Norm_sq, sum_headTail]
          have hslice : ∀ b : Fin m,
              ∑ f' : Fin n → Fin m, ‖(φU - φV) (Fin.cons b f')‖ ^ 2 ≤
                ((n : ℝ) * ε) ^ 2 * ∑ g' : Fin n → Fin m, ‖ψ (Fin.cons b g')‖ ^ 2 := by
            intro b
            have ih := l2Norm_tensorPow_sub_le hU hV hε hUV n (fun g' => ψ (Fin.cons b g'))
            have hnn : 0 ≤ (n : ℝ) * ε * l2Norm (fun g' => ψ (Fin.cons b g')) :=
              mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hε) (l2Norm_nonneg _)
            have hsqb : l2Norm (tensorPow U (fun g' => ψ (Fin.cons b g')) -
                tensorPow V (fun g' => ψ (Fin.cons b g'))) ^ 2 ≤
                ((n : ℝ) * ε * l2Norm (fun g' => ψ (Fin.cons b g'))) ^ 2 := by
              nlinarith [l2Norm_nonneg (tensorPow U (fun g' => ψ (Fin.cons b g')) -
                tensorPow V (fun g' => ψ (Fin.cons b g')))]
            rw [l2Norm_sq, mul_pow, l2Norm_sq] at hsqb
            simpa [φU, φV] using hsqb
          calc ∑ b : Fin m, ∑ f' : Fin n → Fin m, ‖(φU - φV) (Fin.cons b f')‖ ^ 2
              ≤ ∑ b : Fin m, ((n : ℝ) * ε) ^ 2 * ∑ g' : Fin n → Fin m, ‖ψ (Fin.cons b g')‖ ^ 2 :=
                Finset.sum_le_sum (fun b _ => hslice b)
            _ = ((n : ℝ) * ε) ^ 2 * ∑ b : Fin m, ∑ g' : Fin n → Fin m, ‖ψ (Fin.cons b g')‖ ^ 2 :=
                (Finset.mul_sum _ _ _).symm
            _ = ((n : ℝ) * ε) ^ 2 * l2Norm ψ ^ 2 := by rw [l2Norm_sq, sum_headTail]
            _ = ((n : ℝ) * ε * l2Norm ψ) ^ 2 := by ring
        nlinarith [l2Norm_nonneg (φU - φV),
          mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hε) (l2Norm_nonneg ψ)]
      have hterm2 : l2Norm term2 ≤ (n : ℝ) * ε * l2Norm ψ := by
        calc l2Norm term2 ≤ 1 * l2Norm (φU - φV) := l2Norm_headAction_le zero_le_one hV_op (φU - φV)
          _ = l2Norm (φU - φV) := one_mul _
          _ ≤ (n : ℝ) * ε * l2Norm ψ := hφdiff
      rw [hsplit]
      calc l2Norm (term1 + term2)
          ≤ l2Norm term1 + l2Norm term2 := l2Norm_add_le term1 term2
        _ ≤ ε * l2Norm ψ + (n : ℝ) * ε * l2Norm ψ := add_le_add hterm1 hterm2
        _ = ((n + 1 : ℕ) : ℝ) * ε * l2Norm ψ := by push_cast; ring

/-- Part 2: Gate-noise TVD sensitivity of `n`-photon Boson Sampling. -/
theorem bosonProb_tvDist_le {n m : ℕ} (U V : Matrix (Fin m) (Fin m) ℂ) (ι : Fin n → Fin m)
    (ε : ℝ) (hU : IsUnitary U) (hV : IsUnitary V) (hι : Function.Injective ι)
    (hε : 0 ≤ ε) (hUV : OpNormLe (U - V) ε) :
    tvDist (bosonProb U ι) (bosonProb V ι) ≤ (n : ℝ) * ε := by
  have hpU : bosonProb U ι = fun f => ‖tensorPow U (symInput ι) f‖ ^ 2 :=
    funext (fun f => (norm_sq_tensorPow_symInput U ι f).symm)
  have hpV : bosonProb V ι = fun f => ‖tensorPow V (symInput ι) f‖ ^ 2 :=
    funext (fun f => (norm_sq_tensorPow_symInput V ι f).symm)
  rw [hpU, hpV]
  have h1 : l2Norm (tensorPow U (symInput ι)) = 1 := by
    rw [l2Norm_tensorPow_of_isUnitary hU, l2Norm_symInput_eq_one hι]
  have h2 : l2Norm (tensorPow V (symInput ι)) = 1 := by
    rw [l2Norm_tensorPow_of_isUnitary hV, l2Norm_symInput_eq_one hι]
  calc tvDist (fun f => ‖tensorPow U (symInput ι) f‖ ^ 2)
        (fun f => ‖tensorPow V (symInput ι) f‖ ^ 2)
      ≤ l2Norm (tensorPow U (symInput ι) - tensorPow V (symInput ι)) :=
        tvDist_born_le_l2Norm_sub _ _ h1 h2
    _ ≤ (n : ℝ) * ε * l2Norm (symInput ι) :=
        l2Norm_tensorPow_sub_le hU hV hε hUV n (symInput ι)
    _ = (n : ℝ) * ε := by rw [l2Norm_symInput_eq_one hι, mul_one]

/-! ### Section 4: TVD-to-Multiplicative-Permanent Reduction under Anti-Concentration -/

theorem tvDist_markov_and_anticonc {n m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)
    (ι : Fin n → Fin m) (q : (Fin n → Fin m) → ℝ) (α β γ : ℝ)
    (_hβ : 0 ≤ β) (_hα : 0 ≤ α) (hγ : 0 ≤ γ) :
    (((Finset.univ.filter (fun f => β ≤ |bosonProb U ι f - q f|)).card : ℝ) * β ≤
      2 * tvDist (bosonProb U ι) q) ∧
    (((Finset.univ.filter (fun f =>
      α ≤ bosonProb U ι f ∧ γ * bosonProb U ι f < |bosonProb U ι f - q f|)).card : ℝ) *
      (γ * α) ≤ 2 * tvDist (bosonProb U ι) q) := by
  have h2tv : 2 * tvDist (bosonProb U ι) q = ∑ f : Fin n → Fin m, |bosonProb U ι f - q f| := by
    unfold tvDist; ring
  rw [h2tv]
  constructor
  · let S := Finset.univ.filter (fun f => β ≤ |bosonProb U ι f - q f|)
    calc (S.card : ℝ) * β
        = ∑ _f ∈ S, β := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ S, |bosonProb U ι f - q f| := by
          refine Finset.sum_le_sum (fun f hf => ?_)
          exact (Finset.mem_filter.mp hf).2
      _ ≤ ∑ f : Fin n → Fin m, |bosonProb U ι f - q f| :=
          Finset.sum_le_univ_sum_of_nonneg (fun f => abs_nonneg _)
  · let T := Finset.univ.filter (fun f =>
      α ≤ bosonProb U ι f ∧ γ * bosonProb U ι f < |bosonProb U ι f - q f|)
    calc (T.card : ℝ) * (γ * α)
        = ∑ _f ∈ T, (γ * α) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ T, |bosonProb U ι f - q f| := by
          refine Finset.sum_le_sum (fun f hf => ?_)
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hf).2
          have h3 : γ * α ≤ γ * bosonProb U ι f := mul_le_mul_of_nonneg_left h1 hγ
          linarith
      _ ≤ ∑ f : Fin n → Fin m, |bosonProb U ι f - q f| :=
          Finset.sum_le_univ_sum_of_nonneg (fun f => abs_nonneg _)

/-! ### Section 5: Hong–Ou–Mandel Witness & TVD Separation -/

lemma inv_sqrt2_mul_self_C :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * 2 = 1 := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hsq
    norm_num at hsq
  calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * 2
      = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) := by rw [hsq]
    _ = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)) *
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)) := by ring
    _ = 1 := by rw [inv_mul_cancel₀ hne, one_mul]

lemma homBeamsplitter_isUnitary : IsUnitary homBeamsplitter := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, homBeamsplitter,
    Matrix.of_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;>
    simp only [sq, inv_sqrt2_mul_self_C]

lemma perm_hom_eval (f : Fin 2 → Fin 2) :
    perm (Matrix.submatrix homBeamsplitter f id) =
      if f 0 = f 1 then (if f 0 = 0 then (1 : ℂ) else -1) else 0 := by
  unfold perm
  have hperms : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    decide
  rw [hperms, Finset.sum_pair (by decide)]
  simp only [Matrix.submatrix_apply, id_eq, Fin.prod_univ_two, Equiv.Perm.one_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right, homBeamsplitter, Matrix.of_apply]
  generalize ha : f 0 = a
  generalize hb : f 1 = b
  fin_cases a <;> fin_cases b <;> simp <;> ring_nf <;>
    simp only [sq, inv_sqrt2_mul_self_C]

lemma bosonProb_hom_eval (f : Fin 2 → Fin 2) :
    bosonProb homBeamsplitter id f = if f 0 = f 1 then (1 / 2 : ℝ) else 0 := by
  unfold bosonProb
  rw [perm_hom_eval]
  split_ifs <;> norm_num [Nat.factorial]

theorem hom_witness :
    IsUnitary homBeamsplitter ∧
    bosonProb homBeamsplitter id ![0, 1] = 0 ∧
    bosonProb homBeamsplitter id ![1, 0] = 0 ∧
    tvDist (bosonProb homBeamsplitter id) (fun _ => (1 / 4 : ℝ)) = 1 / 2 := by
  refine ⟨homBeamsplitter_isUnitary, ?_, ?_, ?_⟩
  · rw [bosonProb_hom_eval]; simp
  · rw [bosonProb_hom_eval]; simp
  · unfold tvDist
    simp_rw [bosonProb_hom_eval]
    rw [sum_headTail]
    simp only [Fin.sum_univ_two, Fin.cons_zero]
    have hcons1 : ∀ (a : Fin 2) (x : Fin 1 → Fin 2),
        @Fin.cons 1 (fun _ => Fin 2) a x (1 : Fin 2) = x 0 := by
      intro a x
      have h10 : (1 : Fin 2) = Fin.succ (0 : Fin 1) := by decide
      rw [h10]
      simp
    simp_rw [hcons1]
    have h1 : ∑ f' : Fin 1 → Fin 2, |((if (0 : Fin 2) = f' 0 then (1 / 2 : ℝ) else 0) - 1 / 4)| =
        1 / 2 := by
      rw [sum_headTail]
      simp [Fin.sum_univ_two]
      norm_num
    have h2 : ∑ f' : Fin 1 → Fin 2, |((if (1 : Fin 2) = f' 0 then (1 / 2 : ℝ) else 0) - 1 / 4)| =
        1 / 2 := by
      rw [sum_headTail]
      simp [Fin.sum_univ_two]
      norm_num
    rw [h1, h2]
    norm_num

/-! ### Main Theorem -/

theorem main_proof :
    (∀ (n m : ℕ) (U : Matrix (Fin m) (Fin m) ℂ) (ι : Fin n → Fin m),
      IsUnitary U → Function.Injective ι →
      (∀ f, 0 ≤ bosonProb U ι f) ∧ ∑ f : Fin n → Fin m, bosonProb U ι f = 1) ∧
    (∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ),
      IsUnitary U → ‖perm U‖ ≤ 1) ∧
    (∀ (n m : ℕ) (U V : Matrix (Fin m) (Fin m) ℂ) (ι : Fin n → Fin m) (ε : ℝ),
      IsUnitary U → IsUnitary V → Function.Injective ι → 0 ≤ ε →
      OpNormLe (U - V) ε →
      tvDist (bosonProb U ι) (bosonProb V ι) ≤ (n : ℝ) * ε) ∧
    (∀ (n m : ℕ) (U : Matrix (Fin m) (Fin m) ℂ) (ι : Fin n → Fin m)
      (q : (Fin n → Fin m) → ℝ) (α β γ : ℝ),
      0 ≤ β → 0 ≤ α → 0 ≤ γ →
      (((Finset.univ.filter (fun f => β ≤ |bosonProb U ι f - q f|)).card : ℝ) * β ≤
        2 * tvDist (bosonProb U ι) q) ∧
      (((Finset.univ.filter (fun f =>
        α ≤ bosonProb U ι f ∧ γ * bosonProb U ι f < |bosonProb U ι f - q f|)).card : ℝ) *
        (γ * α) ≤ 2 * tvDist (bosonProb U ι) q)) ∧
    (IsUnitary homBeamsplitter ∧
      bosonProb homBeamsplitter id ![0, 1] = 0 ∧
      bosonProb homBeamsplitter id ![1, 0] = 0 ∧
      tvDist (bosonProb homBeamsplitter id) (fun _ => (1 / 4 : ℝ)) = 1 / 2) :=
  ⟨fun _ _ => bosonProb_is_prob, fun _ => norm_perm_le_one, fun _ _ => bosonProb_tvDist_le,
    fun _ _ => tvDist_markov_and_anticonc, hom_witness⟩

end OMA.S_tcs500_6933_classical_hardness_of_approximate_boson

theorem OMA.solution :
    type_of% @OMA.S_tcs500_6933_classical_hardness_of_approximate_boson.main :=
  OMA.S_tcs500_6933_classical_hardness_of_approximate_boson.main_proof
