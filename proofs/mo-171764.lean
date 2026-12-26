import OMAStatements.S_mo_171764
import Mathlib

namespace OMA_Helpers
open Matrix

lemma tr_eq {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℂ) :
    (Zᴴ * Z).trace.re = ∑ j, ∑ i, ‖Z i j‖ ^ 2 := by
  simp [Matrix.trace, Matrix.mul_apply, Complex.sq_norm, Complex.normSq_apply]

lemma tr_nonneg {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℂ) : 0 ≤ (Zᴴ * Z).trace.re := by
  rw [tr_eq]; positivity

lemma tr_zero {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℂ) (h : (Zᴴ * Z).trace.re = 0) : Z = 0 := by
  ext i j
  rw [tr_eq] at h
  simp_all [Finset.sum_eq_zero_iff_of_nonneg, Finset.sum_nonneg, sq_nonneg]

lemma tr_sq_le {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℂ) :
    ((Zᴴ * Z) ^ 2).trace.re ≤ (Zᴴ * Z).trace.re ^ 2 := by
  rw [show (Zᴴ * Z) ^ 2 = (Zᴴ * Z)ᴴ * (Zᴴ * Z) by simp [sq], tr_eq, tr_eq, sq, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
  calc _ ≤ (∑ k, ‖Z k j‖ * ‖Z k i‖) ^ 2 := by
        gcongr; rw [Matrix.mul_apply]; exact (norm_sum_le _ _).trans_eq (by simp [mul_comm])
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma tr_shift {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℂ) (t : ℝ) :
    ((Zᴴ * Z - (t : ℂ) • 1)ᴴ * (Zᴴ * Z - (t : ℂ) • 1)).trace.re =
      ((Zᴴ * Z) ^ 2).trace.re - 2 * t * (Zᴴ * Z).trace.re + n * t ^ 2 := by
  simp [sub_mul, mul_sub, sq]; ring

lemma part1 {p q : ℕ} (hq : 1 ≤ q) (Z : Matrix (Fin p) (Fin q) ℂ) (hZ : Z ≠ 0) :
        0 < (Zᴴ * Z).trace.re ∧
        -1 ≤ -((Zᴴ * Z) ^ 2).trace.re / (Zᴴ * Z).trace.re ^ 2 ∧
        -((Zᴴ * Z) ^ 2).trace.re / (Zᴴ * Z).trace.re ^ 2 ≤ -(1 : ℝ) / q ∧
        (-((Zᴴ * Z) ^ 2).trace.re / (Zᴴ * Z).trace.re ^ 2 = -(1 : ℝ) / q ↔
          ∃ c : ℝ, 0 < c ∧ Zᴴ * Z = (c : ℂ) • 1) := by
  have hpos : 0 < (Zᴴ * Z).trace.re :=
    lt_of_le_of_ne (tr_nonneg Z) fun h => hZ (tr_zero Z h.symm)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hle := tr_sq_le Z
  have hn := tr_nonneg (Zᴴ * Z - (((Zᴴ * Z).trace.re / q : ℝ) : ℂ) • 1)
  have hz := tr_zero (Zᴴ * Z - (((Zᴴ * Z).trace.re / q : ℝ) : ℂ) • 1)
  rw [tr_shift] at hn hz
  set T := (Zᴴ * Z).trace.re with hT
  set S := ((Zᴴ * Z) ^ 2).trace.re with hS
  have e : S - 2 * (T / q) * T + q * (T / q) ^ 2 = S + -1 / q * T ^ 2 := by field_simp; ring
  rw [e] at hn hz
  have hT2 : 0 < T ^ 2 := by positivity
  refine ⟨hpos, ?_, ?_, fun h => ⟨T / q, by positivity, sub_eq_zero.1 (hz ?_)⟩, ?_⟩
  · rw [le_div_iff₀ hT2]; linarith
  · rw [div_le_iff₀ hT2]; linarith
  · rw [div_eq_iff hT2.ne'] at h; linarith
  · rintro ⟨c, hc, h⟩
    rw [hS, hT, h]
    simp [smul_pow, ← Complex.ofReal_pow]
    field_simp

lemma fwd {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℂ) (hli : LinearIndependent ℂ ![A, B])
    (h : ∀ x y : ℂ, x • A + y • B ≠ 0 →
      ∃ c : ℝ, 0 < c ∧ (x • A + y • B)ᴴ * (x • A + y • B) = (c : ℂ) • 1) : 2 * q ≤ p := by
  rw [LinearIndependent.pair_iff] at hli
  have h' x y := h x y ∘ mt (hli x y)
  obtain ⟨a, ha, hA⟩ := h' 1 0 (by simp)
  obtain ⟨b, -, hB⟩ := h' 0 1 (by simp)
  obtain ⟨c, -, hC⟩ := h' 1 1 (by simp)
  obtain ⟨d, -, hD⟩ := h' 1 Complex.I (by simp)
  simp only [one_smul, zero_smul, add_zero, zero_add] at hA hB
  simp only [one_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul,
    Matrix.mul_add, hA, hB, Matrix.smul_mul, Matrix.mul_smul, Complex.star_def, Complex.conj_I,
    smul_smul] at hC hD
  obtain ⟨s, hs⟩ : ∃ s : ℂ, Aᴴ * B = s • 1 := by
    refine ⟨((c - a - b) - Complex.I * (d - a - b)) / 2, ?_⟩
    ext i j
    have h1 := congrFun₂ hC i j
    have h2 := congrFun₂ hD i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination (1 / 2) * h1 - (Complex.I / 2) * h2 +
      (((Aᴴ * B) i j - (Bᴴ * A) i j) / 2 - Complex.I * b * (1 : Matrix (Fin q) (Fin q) ℂ) i j / 2) * Complex.I_sq
  obtain ⟨e, he, hE⟩ := h' (-(s / a)) 1 (by simp)
  set C := -(s / a) • A + (1 : ℂ) • B with hCdef
  have hAC : Aᴴ * C = 0 := by simp [hCdef, Matrix.mul_add, hA, hs, smul_smul, ha.ne', -Complex.coe_smul]
  have hCA : Cᴴ * A = 0 := by simpa using congrArg conjTranspose hAC
  have := (Matrix.rank_mul_le_right (fromRows (a⁻¹ • Aᴴ) (e⁻¹ • Cᴴ))
    (fromCols A C)).trans (Matrix.rank_le_card_height _)
  simp [hA, hE, hAC, hCA, ha.ne', he.ne'] at this
  omega

lemma bwd {p q : ℕ} (hq : 1 ≤ q) (hpq : 2 * q ≤ p) :
    ∃ A B : Matrix (Fin p) (Fin q) ℂ, LinearIndependent ℂ ![A, B] ∧
      ∀ x y : ℂ, x • A + y • B ≠ 0 →
      ∃ c : ℝ, 0 < c ∧ (x • A + y • B)ᴴ * (x • A + y • B) = (c : ℂ) • 1 := by
  let f : Fin q → Fin p := fun j => ⟨j, by omega⟩
  let g : Fin q → Fin p := fun j => ⟨q + j, by omega⟩
  have hfg : ∀ i j, f i ≠ g j := by intro i j; simp [f, g, Fin.ext_iff]; omega
  obtain ⟨M, hM⟩ : ∃ M : (Fin q → Fin p) → Matrix (Fin p) (Fin q) ℂ,
    ∀ u, M u = of fun i j => if i = u j then 1 else 0 := ⟨_, fun _ => rfl⟩
  have mk : ∀ u v i j, ((M u)ᴴ * M v) i j = if u i = v j then 1 else 0 := by
    intro u v i j
    rw [hM, hM, Matrix.mul_apply, Finset.sum_eq_single (u i)] <;> simp +contextual
  have hAA : (M f)ᴴ * M f = 1 := by ext; simp [mk, f, Matrix.one_apply, Fin.ext_iff]
  have hBB : (M g)ᴴ * M g = 1 := by ext; simp [mk, g, Matrix.one_apply, Fin.ext_iff]
  have hAB : (M f)ᴴ * M g = 0 := by ext; simp [mk, hfg]
  have hBA : (M g)ᴴ * M f = 0 := by ext; simp [mk, (hfg _ _).symm]
  have key : ∀ x y : ℂ, (x • M f + y • M g)ᴴ * (x • M f + y • M g) =
      ((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ) • 1 := fun x y => by
    simp [Matrix.add_mul, Matrix.mul_add, hAA, hBB, hAB, hBA, smul_smul, ← add_smul,
      Complex.mul_conj']
  refine ⟨M f, M g, LinearIndependent.pair_iff.2 fun x y h => ?_, fun x y h => ⟨_, ?_, key x y⟩⟩
  · have h1 := congrFun₂ h (f ⟨0, hq⟩) ⟨0, hq⟩
    have h2 := congrFun₂ h (g ⟨0, hq⟩) ⟨0, hq⟩
    simp [hM, hfg, (hfg _ _).symm] at h1 h2
    exact ⟨h1, h2⟩
  · by_cases hx : x = 0
    · have := norm_pos_iff.2 fun hy : y = 0 => h (by simp [hx, hy])
      positivity
    · have := norm_pos_iff.2 hx
      positivity

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_171764.main := by
  intro p q hq _
  refine ⟨OMA_Helpers.part1 hq, fun ⟨A, B, hli, h⟩ => OMA_Helpers.fwd A B hli fun x y hxy =>
    (OMA_Helpers.part1 hq _ hxy).2.2.2.1 (h _ (Submodule.mem_span_pair.2 ⟨x, y, rfl⟩) hxy),
    fun hpq => ?_⟩
  obtain ⟨A, B, hli, h⟩ := OMA_Helpers.bwd hq hpq
  refine ⟨A, B, hli, fun Z hZ hZ0 => ?_⟩
  obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.1 hZ
  exact (OMA_Helpers.part1 hq _ hZ0).2.2.2.2 (h x y hZ0)
