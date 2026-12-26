import OMAStatements.S_mo_361588
import Mathlib

namespace OMA.P_mo_361588

open OMA.S_mo_361588

lemma dot_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ dotProduct v v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

lemma dot_eq_zero_iff {k : ℕ} (v : Fin k → ℝ) : dotProduct v v = 0 ↔ v = 0 := by
  constructor
  · intro h; funext i
    have hi : v i * v i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (v j)).mp h i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  · rintro rfl; simp [dotProduct]

def eps3Z (i j k : Fin 3) : ℤ :=
  if (i, j, k) = (0, 1, 2) ∨ (i, j, k) = (1, 2, 0) ∨ (i, j, k) = (2, 0, 1) then 1
  else if (i, j, k) = (0, 2, 1) ∨ (i, j, k) = (2, 1, 0) ∨ (i, j, k) = (1, 0, 2) then -1
  else 0

lemma eps3_eq_cast (i j k : Fin 3) : eps3 i j k = (eps3Z i j k : ℝ) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [eps3, eps3Z]

lemma eps3Z_jacobi : ∀ i j a b : Fin 3,
    (∑ k : Fin 3, (eps3Z i k a * eps3Z j b k - eps3Z j k a * eps3Z i b k)) =
      ∑ k : Fin 3, eps3Z i j k * eps3Z k b a := by
  decide

lemma eps3Z_trace_R (v : Fin 3 → ℝ) :
    (∑ a : Fin 3, ∑ b : Fin 3,
      (∑ i : Fin 3, v i * (eps3Z i b a : ℝ)) * (∑ j : Fin 3, v j * (eps3Z j a b : ℝ))) =
      -2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
  have he : ∀ i j k : Fin 3, eps3Z i j k = match i.val, j.val, k.val with
      | 0, 1, 2 | 1, 2, 0 | 2, 0, 1 => 1
      | 0, 2, 1 | 2, 1, 0 | 1, 0, 2 => -1
      | _, _, _ => 0 := fun i j k => by fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  simp only [Fin.sum_univ_three, he, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  push_cast; ring

lemma su2Fund_val (i : Fin 3) (a b : Fin 2) : su2Fund i a b =
    match i.val, a.val, b.val with
    | 0, 0, 1 | 0, 1, 0 => -Complex.I / 2
    | 1, 0, 1 => -1 / 2 | 1, 1, 0 => 1 / 2
    | 2, 0, 0 => -Complex.I / 2 | 2, 1, 1 => Complex.I / 2
    | _, _, _ => 0 := by
  fin_cases i <;> fin_cases a <;> fin_cases b <;> rfl

end OMA.P_mo_361588

open OMA.P_mo_361588 OMA.S_mo_361588 in
theorem OMA.solution : type_of% @OMA.S_mo_361588.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n m d c hc hcd
    have hdt : d.transpose * c = 0 := by
      have := congrArg Matrix.transpose hcd
      simpa [Matrix.transpose_mul, hc] using this
    have hsym : (curlDiv d c).transpose = curlDiv d c := by
      simp [curlDiv, Matrix.fromBlocks_transpose, hc]
    have hsq : curlDiv d c * curlDiv d c =
        Matrix.fromBlocks (d.transpose * d) 0 0 (d * d.transpose + c * c) := by
      simp [curlDiv, Matrix.fromBlocks_multiply, hcd, hdt]
    refine ⟨hsym, hsq, fun f α => ?_⟩
    dsimp only
    have henergy :
        dotProduct (Sum.elim f α) ((curlDiv d c * curlDiv d c).mulVec (Sum.elim f α)) =
        dotProduct (d.mulVec f) (d.mulVec f) +
        dotProduct (d.transpose.mulVec α) (d.transpose.mulVec α) +
        dotProduct (c.mulVec α) (c.mulVec α) := by
      rw [hsq]
      simp only [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        Matrix.zero_mulVec, add_zero, zero_add]
      have hsum_dot : ∀ (u1 u2 : Fin n → ℝ) (w1 w2 : Fin m → ℝ),
          dotProduct (Sum.elim u1 w1) (Sum.elim u2 w2) = dotProduct u1 u2 + dotProduct w1 w2 := by
        intro u1 u2 w1 w2; simp [dotProduct, Fintype.sum_sum_type]
      rw [hsum_dot, Matrix.add_mulVec, dotProduct_add]
      have h1 : dotProduct f ((d.transpose * d).mulVec f) = dotProduct (d.mulVec f) (d.mulVec f) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      have h2 : dotProduct α ((d * d.transpose).mulVec α) = dotProduct (d.transpose.mulVec α) (d.transpose.mulVec α) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have h3 : dotProduct α ((c * c).mulVec α) = dotProduct (c.mulVec α) (c.mulVec α) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hc]
      rw [h1, h2, h3]; ring
    have hnn : 0 ≤ dotProduct (Sum.elim f α) ((curlDiv d c * curlDiv d c).mulVec (Sum.elim f α)) := by
      rw [henergy]; linarith [dot_nonneg (d.mulVec f), dot_nonneg (d.transpose.mulVec α), dot_nonneg (c.mulVec α)]
    refine ⟨henergy, hnn, ?_⟩
    constructor
    · intro hker
      have h0 : dotProduct (Sum.elim f α) ((curlDiv d c * curlDiv d c).mulVec (Sum.elim f α)) = 0 := by
        rw [← Matrix.mulVec_mulVec, hker, Matrix.mulVec_zero, dotProduct_zero]
      rw [henergy] at h0
      have hd0 : dotProduct (d.mulVec f) (d.mulVec f) = 0 := by
        linarith [dot_nonneg (d.mulVec f), dot_nonneg (d.transpose.mulVec α), dot_nonneg (c.mulVec α)]
      have hdt0 : dotProduct (d.transpose.mulVec α) (d.transpose.mulVec α) = 0 := by
        linarith [dot_nonneg (d.mulVec f), dot_nonneg (d.transpose.mulVec α), dot_nonneg (c.mulVec α)]
      have hc0 : dotProduct (c.mulVec α) (c.mulVec α) = 0 := by
        linarith [dot_nonneg (d.mulVec f), dot_nonneg (d.transpose.mulVec α), dot_nonneg (c.mulVec α)]
      exact ⟨(dot_eq_zero_iff _).mp hd0, (dot_eq_zero_iff _).mp hdt0, (dot_eq_zero_iff _).mp hc0⟩
    · rintro ⟨hd0, hdt0, hc0⟩
      ext x; cases x <;> simp [curlDiv, Matrix.fromBlocks_mulVec, hd0, hdt0, hc0]
  · have heps : ∀ i j k : Fin 3, eps3 i j k = match i.val, j.val, k.val with
        | 0, 1, 2 | 1, 2, 0 | 2, 0, 1 => 1
        | 0, 2, 1 | 2, 1, 0 | 1, 0, 2 => -1
        | _, _, _ => 0 := fun i j k => by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [eps3]
    intro i j
    apply Matrix.ext; intro a b
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.sum_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_three]
    simp only [Matrix.smul_apply, smul_eq_mul, heps, su2Fund_val, Fin.isValue,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      (simp only [Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_zero];
       ring_nf; try simp only [Complex.I_sq]; try ring)
  · intro i j
    apply Matrix.ext; intro a b
    simp only [su2Adj, Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, eps3_eq_cast, ← Finset.sum_sub_distrib]
    have hz := congrArg (Int.cast : ℤ → ℝ) (eps3Z_jacobi i j a b)
    push_cast at hz
    exact hz
  · intro v; dsimp only
    have ht1 : ((∑ i : Fin 3, (v i : ℂ) • su2Fund i) * ∑ i : Fin 3, (v i : ℂ) • su2Fund i).trace =
        (-(1 / 2 : ℝ) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) : ℂ) := by
      let X : Matrix (Fin 2) (Fin 2) ℂ := ∑ i : Fin 3, (v i : ℂ) • su2Fund i
      have hX00 : X 0 0 = (v 2 : ℂ) * (-Complex.I / 2) := by
        simp only [X, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        simp only [su2Fund, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.tail_cons]; ring
      have hX01 : X 0 1 = (v 0 : ℂ) * (-Complex.I / 2) + (v 1 : ℂ) * (-1 / 2) := by
        simp only [X, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        simp only [su2Fund, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.tail_cons]; ring
      have hX10 : X 1 0 = (v 0 : ℂ) * (-Complex.I / 2) + (v 1 : ℂ) * (1 / 2) := by
        simp only [X, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        simp only [su2Fund, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.tail_cons]; ring
      have hX11 : X 1 1 = (v 2 : ℂ) * (Complex.I / 2) := by
        simp only [X, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        simp only [su2Fund, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.tail_cons]; ring
      change (X * X).trace = _
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
        hX00, hX01, hX10, hX11]
      ring_nf; simp [Complex.I_sq]; ring
    have ht2 : ((∑ i : Fin 3, v i • su2Adj i) * ∑ i : Fin 3, v i • su2Adj i).trace =
        -2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, su2Adj, Matrix.of_apply, eps3_eq_cast]
      convert eps3Z_trace_R v using 1
    refine ⟨ht1, ht2, ?_⟩
    rw [ht1, ht2]; push_cast; ring
  · intro x y; dsimp only
    refine ⟨by simp [ch2Fund]; norm_num, by simp [ch2Fund], by simp [ch2Fund, Nat.factorial]; ring,
      by simp [ch2Adj]; norm_num, by simp [ch2Adj], by simp [ch2Adj, Nat.factorial]; ring, ?_, ?_, ?_⟩
    · constructor
      · intro h; simp only [ch2Fund, ch2Adj, Nat.factorial, OfNat.ofNat_ne_zero, ↓reduceIte,
          add_zero, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat] at h
        have hsq : (x + y) ^ 2 = 0 := by linarith
        exact eq_zero_of_pow_eq_zero hsq
      · intro hc1; simp only [ch2Fund, ch2Adj, Nat.factorial, OfNat.ofNat_ne_zero, ↓reduceIte,
          add_zero, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat]
        have hy : y = -x := by linarith
        subst hy; ring
    · intro hc1
      have hy : y = -x := by linarith
      subst hy
      simp only [ch2Fund, ch2Adj, Nat.factorial, OfNat.ofNat_ne_zero, ↓reduceIte,
        add_zero, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat]
      constructor <;> ring
    · intro hc1 hc2 hbad
      have hy : y = -x := by linarith
      subst hy
      simp only [ch2Fund, ch2Adj, Nat.factorial, OfNat.ofNat_ne_zero, ↓reduceIte,
        add_zero, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat] at hbad hc2
      have hx2 : x ^ 2 = 0 := by linarith
      have hx0 : x = 0 := eq_zero_of_pow_eq_zero hx2
      subst hx0; exact hc2 (by ring)
