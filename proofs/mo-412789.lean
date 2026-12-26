import OMAStatements.S_mo_412789
import Mathlib

namespace OMA.P_mo_412789

open OMA.S_mo_412789

lemma conjInv_mul {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℂ) :
    conjInv (X * Y) = conjInv X * conjInv Y := by
  apply Matrix.ext; intro i j
  simp [conjInv, Matrix.mul_apply, map_sum, map_mul]

lemma conjInv_sub {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℂ) :
    conjInv (X - Y) = conjInv X - conjInv Y := by
  apply Matrix.ext; intro i j; simp [conjInv]

lemma conjInv_add {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℂ) :
    conjInv (X + Y) = conjInv X + conjInv Y := by
  apply Matrix.ext; intro i j; simp [conjInv]

lemma conjInv_neg {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) :
    conjInv (-X) = -conjInv X := by
  apply Matrix.ext; intro i j; simp [conjInv]

lemma conjInv_smul {m : ℕ} (c : ℂ) (X : Matrix (Fin m) (Fin m) ℂ) :
    conjInv (c • X) = star c • conjInv X := by
  apply Matrix.ext; intro i j; simp [conjInv, mul_comm]

lemma conjInv_conjTranspose {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) :
    (conjInv X).conjTranspose = conjInv X.conjTranspose := by
  apply Matrix.ext; intro i j; simp [conjInv, Matrix.conjTranspose_apply]

lemma blockJ_sq (p q : ℕ) : blockJ p q * blockJ p q = 1 := by
  simp [blockJ, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

lemma blockJ_h (p q : ℕ) : (blockJ p q).conjTranspose = blockJ p q := by
  simp [blockJ, Matrix.fromBlocks_conjTranspose]

end OMA.P_mo_412789

open OMA.P_mo_412789 OMA.S_mo_412789 in
theorem OMA.solution : type_of% @OMA.S_mo_412789.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p q
    by_cases h1 : p = 0
    · subst h1; simp
    · by_cases h2 : q = 0
      · subst h2; simp
      · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero h1
        have hq1 : 1 ≤ q := Nat.pos_of_ne_zero h2
        have hp : 1 ≤ p ^ 2 := by nlinarith
        have hq : 1 ≤ q ^ 2 := by nlinarith
        have hpq : 1 ≤ (p + q) ^ 2 := by nlinarith
        zify [hpq, show 1 ≤ p ^ 2 + q ^ 2 by omega,
          show p ^ 2 + q ^ 2 - 1 ≤ (p + q) ^ 2 - 1 by
            zify [hpq, show 1 ≤ p ^ 2 + q ^ 2 by omega]; nlinarith]; ring
  · intro m hm
    refine ⟨?_, ?_, ?_, by omega⟩
    · rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(k + k - 1) * (k + 1), by
          rw [show k + k + 2 = 2 * (k + 1) by omega]; ring⟩
      · exact ⟨k * (2 * k + 3), by zify [show 1 ≤ 2 * k + 1 by omega]; ring⟩
    · have h1 : 1 ≤ m ^ 2 := by nlinarith
      have h2 : m * (m - 1) ≤ 2 * (m ^ 2 - 1) := by zify [hm, h1]; nlinarith
      zify [hm, h1, h2]; ring
    · have h1 : 1 ≤ 4 * m ^ 2 := by nlinarith
      have h2 : m * (2 * m + 1) ≤ 4 * m ^ 2 - 1 := by zify [hm, h1]; nlinarith
      zify [hm, h1, h2]; ring
  · intro m X Y
    have hinv : ∀ Z : Matrix (Fin m) (Fin m) ℂ, conjInv (conjInv Z) = Z := fun Z => by
      apply Matrix.ext; intro i j; simp [conjInv]
    have hlbr : ∀ A B : Matrix (Fin m) (Fin m) ℂ, conjInv (lbr A B) = lbr (conjInv A) (conjInv B) :=
      fun A B => by simp only [lbr, conjInv_sub, conjInv_mul]
    have hpres : ∀ Z : Matrix (Fin m) (Fin m) ℂ, inSU m Z → inSU m (conjInv Z) := by
      rintro Z ⟨hH, htr⟩
      refine ⟨by rw [conjInv_conjTranspose, hH, conjInv_neg], ?_⟩
      simp only [Matrix.trace, Matrix.diag, conjInv, Matrix.of_apply, ← map_sum] at htr ⊢
      have : (∑ i : Fin m, (starRingEnd ℂ) (Z i i)) = star (∑ i : Fin m, Z i i) := by
        simp [Complex.star_def, map_sum]
      simpa [Complex.star_def, htr] using this
    have hsu_lbr : inSU m X → inSU m Y → inSU m (lbr X Y) := by
      rintro ⟨hXH, hXtr⟩ ⟨hYH, hYtr⟩
      refine ⟨?_, by simp [lbr, Matrix.trace_mul_comm X Y]⟩
      simp only [lbr, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hXH, hYH,
        neg_mul, mul_neg, neg_neg]; abel
    refine ⟨hinv X, hlbr X Y, hpres X, hsu_lbr, ?_, ?_, ?_, ?_⟩
    · intro hX
      let K : Matrix (Fin m) (Fin m) ℂ := (1 / 2 : ℂ) • (X + conjInv X)
      let P : Matrix (Fin m) (Fin m) ℂ := (1 / 2 : ℂ) • (X - conjInv X)
      have hst : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
      have hXK := hpres X hX
      have hKin : inSU m K := by
        refine ⟨?_, by simp [K, hX.2, hXK.2]⟩
        simp only [K, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, hst, hX.1, hXK.1]
        rw [← neg_add, smul_neg]
      have hPin : inSU m P := by
        refine ⟨?_, by simp [P, hX.2, hXK.2]⟩
        simp only [P, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, hst, hX.1, hXK.1]
        rw [← neg_sub, smul_neg]; congr 2; abel
      have hKc : conjInv K = K := by
        simp only [K, conjInv_smul, hst, conjInv_add, hinv X, add_comm]
      have hPc : conjInv P = -P := by
        simp only [P, conjInv_smul, hst, conjInv_sub, hinv X, ← smul_neg]; congr 1; abel
      have hsum : X = K + P := by
        simp only [K, P, ← smul_add]
        rw [show (X + conjInv X) + (X - conjInv X) = (2 : ℂ) • X by rw [two_smul]; abel, smul_smul]
        norm_num
      refine ⟨K, P, hKin, hPin, hKc, hPc, hsum, ?_⟩
      intro K' P' hK'c hP'c hsum'
      have hc : conjInv X = K' - P' := by
        rw [hsum', conjInv_add, hK'c, hP'c, sub_eq_add_neg]
      have hKeq : K' = K := by
        have h1 : X + conjInv X = (2 : ℂ) • K' := by rw [hc, hsum', two_smul]; abel
        dsimp only [K]; rw [h1, smul_smul]; norm_num
      have hPeq : P' = P := by
        have h1 : X - conjInv X = (2 : ℂ) • P' := by rw [hc, hsum', two_smul]; abel
        dsimp only [P]; rw [h1, smul_smul]; norm_num
      exact ⟨hKeq, hPeq⟩
    · intro hX hY; rw [hlbr, hX, hY]
    · intro hX hY; rw [hlbr, hX, hY]; simp only [lbr, neg_mul, mul_neg, neg_neg]; abel
    · intro hX hY; rw [hlbr, hX, hY]; simp only [lbr, neg_mul, mul_neg, neg_neg]
  · intro p q X Y
    have hinv : ∀ Z : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ, blockInv (blockInv Z) = Z := fun Z => by
      simp only [blockInv, ← Matrix.mul_assoc, blockJ_sq, one_mul]
      rw [Matrix.mul_assoc, blockJ_sq, mul_one]
    have hmul : ∀ A B : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ,
        blockInv (A * B) = blockInv A * blockInv B := fun A B => by
      simp only [blockInv]
      calc blockJ p q * (A * B) * blockJ p q
          = blockJ p q * A * (blockJ p q * blockJ p q) * B * blockJ p q := by
              rw [blockJ_sq]; simp only [Matrix.mul_assoc, mul_one]
        _ = (blockJ p q * A * blockJ p q) * (blockJ p q * B * blockJ p q) := by
              simp only [Matrix.mul_assoc]
    have hlbr : ∀ A B : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ,
        blockInv (lbrS A B) = lbrS (blockInv A) (blockInv B) := fun A B => by
      simp only [lbrS, blockInv, mul_sub, sub_mul]
      change blockInv (A * B) - blockInv (B * A) = blockInv A * blockInv B - blockInv B * blockInv A
      rw [hmul, hmul]
    refine ⟨hinv X, hlbr X Y, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨hH, htr⟩
      refine ⟨?_, ?_⟩
      · simp only [blockInv, Matrix.conjTranspose_mul, blockJ_h, hH, neg_mul, mul_neg,
          Matrix.mul_assoc]
      · simp only [blockInv]; rw [Matrix.trace_mul_cycle, blockJ_sq, one_mul, htr]
    · intro hX hY; rw [hlbr, hX, hY]
    · intro hX hY; rw [hlbr, hX, hY]; simp only [lbrS, neg_mul, mul_neg, neg_neg]; abel
    · intro hX hY; rw [hlbr, hX, hY]; simp [lbrS]
    · intro h1 h2
      have h0 : X = -X := h1.symm.trans h2
      apply Matrix.ext; intro i j
      have := congrFun (congrFun h0 i) j
      simp only [Matrix.neg_apply] at this
      have h2 : (2 : ℂ) * X i j = 0 := by linear_combination this
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · intro m X Y
    have hK : ∀ A B : Matrix (Fin m) (Fin m) ℂ,
        killingMat m A B = 2 * (m : ℂ) * (A * B).trace - 2 * A.trace * B.trace := by
      intro A B
      have hterm : ∀ a b : Fin m,
          lbr A (lbr B (Matrix.single a b (1 : ℂ))) a b =
          (A * B) a a - A a a * B b b - B a a * A b b + (B * A) b b := by
        intro a b
        let E : Matrix (Fin m) (Fin m) ℂ := Matrix.single a b 1
        have hME : ∀ (M : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m),
            (M * E) i j = if j = b then M i a else 0 := fun M i j => by
          rw [Matrix.mul_apply, Finset.sum_eq_single a]
          · simp only [E, Matrix.single_apply, true_and]
            by_cases hj : j = b
            · simp [hj]
            · simp [hj, Ne.symm hj]
          · intro x _ hx; simp [E, Matrix.single_apply, hx.symm]
          · intro ha; exact (ha (Finset.mem_univ a)).elim
        have hEM : ∀ (M : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m),
            (E * M) i j = if i = a then M b j else 0 := fun M i j => by
          rw [Matrix.mul_apply, Finset.sum_eq_single b]
          · simp only [E, Matrix.single_apply, and_true]
            by_cases hi : i = a
            · simp [hi]
            · simp [hi, Ne.symm hi]
          · intro x _ hx; simp [E, Matrix.single_apply, hx.symm]
          · intro hb; exact (hb (Finset.mem_univ b)).elim
        have h1 : (A * B * E) a b = (A * B) a a := by rw [hME, if_pos rfl]
        have h2 : (A * E * B) a b = A a a * B b b := by
          rw [Matrix.mul_apply, Finset.sum_eq_single b]
          · rw [hME, if_pos rfl]
          · intro x _ hx; rw [hME, if_neg hx, zero_mul]
          · intro hb; exact (hb (Finset.mem_univ b)).elim
        have h3 : (B * E * A) a b = B a a * A b b := by
          rw [Matrix.mul_apply, Finset.sum_eq_single b]
          · rw [hME, if_pos rfl]
          · intro x _ hx; rw [hME, if_neg hx, zero_mul]
          · intro hb; exact (hb (Finset.mem_univ b)).elim
        have h4 : (E * B * A) a b = (B * A) b b := by
          rw [Matrix.mul_assoc, hEM, if_pos rfl]
        have hexp : lbr A (lbr B E) = A * B * E - A * E * B - B * E * A + E * B * A := by
          simp only [lbr, mul_sub, sub_mul, Matrix.mul_assoc]; abel
        change lbr A (lbr B E) a b = _
        rw [hexp, Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply, h1, h2, h3, h4]
      change ∑ a : Fin m, ∑ b : Fin m, lbr A (lbr B (Matrix.single a b (1 : ℂ))) a b = _
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have ht1 : (∑ a : Fin m, ∑ _b : Fin m, (A * B) a a) = (m : ℂ) * (A * B).trace := by
        simp [Matrix.trace, Matrix.diag, Finset.mul_sum]
      have ht2 : (∑ a : Fin m, ∑ b : Fin m, A a a * B b b) = A.trace * B.trace := by
        rw [Finset.sum_comm]
        simp [Matrix.trace, Matrix.diag, Finset.sum_mul, Finset.mul_sum]
      have ht3 : (∑ a : Fin m, ∑ b : Fin m, B a a * A b b) = A.trace * B.trace := by
        simp [Matrix.trace, Matrix.diag, Finset.sum_mul, Finset.mul_sum, mul_comm]
      have ht4 : (∑ _a : Fin m, ∑ b : Fin m, (B * A) b b) = (m : ℂ) * (A * B).trace := by
        change (∑ _a : Fin m, (B * A).trace) = (m : ℂ) * (A * B).trace
        rw [Matrix.trace_mul_comm B A]; simp
      rw [ht1, ht2, ht3, ht4]; ring
    refine ⟨hK X Y, fun htr => by rw [hK X Y, htr]; ring, fun ⟨hXH, hXtr⟩ => ?_⟩
    have hKxx : killingMat m X X = 2 * (m : ℂ) * (X * X).trace := by rw [hK X X, hXtr]; ring
    have htr_eq : (X * X).trace = -∑ i : Fin m, ∑ j : Fin m, ((Complex.normSq (X i j) : ℝ) : ℂ) := by
      rw [show X * X = -(X.conjTranspose * X) by rw [hXH, neg_mul, neg_neg]]
      simp only [Matrix.trace, Matrix.diag, Matrix.neg_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Finset.sum_neg_distrib]
      congr 1; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    rw [hKxx, htr_eq]
    have him : (2 * (m : ℂ) * -∑ i : Fin m, ∑ j : Fin m, ((Complex.normSq (X i j) : ℝ) : ℂ)).im = 0 := by
      rw [show 2 * (m : ℂ) * -∑ i : Fin m, ∑ j : Fin m, ((Complex.normSq (X i j) : ℝ) : ℂ) =
          ((-2 * (m : ℝ) * ∑ i : Fin m, ∑ j : Fin m, Complex.normSq (X i j) : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_im _
    have hre : (2 * (m : ℂ) * -∑ i : Fin m, ∑ j : Fin m, ((Complex.normSq (X i j) : ℝ) : ℂ)).re =
        -2 * (m : ℝ) * ∑ i : Fin m, ∑ j : Fin m, Complex.normSq (X i j) := by
      rw [show 2 * (m : ℂ) * -∑ i : Fin m, ∑ j : Fin m, ((Complex.normSq (X i j) : ℝ) : ℂ) =
          ((-2 * (m : ℝ) * ∑ i : Fin m, ∑ j : Fin m, Complex.normSq (X i j) : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_re _
    have hsum_nn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, Complex.normSq (X i j) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
    refine ⟨him, hre, by rw [hre]; nlinarith, fun hm => ?_⟩
    rw [hre]
    constructor
    · intro h0
      have hs0 : ∑ i : Fin m, ∑ j : Fin m, Complex.normSq (X i j) = 0 := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        nlinarith
      apply Matrix.ext; intro i j
      have hi : ∑ j' : Fin m, Complex.normSq (X i j') = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
          Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _).mp hs0 i (Finset.mem_univ i)
      have hj : Complex.normSq (X i j) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ => Complex.normSq_nonneg _).mp hi j (Finset.mem_univ j)
      exact Complex.normSq_eq_zero.mp hj
    · rintro rfl; simp
