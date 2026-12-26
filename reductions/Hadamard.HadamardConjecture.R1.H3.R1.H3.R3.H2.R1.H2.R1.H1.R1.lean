import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1

-- Reduction Hadamard.HadamardConjecture.R1.H3.R1.H3.R3.H2.R1.H2.R1.H1.R1 of step Hadamard.HadamardConjecture.R1.H3.R1.H3.R3.H2.R1.H2.R1.H1
-- Credit: @oskarssarns

namespace OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H1_R1

/- # The residual Hadamard orders with k congruent to one modulo four

The finite certificates clear all remaining multiples of three below
537 and all other remaining indices below 721. Turyn multiplication,
the binary Golay seeds of lengths 2, 10 and 26, and the Cooper-Wallis
construction also give an infinite family. Only the small T and
Williamson tables needed here are included.

For the other indices we ask for partial orthogonal sign matrices.
The extension is constructive at each step. It uses two residual Gram
rows except at deficit four with disjoint supports. For deficit six
the mixed moment of two nonparallel rows controls the size of their
common support. This gives a short argument in the case needed here,
where the index is odd and not divisible by three.

The hypotheses about k ≠ 23, 29, 643 are unnecessary above the cutoffs. -/
-- Source: https://math.uni-paderborn.de/fileadmin-eim/mathematik/AG-Diskrete_Mathematik/Publications-schmidt/sequences.pdf (Theorem 5.1.1 and §5.2)
-- Source: https://thesis.caltech.edu/2899/ (Verheiden, stronger general completion theorem)
-- Related formalization via lattices
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ff9d8c375407f31a7f73bfcb738b4f2a47116d3c/proofs/Hadamard.HadamardConjecture.R1.H3.R1.H3.R2.H1.R1.H3.lean#L3540-L3618 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/370508
-- Source: https://math74.com/Hadamard/Data/T-sequences.txt
-- Source: https://math74.com/Hadamard/Data/Williamson.txt
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/355355
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/370444
-- Related list formulation of the Cooper-Wallis construction
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ff9d8c375407f31a7f73bfcb738b4f2a47116d3c/reductions/oeis-a007299.R1.H1.R1.lean#L506-L734 (via LTS Wiki)

open Matrix Finset
open scoped Matrix

/-- The remaining multiples of three require only 4k−5 sign rows. -/
def H1 : Prop :=
  ∀ k : ℕ, 537 ≤ k → k % 4 = 1 → 3 ∣ k → ¬ IsPrimePow k →
    ¬ IsPrimePow (4 * k - 1) → ¬ IsPrimePow (2 * k - 1) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ IsPrimePow (q + 2) ∧ q % 4 = 1 ∧ 4 * k = (q + 1) ^ 2) →
    (¬ ∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4 * k = q ^ t * (q + 1)) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧
      (Nat.Prime (q ^ 2 + q + 1) ∨ IsPrimePow (2 * (q ^ 2 + q + 1) + 1)) ∧ k = q ^ 2 + q + 1) →
    (¬ ∃ m : ℕ, ¬ 8 ∣ m ∧ 4 * k = 2 * (5 * 9 ^ m + 1)) →
    ¬ (∃ t w : ℕ, k = t*w ∧
      (t ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29,
        31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59,
        61, 63, 65, 67, 69, 71, 73, 75, 77, 79, 81, 83, 85, 87, 89} : Finset ℕ) ∨
        ∃ i j l : ℕ, t = 2 * (2^i * 10^j * 26^l) + 1) ∧
      w ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29,
        31, 33, 37, 39, 41, 43, 45, 49, 51, 55, 57, 61, 63, 69, 75,
        79, 85, 87, 91, 97} : Finset ℕ)) →
    ∃ A : Matrix (Fin (4 * k - 5)) (Fin (4 * k)) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧
      A * Aᵀ = ((4 * k : ℕ) : ℤ) • (1 : Matrix (Fin (4 * k - 5)) (Fin (4 * k - 5)) ℤ)

/-- The remaining indices coprime to three require only 4k−6 sign rows. -/
def H2 : Prop :=
  ∀ k : ℕ, 721 ≤ k → k % 4 = 1 → ¬ 3 ∣ k → ¬ IsPrimePow k →
    ¬ IsPrimePow (4 * k - 1) → ¬ IsPrimePow (2 * k - 1) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ IsPrimePow (q + 2) ∧ q % 4 = 1 ∧ 4 * k = (q + 1) ^ 2) →
    (¬ ∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4 * k = q ^ t * (q + 1)) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧
      (Nat.Prime (q ^ 2 + q + 1) ∨ IsPrimePow (2 * (q ^ 2 + q + 1) + 1)) ∧ k = q ^ 2 + q + 1) →
    (¬ ∃ m : ℕ, ¬ 8 ∣ m ∧ 4 * k = 2 * (5 * 9 ^ m + 1)) →
    ¬ (∃ t w : ℕ, k = t*w ∧
      (t ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29,
        31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59,
        61, 63, 65, 67, 69, 71, 73, 75, 77, 79, 81, 83, 85, 87, 89} : Finset ℕ) ∨
        ∃ i j l : ℕ, t = 2 * (2^i * 10^j * 26^l) + 1) ∧
      w ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29,
        31, 33, 37, 39, 41, 43, 45, 49, 51, 55, 57, 61, 63, 69, 75,
        79, 85, 87, 91, 97} : Finset ℕ)) →
    ∃ A : Matrix (Fin (4 * k - 6)) (Fin (4 * k)) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧
      A * Aᵀ = ((4 * k : ℕ) : ℤ) • (1 : Matrix (Fin (4 * k - 6)) (Fin (4 * k - 6)) ℤ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/431e26878ca7fa39480d0c0a6bf6598f99a9e80a/proofs/Hadamard.HadamardConjecture.variants.first_cases.lean (via LTS Wiki)
-- Credit: @koolkao for the integer constructions, correlation checks and sequence data.
-- Adapted from the four-block arrays and the masks through length 163.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/354985
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/355085
-- The two arrays share their inner product calculation here.

/-- Reindex, transpose the rows into columns, and cast the dot products to the reals. -/
theorem real_of_sign_gram {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (card : Fintype.card ι = n) (H : Matrix ι ι ℤ)
    (pm : ∀ i j, H i j = 1 ∨ H i j = -1)
    (gram : H * Hᵀ = (Fintype.card ι : ℤ) • (1 : Matrix ι ι ℤ)) :
    ∃ M, Hadamard.IsHadamard' (n := n) M := by
  let e := Fintype.equivFinOfCardEq card
  refine ⟨fun i j => (H (e.symm j) (e.symm i) : ℝ), ?_, ?_⟩
  · intro i j
    rcases pm (e.symm j) (e.symm i) with h | h <;> simp [h]
  · ext i j
    change (∑ l, (H (e.symm i) (e.symm l) : ℝ) * (H (e.symm j) (e.symm l) : ℝ)) =
      (n : Matrix (Fin n) (Fin n) ℝ) i j
    rw [← Equiv.sum_comp e]
    have hij := congrArg (fun A : Matrix ι ι ℤ => (A (e.symm i) (e.symm j) : ℝ)) gram
    by_cases h : i = j <;>
      simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.natCast_apply, card, h] using hij

/- One core suffices for both constructions. For a nonzero shift the four extra
columns contribute 4 to a pair of rows in the same block, cancelling the sum −4. -/
set_option maxHeartbeats 4200000 in
theorem four_blocks {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (border : Bool) (a b c d : G → ℤ)
    (pm : ∀ x, (a x = 1 ∨ a x = -1) ∧ (b x = 1 ∨ b x = -1) ∧
      (c x = 1 ∨ c x = -1) ∧ (d x = 1 ∨ d x = -1))
    (paf : ∀ s : G, s ≠ 0 →
      (∑ w, a w * a (w + s)) + (∑ w, b w * b (w + s)) +
      (∑ w, c w * c (w + s)) + (∑ w, d w * d (w + s)) = if border then -4 else 0)
    (sums : border = true →
      (∑ x, a x) = 0 ∧ (∑ x, b x) = 0 ∧ (∑ x, c x) = 0 ∧ (∑ x, d x) = 2) :
    ∃ M, Hadamard.IsHadamard' (n := 4 * (Fintype.card G + if border then 1 else 0)) M := by

  let corr (f g : G → ℤ) (s : G) : ℤ := ∑ w, f w * g (w + s)

  let conv (f g : G → ℤ) (t : G) : ℤ := ∑ w, f w * g (t - w)

  have sum_shift_shift (f g : G → ℤ) (u v : G) : ∑ z, f (z + u) * g (z + v) = corr f g (v - u) := by
    refine Fintype.sum_equiv (Equiv.addRight u) _ _ (fun z => ?_)
    simp only [Equiv.coe_addRight]; congr 2; abel

  have sum_rev_rev (f g : G → ℤ) (u v : G) : ∑ z, f (-z + u) * g (-z + v) = corr f g (v - u) := by
    refine Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.addRight u)) _ _ (fun z => ?_)
    simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]; congr 2; abel

  have sum_shift_rev (f g : G → ℤ) (u v : G) : ∑ z, f (z + u) * g (-z + v) = conv f g (u + v) := by
    refine Fintype.sum_equiv (Equiv.addRight u) _ _ (fun z => ?_)
    simp only [Equiv.coe_addRight]; congr 2; abel

  have sum_rev_shift (f g : G → ℤ) (u v : G) : ∑ z, f (-z + u) * g (z + v) = conv f g (u + v) := by
    refine Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.addRight u)) _ _ (fun z => ?_)
    simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]; congr 2; abel

  have corr_swap (f g : G → ℤ) (s : G) : corr g f s = corr f g (-s) := by
    unfold corr
    refine Fintype.sum_equiv (Equiv.addRight s) _ _ (fun w => ?_)
    simp only [Equiv.coe_addRight, add_neg_cancel_right]; ring

  have conv_swap (f g : G → ℤ) (t : G) : conv g f t = conv f g t := by
    unfold conv
    refine Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.addRight t)) _ _ (fun w => ?_)
    simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]
    rw [show t - (-w + t) = w by abel, show -w + t = t - w by abel]; ring

  have corr_zero {f : G → ℤ} (h : ∀ x, f x = 1 ∨ f x = -1) : corr f f 0 = Fintype.card G := by
    have : ∀ w, f w * f w = 1 := by
      intro w; rcases h w with h1 | h1 <;> simp [h1]
    simp only [corr, add_zero, this]
    simp

  have autocorr_neg (f : G → ℤ) (s : G) : corr f f (-s) = corr f f s := by
    rw [← corr_swap]

  let gsV (a b c d : G → ℤ) : Fin 4 → Fin 4 → G → G → ℤ :=
    ![![fun x z => a (z + -x), fun x z => b (-z + -x), fun x z => c (-z + -x), fun x z => d (-z + -x)],
      ![fun x z => -b (-z + -x), fun x z => a (z + -x), fun x z => -d (z + x), fun x z => c (z + x)],
      ![fun x z => -c (-z + -x), fun x z => d (z + x), fun x z => a (z + -x), fun x z => -b (z + x)],
      ![fun x z => -d (-z + -x), fun x z => -c (z + x), fun x z => b (z + x), fun x z => a (z + -x)]]

  have gsV_prod (a b c d : G → ℤ) (i j : Fin 4) (x y : G) :
      ∑ k, ∑ z, gsV a b c d i k x z * gsV a b c d j k y z =
        if i = j then corr a a (-1 • y + x) + corr b b (-1 • y + x) + corr c c (-1 • y + x) +
          corr d d (-1 • y + x) else 0 := by
    have key : ∀ f : G → ℤ, corr f f (y + -1 • x) = corr f f (-1 • y + x) := fun f => by
      rw [← autocorr_neg]; congr 1; abel
    simp only [Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp only [gsV, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, neg_mul, mul_neg,
        Finset.sum_neg_distrib, neg_neg, sum_shift_shift, sum_rev_rev, sum_shift_rev, sum_rev_shift] <;>
      (try simp only [corr_swap b a, corr_swap c a, corr_swap d a, corr_swap c b, corr_swap d b,
        corr_swap d c, conv_swap b a, conv_swap c a, conv_swap d a, conv_swap c b, conv_swap d b,
        conv_swap d c]) <;> abel_nf <;> (try simp only [key]) <;>
      (try simp only [↓reduceIte]) <;> abel
  have tot : ∀ s, corr a a s + corr b b s + corr c c s + corr d d s =
      if s = 0 then 4 * (Fintype.card G : ℤ) else (if border then -4 else 0) := by
    intro s
    split_ifs with hs hb
    · subst hs
      rw [corr_zero (fun x => (pm x).1), corr_zero (fun x => (pm x).2.1),
        corr_zero (fun x => (pm x).2.2.1), corr_zero (fun x => (pm x).2.2.2)]
      ring
    · simpa [hb] using paf s hs
    · simpa [hb] using paf s hs
  have hiff : ∀ x y : G, (-1 • y + x = 0) ↔ x = y := by
    intro x y
    constructor
    · intro h0; rw [neg_one_zsmul, neg_add_eq_sub, sub_eq_zero] at h0; exact h0
    · rintro rfl; abel
  have core_pm (i k : Fin 4) (x z : G) :
      gsV a b c d i k x z = 1 ∨ gsV a b c d i k x z = -1 := by
    obtain ⟨ha, hb, hc, hd⟩ := pm (z + -x)
    obtain ⟨ha', hb', hc', hd'⟩ := pm (-z + -x)
    obtain ⟨_, hb'', hc'', hd''⟩ := pm (z + x)
    fin_cases i <;> fin_cases k <;> simp [gsV] <;> omega
  cases border
  · let A : Matrix (Fin 4 × G) (Fin 4 × G) ℤ :=
      fun ix kz => gsV a b c d ix.1 kz.1 ix.2 kz.2
    refine real_of_sign_gram (by simp) A (fun ix kz => core_pm _ _ _ _) ?_
    ext ⟨i, x⟩ ⟨j, y⟩
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    simp only [Fintype.sum_prod_type, A,
      gsV_prod, tot, hiff, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hij : i = j <;> by_cases hxy : x = y <;> simp [hij, hxy]
  obtain ⟨sa, sb, sc, sd⟩ := sums rfl

  have sum_translate (f : G → ℤ) (u : G) : ∑ z, f (z + u) = ∑ z, f z :=
    Fintype.sum_equiv (Equiv.addRight u) _ _ (fun _ => rfl)

  have sum_reflect (f : G → ℤ) (u : G) : ∑ z, f (-z + u) = ∑ z, f z :=
    Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.addRight u)) _ _ (fun _ => rfl)

  let TL : Matrix (Fin 4) (Fin 4) ℤ := !![1, -1, 1, 1; 1, 1, -1, 1; -1, 1, 1, 1; -1, -1, -1, 1]
  let TR : Matrix (Fin 4) (Fin 4) ℤ := !![1, 1, 1, 1; -1, 1, -1, 1; -1, 1, 1, -1; -1, -1, 1, 1]
  let BL : Matrix (Fin 4) (Fin 4) ℤ := !![-1, 1, 1, -1; -1, -1, 1, 1; -1, -1, -1, -1; 1, -1, 1, -1]

  let bordered (a b c d : G → ℤ) : Matrix (Fin 4 ⊕ (Fin 4 × G)) (Fin 4 ⊕ (Fin 4 × G)) ℤ :=
      fun i j => match i, j with
      | .inl r, .inl l => TL r l
      | .inl r, .inr kz => TR r kz.1
      | .inr ix, .inl l => BL ix.1 l
      | .inr ix, .inr kz => gsV a b c d ix.1 kz.1 ix.2 kz.2
  refine real_of_sign_gram (by simp [mul_add, add_comm]) (bordered a b c d) ?_ ?_
  · rintro (r | ⟨i, x⟩) (l | ⟨k, z⟩)
    · fin_cases r <;> fin_cases l <;> simp [bordered, TL]
    · fin_cases r <;> fin_cases k <;> simp [bordered, TR]
    · fin_cases i <;> fin_cases l <;> simp [bordered, BL]
    · exact core_pm i k x z
  · have hcard : Fintype.card (Fin 4 ⊕ (Fin 4 × G)) = 4 + 4 * Fintype.card G := by
      simp [Fintype.card_sum, Fintype.card_prod]
    rw [hcard]
    ext (r | ⟨i, x⟩) (l | ⟨j, y⟩)
    · rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply]
      simp only [Fintype.sum_sum_type,
        Fintype.sum_prod_type, bordered, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fin.sum_univ_four, Matrix.smul_apply, Matrix.one_apply, Sum.inl.injEq]
      fin_cases r <;> fin_cases l <;> simp [TL, TR] <;> ring
    · rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply]
      simp only [Fintype.sum_sum_type,
        Fintype.sum_prod_type, bordered, Fin.sum_univ_four, Matrix.smul_apply, Matrix.one_apply,
        reduceCtorEq, if_false, smul_zero, ← Finset.mul_sum]
      fin_cases r <;> fin_cases j <;>
        simp only [gsV, TL, TR, BL, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
          Matrix.of_apply, Finset.sum_neg_distrib, sum_translate, sum_reflect, sa, sb, sc,
          sd] <;> norm_num
    · rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply]
      simp only [Fintype.sum_sum_type,
        Fintype.sum_prod_type, bordered, Fin.sum_univ_four, Matrix.smul_apply, Matrix.one_apply,
        reduceCtorEq, if_false, smul_zero, ← Finset.sum_mul]
      fin_cases i <;> fin_cases l <;>
        simp only [gsV, TL, TR, BL, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
          Matrix.of_apply, Finset.sum_neg_distrib, sum_translate, sum_reflect, sa, sb, sc,
          sd, neg_mul, one_mul] <;> norm_num
    · rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply]
      simp only [Fintype.sum_sum_type, bordered,
        Matrix.smul_apply, Matrix.one_apply, Sum.inr.injEq, Prod.mk.injEq]
      rw [Fintype.sum_prod_type, gsV_prod]
      rw [Fin.sum_univ_four]
      by_cases hij : i = j
      · subst hij
        simp only [if_true, true_and]
        rw [tot]
        simp only [if_true]
        by_cases hxy : x = y
        · subst hxy
          rw [if_pos ((hiff x x).mpr rfl), if_pos rfl]
          fin_cases i <;> simp [BL]
        · rw [if_neg (fun h0 => hxy ((hiff x y).mp h0)), if_neg hxy]
          fin_cases i <;> simp [BL]
      · simp only [hij, if_false, false_and, smul_zero, add_zero]
        fin_cases i <;> fin_cases j <;> simp [BL] at hij ⊢

/- A T-sequence is stored by its active index a and sign v at every
position. The four signed permutations below are left multiplication
by a quaternion. Symmetry of W makes distinct columns cancel at every
shift. This construction also works for factors with a common divisor. -/
set_option maxHeartbeats 1500000 in
theorem combine {t w : ℕ} [NeZero t] [NeZero w]
    (ht : ∃ (a : Fin t → Fin 4) (v : Fin t → ℤ),
      (∀ x, v x = 1 ∨ v x = -1) ∧
      ∀ s : Fin t, s ≠ 0 →
        (∑ x, if a x = a (x+s) then v x * v (x+s) else 0) = 0)
    (hw : ∃ W : Fin 4 → Fin w → ℤ,
      (∀ i x, W i x = 1 ∨ W i x = -1) ∧ (∀ i x, W i (-x) = W i x) ∧
      ∀ s : Fin w, s ≠ 0 → (∑ i, ∑ x, W i x * W i (x+s)) = 0) :
    ∃ M, Hadamard.IsHadamard' (n := 4 * (t * w)) M := by
  obtain ⟨a, v, sv, cancel⟩ := ht
  obtain ⟨W, sw, sym, ac⟩ := hw
  let L : Fin 4 → Fin 4 → Fin w → ℤ :=
    ![![W 0, -W 1, -W 2, -W 3],
      ![W 1, W 0, -W 3, W 2],
      ![W 2, W 3, W 0, -W 1],
      ![W 3, -W 2, W 1, W 0]]
  have cross (i j : Fin 4) (d : Fin w) :
      ∑ y, W j y * W i (y+d) = ∑ y, W i y * W j (y+d) := by
    refine Fintype.sum_equiv ((Equiv.addRight d).trans (Equiv.neg _)) _ _ (fun y => ?_)
    simp only [Equiv.trans_apply, Equiv.coe_addRight, Equiv.neg_apply,
      show ∀ y : Fin w, -(y+d) + d = -y by intro y; abel, sym]
    ring
  have prod (i j : Fin 4) (d : Fin w) :
      (∑ k, ∑ y, L k i y * L k j (y+d)) =
      if i = j then (∑ k, ∑ y, W k y * W k (y+d)) else 0 := by
    simp only [Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp only [L, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Pi.neg_apply,
        neg_mul, mul_neg, neg_neg, sum_neg_distrib, Fin.reduceEq, ↓reduceIte] <;>
      (try simp only [cross 0 1, cross 0 2, cross 0 3, cross 1 2, cross 1 3, cross 2 3]) <;> ring
  let F (i : Fin 4) (z : Fin t × Fin w) := v z.1 * L i (a z.1) z.2
  have sign (i z) : F i z = 1 ∨ F i z = -1 := by
    obtain ⟨x,y⟩ := z
    have hs (r l : Fin 4) : L r l y = 1 ∨ L r l y = -1 := by
      have h₀ := sw 0 y
      have h₁ := sw 1 y
      have h₂ := sw 2 y
      have h₃ := sw 3 y
      fin_cases r <;> fin_cases l <;> simp [L] <;> omega
    change v x * L i (a x) y = 1 ∨ v x * L i (a x) y = -1
    rcases sv x with h | h <;> rcases hs i (a x) with g | g <;> simp [h,g]
  have zero (s : Fin t × Fin w) (hs : s ≠ 0) :
      (∑ i, ∑ z, F i z * F i (z + s)) = 0 := by
    obtain ⟨u,d⟩ := s
    simp only [Fintype.sum_prod_type, Prod.mk_add_mk, F]
    rw [Finset.sum_comm]
    have aux (x : Fin t) :
        (∑ i, ∑ y, v x * L i (a x) y * (v (x+u) * L i (a (x+u)) (y+d))) =
          (if a x = a (x+u) then v x * v (x+u) else 0) *
          (∑ k, ∑ y, W k y * W k (y+d)) := by
      simp only [mul_mul_mul_comm (v x) _ (v (x+u)), ← mul_sum, prod]
      split <;> simp
    simp only [aux, ← sum_mul]
    by_cases h : u = 0
    · have hd : d ≠ 0 := fun h' => hs (Prod.ext h h')
      rw [ac d hd, mul_zero]
    · rw [cancel u h, zero_mul]
  have card : Fintype.card (Fin t × Fin w) = t * w := by simp
  rw [← card, ← Nat.add_zero (Fintype.card _)]
  refine four_blocks false (F 0) (F 1) (F 2) (F 3)
    (fun z => ⟨sign 0 z, sign 1 z, sign 2 z, sign 3 z⟩) ?_ (by simp)
  intro s hs
  simpa only [Fin.sum_univ_four, Bool.false_eq_true, if_false] using zero s hs

/- Turyn multiplication for binary Golay pairs. Test the aperiodic
correlations against an arbitrary function on the signed displacements.
Under reversal and exchange of the outer two indices their difference
stays fixed. This cancels the mixed products pointwise. -/
set_option maxHeartbeats 1400000 in
theorem golay_product {m n : ℕ}
    (hm : ∃ a b : Fin m → ℤ,
      (∀ i, (a i = 1 ∨ a i = -1) ∧ (b i = 1 ∨ b i = -1)) ∧ ∀ F : ℤ → ℤ,
      (∑ i, ∑ j, (a i * a j + b i * b j) * F ((i.val : ℤ) - j.val)) =
        2 * (m : ℤ) * F 0)
    (hn : ∃ a b : Fin n → ℤ,
      (∀ i, (a i = 1 ∨ a i = -1) ∧ (b i = 1 ∨ b i = -1)) ∧ ∀ F : ℤ → ℤ,
      (∑ i, ∑ j, (a i * a j + b i * b j) * F ((i.val : ℤ) - j.val)) =
        2 * (n : ℤ) * F 0) :
    ∃ a b : Fin (m * n) → ℤ,
      (∀ i, (a i = 1 ∨ a i = -1) ∧ (b i = 1 ∨ b i = -1)) ∧ ∀ F : ℤ → ℤ,
      (∑ i, ∑ j, (a i * a j + b i * b j) * F ((i.val : ℤ) - j.val)) =
        2 * ((m * n : ℕ) : ℤ) * F 0 := by
  obtain ⟨a, b, sa, ha⟩ := hm
  obtain ⟨c, d, sc, hc⟩ := hn
  let X (i : Fin m) (j : Fin n) := (if c j = d j then a i else b i) * c j
  let Y (i : Fin m) (j : Fin n) := (if c j = d j then -b i else a i) * c j
  let Z (i : Fin m) (j : Fin n) := Y i.rev j
  let flat (u : Fin m → Fin n → ℤ) (x : Fin (m*n)) :=
    u (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2
  have pm (i : Fin m) (j : Fin n) :
      (X i j = 1 ∨ X i j = -1) ∧ (Y i j = 1 ∨ Y i j = -1) := by
    unfold X Y
    split <;> rcases (sa i).1 with ha | ha <;> rcases (sa i).2 with hb | hb <;>
      rcases (sc j).1 with hc | hc <;> simp [ha, hb, hc]
  refine ⟨flat X, flat Z, fun x => ⟨(pm _ _).1, (pm _ _).2⟩, ?_⟩
  intro F
  let D (i k : Fin m) (j l : Fin n) :=
    F ((j.val:ℤ) - l.val + n * ((i.val:ℤ) - k.val))
  have expand (u : Fin m → Fin n → ℤ) :
      (∑ x, ∑ y, flat u x * flat u y * F ((x.val : ℤ) - y.val)) =
        ∑ i, ∑ k, ∑ j, ∑ l, u i j * u k l * D i k j l := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [sum_comm (f := fun k j => ∑ l, u i j * u k l * D i k j l)]
    apply sum_congr rfl
    intro j _
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [flat, Equiv.symm_apply_apply, finProdFinEquiv_apply_val, Nat.cast_add, Nat.cast_mul]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro l _
    unfold D
    congr 2
    ring
  have flip : (∑ i, ∑ k, ∑ j, ∑ l, Z i j * Z k l * D i k j l) =
      ∑ i, ∑ k, ∑ j, ∑ l, Y k j * Y i l * D i k j l := by
    rw [sum_comm]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
    have rev : ((k.rev.val:ℤ) - i.rev.val) = (i.val:ℤ) - k.val := by
      rw [Fin.val_rev, Fin.val_rev]
      omega
    change (∑ j, ∑ l, Y i.rev j * Y k.rev l * D i k j l) =
      ∑ j, ∑ l, Y i.rev j * Y k.rev l * D k.rev i.rev j l
    simp only [D, rev]
  have entry (i k : Fin m) (j l : Fin n) :
      2 * (X i j * X k l + Y k j * Y i l) =
        (a i * a k + b i * b k) * (c j * c l + d j * d l) := by
    have neg (x) (h : ¬ c x = d x) : d x = -c x := by have := sc x; omega
    unfold X Y
    by_cases hj : c j = d j
    · by_cases hl : c l = d l
      · simp only [if_pos hj, if_pos hl]
        rw [← hj, ← hl]
        ring
      · simp only [if_pos hj, if_neg hl]
        rw [← hj, neg l hl]
        ring
    · by_cases hl : c l = d l
      · simp only [if_neg hj, if_pos hl]
        rw [neg j hj, ← hl]
        ring
      · simp only [if_neg hj, if_neg hl]
        rw [neg j hj, neg l hl]
        ring
  have inner (i k : Fin m) :
      (∑ j, ∑ l, (c j * c l + d j * d l) * D i k j l) =
      2 * (n:ℤ) * F (n * ((i.val:ℤ) - k.val)) := by
    simpa only [D, zero_add] using hc (fun z => F (z + n * ((i.val:ℤ) - k.val)))
  have total : (∑ i, ∑ k, (a i * a k + b i * b k) * F (n * ((i.val:ℤ) - k.val))) =
      2 * (m:ℤ) * F 0 := by
    simpa only [mul_zero] using ha (fun z => F (n * z))
  simp only [add_mul, sum_add_distrib, Nat.cast_mul]
  rw [expand X, expand Z, flip]
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  simp only [← sum_add_distrib, ← add_mul, mul_sum, ← mul_assoc (2:ℤ) (_ + _) _, entry]
  simp only [mul_assoc (_ + _) (_ + _) _, ← mul_sum, inner]
  simp only [mul_left_comm _ (2*(n:ℤ)), ← mul_sum, total]
  ring

/-- Check each integer lag inside a finite range and change the
weights afterwards. -/
theorem golay_test {n : ℕ} (hn : 0 < n) (x y : ℕ)
    (test : let a (i : Fin n) : ℤ := if x.testBit i.val then -1 else 1
            let b (i : Fin n) : ℤ := if y.testBit i.val then -1 else 1
            ∀ z : Fin (n+n), (∑ i, ∑ j,
              if i.val + n = j.val + z.val then a i * a j + b i * b j else 0) =
              if z.val = n then 2 * (n:ℤ) else 0) :
    ∃ a b : Fin n → ℤ,
      (∀ i, (a i = 1 ∨ a i = -1) ∧ (b i = 1 ∨ b i = -1)) ∧ ∀ F : ℤ → ℤ,
      (∑ i, ∑ j, (a i * a j + b i * b j) * F ((i.val : ℤ) - j.val)) =
        2 * (n : ℤ) * F 0 := by
  let a (i : Fin n) : ℤ := if x.testBit i.val then -1 else 1
  let b (i : Fin n) : ℤ := if y.testBit i.val then -1 else 1
  refine ⟨a, b, fun i => by unfold a b; split_ifs <;> simp, ?_⟩
  intro F
  let P (i j : Fin n) (z : Fin (n+n)) :=
    (if i.val + n = j.val + z.val then a i * a j + b i * b j else 0) *
      F ((z.val:ℤ) - n)
  have pick (i j : Fin n) :
      (a i * a j + b i * b j) * F ((i.val : ℤ) - j.val) = ∑ z, P i j z := by
    let u : Fin (n+n) := ⟨i.val + n - j.val, by omega⟩
    rw [sum_eq_single u]
    · unfold P
      rw [if_pos (show i.val + n = j.val + u.val by dsimp [u]; omega)]
      rw [show (u.val:ℤ) - n = (i.val:ℤ) - j.val by dsimp [u]; omega]
    · intro z _ h
      have : i.val + n ≠ j.val + z.val := by
        intro e
        exact h (Fin.ext (by dsimp [u]; omega))
      simp [P, this]
    · simp
  simp only [pick]
  have change_order (i) : ∑ j, ∑ z, P i j z = ∑ z, ∑ j, P i j z := sum_comm
  simp only [change_order]
  rw [sum_comm]
  change ∀ z : Fin (n+n), (∑ i, ∑ j,
      if i.val + n = j.val + z.val then a i * a j + b i * b j else 0) =
      if z.val = n then 2 * (n:ℤ) else 0 at test
  simp only [P, ← sum_mul, test]
  rw [sum_eq_single (⟨n, by omega⟩ : Fin (n+n))]
  · simp
  · intro z _ h
    have : z.val ≠ n := fun e => h (Fin.ext e)
    simp [this]
  · simp

theorem golay_pow {n : ℕ}
    (h : ∃ a b : Fin n → ℤ,
      (∀ i, (a i = 1 ∨ a i = -1) ∧ (b i = 1 ∨ b i = -1)) ∧ ∀ F : ℤ → ℤ,
      (∑ i, ∑ j, (a i * a j + b i * b j) * F ((i.val : ℤ) - j.val)) =
        2 * (n : ℤ) * F 0) (r : ℕ) :
    ∃ a b : Fin (n^r : ℕ) → ℤ,
      (∀ i, (a i = 1 ∨ a i = -1) ∧ (b i = 1 ∨ b i = -1)) ∧ ∀ F : ℤ → ℤ,
      (∑ i, ∑ j, (a i * a j + b i * b j) * F ((i.val : ℤ) - j.val)) =
        2 * ((n^r : ℕ) : ℤ) * F 0 := by
  induction r with
  | zero =>
    simp only [pow_zero]
    exact golay_test (n := 1) (by decide) 0 0 (by decide +kernel)
  | succ r ih =>
    rw [pow_succ]
    exact golay_product ih h

/-- All classical binary Golay lengths, by three verified seed pairs.
The lowest bit corresponds to the first coordinate in each pair. -/
theorem golay_lengths (i j l : ℕ) :
    ∃ a b : Fin (2^i * 10^j * 26^l : ℕ) → ℤ,
      (∀ i, (a i = 1 ∨ a i = -1) ∧ (b i = 1 ∨ b i = -1)) ∧ ∀ F : ℤ → ℤ,
      (∑ i, ∑ j, (a i * a j + b i * b j) * F ((i.val : ℤ) - j.val)) =
        2 * ((2^i * 10^j * 26^l : ℕ) : ℤ) * F 0 := by
  exact golay_product
    (golay_product
      (golay_pow (golay_test (n := 2) (by decide) 0 2 (by decide +kernel)) i)
      (golay_pow (golay_test (n := 10) (by decide) 212 772 (by decide +kernel)) j))
    (golay_pow (golay_test (n := 26) (by decide) 6477200 60622224 (by decide +kernel)) l)

/- Put the two sequences on disjoint intervals and use a third
label for the last position. -/
theorem pair_T {g : ℕ} (a b : Fin g → ℤ)
    (pm : ∀ i, (a i = 1 ∨ a i = -1) ∧ (b i = 1 ∨ b i = -1))
    (h : ∀ F : ℤ → ℤ, F 0 = 0 →
      (∑ i, ∑ j, (a i * a j + b i * b j) * F ((i.val : ℤ) - j.val)) = 0) :
    ∃ (a : Fin (g + g + 1) → Fin 4) (v : Fin (g + g + 1) → ℤ),
      (∀ x, v x = 1 ∨ v x = -1) ∧
      ∀ s : Fin (g + g + 1), s ≠ 0 →
        (∑ x, if a x = a (x+s) then v x * v (x+s) else 0) = 0 := by
  let lab : Fin (g + g + 1) → Fin 4 := Fin.addCases (motive := fun _ => Fin 4)
      (Fin.addCases (motive := fun _ => Fin 4) (fun _ : Fin g => 0) (fun _ : Fin g => 1))
      (fun _ : Fin 1 => 2)
  let v : Fin (g + g + 1) → ℤ := Fin.addCases (motive := fun _ => ℤ)
      (Fin.addCases (motive := fun _ => ℤ) a b) (fun _ : Fin 1 => 1)
  refine ⟨lab, v, ?_, ?_⟩
  · intro x
    cases x using Fin.addCases with
    | left i =>
      cases i using Fin.addCases with
      | left i => simpa [v] using (pm i).1
      | right i => simpa only [v, Fin.addCases_left, Fin.addCases_right] using (pm i).2
    | right i => simp [v]
  intro d hd
  let F (z : ℤ) : ℤ := if z = -(d.val:ℤ) ∨ z = ((g + g + 1:ℕ):ℤ) - d.val then 1 else 0
  have Fzero : F 0 = 0 := by
    have := Fin.val_ne_zero_iff.mpr hd
    unfold F
    split <;> omega
  have delta (x y : Fin (g + g + 1)) :
      F ((x.val : ℤ) - y.val) = if x+d = y then 1 else 0 := by
    unfold F
    simp only [Fin.ext_iff, Fin.val_add_eq_ite]
    split_ifs <;> omega
  have transform (x : Fin (g + g + 1)) :
      (if lab x = lab (x+d) then v x * v (x+d) else 0) =
      ∑ y, (if lab x = lab y then v x * v y else 0) * F ((x.val : ℤ) - y.val) := by
    simp only [delta, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
  rw [sum_congr rfl (fun x _ => transform x)]
  simp only [Fin.sum_univ_add, lab, v, Fin.addCases_left, Fin.addCases_right,
    Fin.val_castAdd, Fin.val_natAdd, Nat.cast_add, add_sub_add_left_eq_sub,
    Fin.reduceEq, ↓reduceIte, Fin.sum_univ_one, Fzero, sub_self, mul_zero,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  have h' := h F Fzero
  simp only [add_mul, sum_add_distrib] at h'
  exact h'

section Packing

variable {n : ℕ} (B : ℤ)

/-- Reduction modulo B^n - 1 makes the exponents cyclic. -/
theorem cyclic_pow (x y : Fin n) :
    B ^ x.val * B ^ y.val ≡ B ^ (x + y).val [ZMOD B ^ n - 1] := by
  rw [← pow_add, Fin.val_add]
  by_cases h : x.val + y.val < n
  · rw [Nat.mod_eq_of_lt h]
  rw [Nat.mod_eq_sub_mod (by omega : n ≤ x.val + y.val),
    Nat.mod_eq_of_lt (by omega : x.val + y.val - n < n)]
  have step : B ^ n ≡ 1 [ZMOD B ^ n - 1] := by
    symm
    rw [Int.modEq_iff_dvd]
  have z := step.mul_right (B ^ (x.val + y.val - n))
  rwa [← pow_add, one_mul, show n + (x.val + y.val - n) = x.val + y.val by omega] at z

/-- All the cyclic correlations of a sequence occur in one product. -/
theorem cyclic_product [NeZero n] (f : Fin n → ℤ) :
    (∑ x, f x * B ^ (-x).val) * (∑ y, f y * B ^ y.val) ≡
      ∑ s, (∑ x, f x * f (x + s)) * B ^ s.val [ZMOD B ^ n - 1] := by
  simp only [sum_mul]
  rw [Finset.sum_comm (f := fun s x : Fin n => f x * f (x + s) * B ^ s.val)]
  apply Int.ModEq.sum
  intro x _
  rw [mul_sum, ← Equiv.sum_comp (Equiv.addLeft x)]
  apply Int.ModEq.sum
  intro s _
  rw [Equiv.coe_addLeft, mul_mul_mul_comm]
  have h := (cyclic_pow B (-x) (x + s)).mul_left (f x * f (x + s))
  rwa [neg_add_cancel_left] at h

/-- If the digit magnitudes are strictly below B-1, no nonzero signed
digit vector can represent zero modulo B^n - 1. Rotate each digit into
the units place and use the geometric sum to exclude wraparound. -/
theorem cyclic_unique [NeZero n] (hB : 2 ≤ B) (a : Fin n → ℤ)
    (bound : ∀ i, |a i| ≤ B - 2)
    (zero : (∑ x, a x * B ^ x.val) ≡ 0 [ZMOD B ^ n - 1]) (d : Fin n) :
    a d = 0 := by
  have rot : (∑ x, a (d + x) * B ^ x.val) ≡ 0 [ZMOD B ^ n - 1] := by
    have z := zero.mul_right (B ^ (-d).val)
    rw [zero_mul, sum_mul, ← Equiv.sum_comp (Equiv.addLeft d)] at z
    refine Int.ModEq.trans ?_ z
    apply Int.ModEq.sum
    intro x _
    rw [Equiv.coe_addLeft, mul_assoc]
    have h := (cyclic_pow B (d + x) (-d)).mul_left (a (d + x))
    rw [show d + x + -d = x by abel] at h
    exact h.symm
  have nonneg : 0 ≤ B := by omega
  have strict : |∑ x, a (d + x) * B ^ x.val| < B ^ n - 1 := by
    calc
      _ ≤ ∑ x, |a (d + x) * B ^ x.val| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : Fin n, B ^ x.val * (B - 2) := by
        refine sum_le_sum fun x _ => ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg nonneg _), mul_comm]
        exact mul_le_mul_of_nonneg_left (bound _) (pow_nonneg nonneg _)
      _ = (∑ i ∈ range n, B ^ i) * (B - 2) := by
        rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun i => B ^ i)]
      _ < (∑ i ∈ range n, B ^ i) * (B - 1) :=
        mul_lt_mul_of_pos_left (by omega) (geom_sum_pos nonneg (NeZero.ne n))
      _ = _ := geom_sum_mul _ _
  have van := Int.eq_zero_of_abs_lt_dvd (Int.modEq_zero_iff_dvd.mp rot) strict
  have tail : B ∣ ∑ x ∈ univ.erase (0 : Fin n), a (d + x) * B ^ x.val := by
    refine dvd_sum fun x hx => dvd_mul_of_dvd_right (dvd_pow_self _ ?_) _
    exact Fin.val_ne_zero_iff.mpr (mem_erase.mp hx).1
  rw [← sum_erase_add _ _ (mem_univ (0 : Fin n)), add_zero, Fin.val_zero,
    pow_zero, mul_one] at van
  have div : B ∣ a d := by
    rw [show a d = -(∑ x ∈ univ.erase (0 : Fin n), a (d + x) * B ^ x.val) by linarith]
    exact dvd_neg.mpr tail
  exact Int.eq_zero_of_abs_lt_dvd div (by have := bound d; omega)

/-- Certify all shifts together by packing a signed sequence and its reversal.
The size condition ensures that the difference of two coefficients fits. -/
theorem packed_correlations [NeZero n] (size : 8 * (n : ℤ) + 2 ≤ B)
    (f : Fin 4 → Fin n → ℤ) (pm : ∀ i x, |f i x| ≤ 1)
    (t : Fin n → ℤ) (small : ∀ s, |t s| ≤ 4 * (n : ℤ))
    (test : (∑ i, (∑ x, f i x * B ^ (-x).val) * (∑ x, f i x * B ^ x.val)) %
      (B ^ n - 1) = (∑ s, t s * B ^ s.val) % (B ^ n - 1)) (s : Fin n) :
    (∑ i, ∑ x, f i x * f i (x + s)) = t s := by
  let c (u : Fin n) := ∑ i, ∑ x, f i x * f i (x + u)
  have hc (u : Fin n) : |c u| ≤ 4 * (n : ℤ) := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    calc
      _ ≤ ∑ _ : Fin 4, ∑ _ : Fin n, (1 : ℤ) := by
        refine sum_le_sum fun i _ => le_trans (abs_sum_le_sum_abs _ _) ?_
        refine sum_le_sum fun x _ => ?_
        rw [abs_mul]
        exact mul_le_one₀ (pm i x) (abs_nonneg _) (pm i (x + u))
      _ = _ := by simp
  have cmp : (∑ u, c u * B ^ u.val) ≡ ∑ u, t u * B ^ u.val [ZMOD B ^ n - 1] := by
    have eq (u : Fin n) : c u * B ^ u.val =
        ∑ i, (∑ x, f i x * f i (x + u)) * B ^ u.val := sum_mul _ _ _
    simp only [eq]
    rw [Finset.sum_comm]
    exact (Int.ModEq.sum (fun i _ => cyclic_product B (f i))).symm.trans test
  apply sub_eq_zero.mp
  refine cyclic_unique B (by omega) (fun u => c u - t u) ?_ ?_ s
  · intro u
    refine le_trans (abs_sub _ _) ?_
    have ht := small u
    have hd := hc u
    omega
  · simp only [sub_mul, sum_sub_distrib]
    simpa using cmp.sub (Int.ModEq.refl (∑ u, t u * B ^ u.val))

end Packing

/-- Three masks suffice for T data. Two select the active index and
the last gives the sign. -/
theorem T_test {t : ℕ} [NeZero t] (small : 8 * t + 2 ≤ 32768) (hi lo bits : ℕ)
    (test : let a (x : Fin t) : Fin 4 := Fin.ofNat 4
              ((if hi.testBit x.val then 2 else 0) + (if lo.testBit x.val then 1 else 0))
            let v (x : Fin t) : ℤ := if bits.testBit x.val then -1 else 1
            let f (i : Fin 4) (x : Fin t) := if a x = i then v x else 0
            (∑ i, (∑ x, f i x * (32768:ℤ)^(-x).val) * (∑ x, f i x * (32768:ℤ)^x.val)) %
              ((32768:ℤ)^t - 1) = (t:ℤ) % ((32768:ℤ)^t - 1)) :
    ∃ (a : Fin t → Fin 4) (v : Fin t → ℤ),
      (∀ x, v x = 1 ∨ v x = -1) ∧
      ∀ s : Fin t, s ≠ 0 →
        (∑ x, if a x = a (x+s) then v x * v (x+s) else 0) = 0 := by
  let a (x : Fin t) : Fin 4 := Fin.ofNat 4
    ((if hi.testBit x.val then 2 else 0) + (if lo.testBit x.val then 1 else 0))
  let v (x : Fin t) : ℤ := if bits.testBit x.val then -1 else 1
  let f (i : Fin 4) (x : Fin t) := if a x = i then v x else 0
  have pm (x) : v x = 1 ∨ v x = -1 := by unfold v; split <;> simp
  have one (i x) : |f i x| ≤ 1 := by
    unfold f
    split
    · rcases pm x with h | h <;> simp [h]
    · simp
  refine ⟨a, v, pm, ?_⟩
  intro s hs
  have pack := packed_correlations 32768 (by omega) f one
    (fun u => if u = 0 then (t:ℤ) else 0)
    (by intro u; split <;> simp; omega)
    (by
      simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, Fin.val_zero, pow_zero, mul_one]
      exact test) s
  rw [if_neg hs, Finset.sum_comm] at pack
  refine Eq.trans ?_ pack
  refine sum_congr rfl fun x _ => ?_
  simp only [f, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  by_cases h : a x = a (x+s)
  · simp [h]
  · simp only [if_neg h, if_neg (Ne.symm h), mul_zero]

theorem W_test {w : ℕ} [NeZero w] (small : 8 * w + 2 ≤ 32768) (b : Fin 4 → ℕ)
    (even : ∀ i x, (b i).testBit (-x : Fin w).val = (b i).testBit x.val)
    (test : let f (i : Fin 4) (x : Fin w) : ℤ := if (b i).testBit x.val then -1 else 1
            (∑ i, (∑ x, f i x * (32768:ℤ)^(-x).val) * (∑ x, f i x * (32768:ℤ)^x.val)) %
              ((32768:ℤ)^w - 1) = (4 * (w:ℤ)) % ((32768:ℤ)^w - 1)) :
    ∃ W : Fin 4 → Fin w → ℤ,
      (∀ i x, W i x = 1 ∨ W i x = -1) ∧ (∀ i x, W i (-x) = W i x) ∧
      ∀ s : Fin w, s ≠ 0 → (∑ i, ∑ x, W i x * W i (x+s)) = 0 := by
  let f (i : Fin 4) (x : Fin w) : ℤ := if (b i).testBit x.val then -1 else 1
  have pm (i x) : f i x = 1 ∨ f i x = -1 := by unfold f; split <;> simp
  refine ⟨f, pm, fun i x => by simp only [f, even], ?_⟩
  intro s hs
  have one (i x) : |f i x| ≤ 1 := by rcases pm i x with h | h <;> simp [h]
  have pack := packed_correlations 32768 (by omega) f one
    (fun u => if u = 0 then 4 * (w:ℤ) else 0)
    (by intro u; split <;> simp)
    (by
      simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, Fin.val_zero, pow_zero, mul_one]
      exact test) s
  simpa only [if_neg hs] using pack

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem tTable {t : ℕ} [NeZero t]
    (h : t ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29,
      31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59,
      61, 63, 65, 67, 69, 71, 73, 75, 77, 79, 81, 83, 85, 87, 89} : Finset ℕ)) :
    ∃ (a : Fin t → Fin 4) (v : Fin t → ℤ),
      (∀ x, v x = 1 ∨ v x = -1) ∧
      ∀ s : Fin t, s ≠ 0 →
        (∑ x, if a x = a (x+s) then v x * v (x+s) else 0) = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact T_test (t := 1) (by decide)
      0x0
      0x0
      0x0 (by decide +kernel)
  · exact T_test (t := 3) (by decide)
      0x4
      0x2
      0x0 (by decide +kernel)
  · exact T_test (t := 5) (by decide)
      0x18
      0x4
      0x10 (by decide +kernel)
  · exact T_test (t := 7) (by decide)
      0x50
      0x68
      0x4 (by decide +kernel)
  · exact T_test (t := 9) (by decide)
      0x1e0
      0x1a
      0x82 (by decide +kernel)
  · exact T_test (t := 11) (by decide)
      0x780
      0x170
      0x406 (by decide +kernel)
  · exact T_test (t := 13) (by decide)
      0x1f80
      0xf6a
      0x1c20 (by decide +kernel)
  · exact T_test (t := 15) (by decide)
      0x7f00
      0x1c80
      0x4830 (by decide +kernel)
  · exact T_test (t := 17) (by decide)
      0x1f800
      0xa7c0
      0x16508 (by decide +kernel)
  · exact T_test (t := 19) (by decide)
      0x7fc00
      0x1b2b4
      0x2e180 (by decide +kernel)
  · exact T_test (t := 21) (by decide)
      0x100000
      0xffc00
      0xa31a0 (by decide +kernel)
  · exact T_test (t := 23) (by decide)
      0x7f8000
      0x2a7f00
      0x405c34 (by decide +kernel)
  · exact T_test (t := 25) (by decide)
      0x1ffe000
      0xc1ca6
      0x12b8e00 (by decide +kernel)
  · exact T_test (t := 27) (by decide)
      0x7ffc000
      0x228a000
      0x6bcdf46 (by decide +kernel)
  · exact T_test (t := 29) (by decide)
      0x1ff80000
      0x2b7fc00
      0x120451b8 (by decide +kernel)
  · exact T_test (t := 31) (by decide)
      0x7fff0000
      0x2aaa8000
      0x75837b3a (by decide +kernel)
  · exact T_test (t := 33) (by decide)
      0x100000000
      0xffff0000
      0x4748b848 (by decide +kernel)
  · exact T_test (t := 35) (by decide)
      0x7ff800000
      0x2e27ff000
      0x4404b83b4 (by decide +kernel)
  · exact T_test (t := 37) (by decide)
      0x1ffff80000
      0xba5d40000
      0x1efc1be65a (by decide +kernel)
  · exact T_test (t := 39) (by decide)
      0x1fc001fff
      0x5a2526e937
      0x1a501289dc (by decide +kernel)
  · exact T_test (t := 41) (by decide)
      0x1fff8000000
      0x6597ffc000
      0x15002741e32 (by decide +kernel)
  · exact T_test (t := 43) (by decide)
      0x7ffffe00000
      0x4b5ad0c0e06
      0x16405633812 (by decide +kernel)
  · exact T_test (t := 45) (by decide)
      0x1fffff800000
      0x25fa46aaaaa
      0x9c43432087a (by decide +kernel)
  · exact T_test (t := 47) (by decide)
      0x7fff80000000
      0x138d7fff0000
      0x5900273068fa (by decide +kernel)
  · exact T_test (t := 49) (by decide)
      0x1454574e9d457
      0x86bd7b09ebd7
      0xa788e0cb8081 (by decide +kernel)
  · exact T_test (t := 51) (by decide)
      0x7fffffc000000
      0x2aaaaaa000000
      0x6bccd00a432e0 (by decide +kernel)
  · exact T_test (t := 53) (by decide)
      0x1ffff800000000
      0x50f57fffc0000
      0x1610027c518dd2 (by decide +kernel)
  · exact T_test (t := 55) (by decide)
      0x32fa60b3e982c
      0x7f20580b01602c
      0x107da84ac8a114 (by decide +kernel)
  · exact T_test (t := 57) (by decide)
      0xffc00007ffff
      0x1ef0c420e7841cf
      0x88e1464bc08b48 (by decide +kernel)
  · exact T_test (t := 59) (by decide)
      0x7ffff8000000000
      0x162e57ffff00000
      0x474005b3b852cf8 (by decide +kernel)
  · exact T_test (t := 61) (by decide)
      0x1fffffff80000000
      0x6acf3566aaaaaaa
      0xddd8d5e308a4316 (by decide +kernel)
  · exact T_test (t := 63) (by decide)
      0x7fffffff00000000
      0x976b748ac85a134
      0x1c2fb44c47f48c2c (by decide +kernel)
  · exact T_test (t := 65) (by decide)
      0x1fffff80000000000
      0x18ce77ffffc00000
      0x13f84c2f3921f753e (by decide +kernel)
  · exact T_test (t := 67) (by decide)
      0x7fffffffc00000000
      0x3492a925a5e3871e8
      0x742980860c979ea50 (by decide +kernel)
  · exact T_test (t := 69) (by decide)
      0x1ffffffff800000000
      0x4cd99b326aaaaaaaa
      0xd499e59e3bc0e1222 (by decide +kernel)
  · exact T_test (t := 71) (by decide)
      0x7fffff800000000000
      0x2fc7027fffff000000
      0x46aac055810c391f24 (by decide +kernel)
  · exact T_test (t := 73) (by decide)
      0x1ffffffffe000000000
      0x5f25293e9aaaaaaaaa
      0x8e0881fa8f8f066512 (by decide +kernel)
  · exact T_test (t := 75) (by decide)
      0x7ffffffffc000000000
      0x13335599922a5d2e950
      0x2b45ef3b1df04938e4 (by decide +kernel)
  · exact T_test (t := 77) (by decide)
      0x1fffffffff8000000000
      0xa752f4ae56aaaaaaaaa
      0xd053b53c338d154edc2 (by decide +kernel)
  · exact T_test (t := 79) (by decide)
      0x7fffffffff0000000000
      0xf17bef478aebe667d74
      0x1eba293300508acb62cc (by decide +kernel)
  · exact T_test (t := 81) (by decide)
      0x1fffffffffe0000000000
      0x10000000000
      0x19d4bf9d340315a0ce9a0 (by decide +kernel)
  · exact T_test (t := 83) (by decide)
      0x7ffffff80000000000000
      0x19656597ffffff0000000
      0x521da0c52171305ce9b00 (by decide +kernel)
  · exact T_test (t := 85) (by decide)
      0x18f83e0f83e0f83e0f83e0
      0x1e21084210842108421084
      0x962210621efba17045d70 (by decide +kernel)
  · exact T_test (t := 87) (by decide)
      0x1998d8df333ec6c66609c9
      0x7ffe0003ffffffe0000000
      0x3029c12b935419c36520ce (by decide +kernel)
  · exact T_test (t := 89) (by decide)
      0x1fffffff800000000000000
      0x2943d6b7ffffffc0000000
      0x170e16f25952c4613c37400 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem wTable {w : ℕ} [NeZero w]
    (h : w ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29,
      31, 33, 37, 39, 41, 43, 45, 49, 51, 55, 57, 61, 63, 69, 75,
      79, 85, 87, 91, 97} : Finset ℕ)) :
    ∃ W : Fin 4 → Fin w → ℤ,
      (∀ i x, W i x = 1 ∨ W i x = -1) ∧ (∀ i x, W i (-x) = W i x) ∧
      ∀ s : Fin w, s ≠ 0 → (∑ i, ∑ x, W i x * W i (x+s)) = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact W_test (w := 1) (by decide)
      ![0x0,
        0x0,
        0x0,
        0x0]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 3) (by decide)
      ![0x0,
        0x6,
        0x6,
        0x6]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 5) (by decide)
      ![0xc,
        0x12,
        0x1e,
        0x1e]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 7) (by decide)
      ![0x18,
        0x18,
        0x24,
        0x5a]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 9) (by decide)
      ![0x30,
        0xb4,
        0xb4,
        0x1ce]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 11) (by decide)
      ![0xf0,
        0x462,
        0x59a,
        0x6f6]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 13) (by decide)
      ![0x2d0,
        0xedc,
        0xedc,
        0x1d2e]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 15) (by decide)
      ![0x5a0,
        0x2bd4,
        0x324c,
        0x63c6]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 17) (by decide)
      ![0x1ce0,
        0x4cc8,
        0xf4bc,
        0x15b6a]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 19) (by decide)
      ![0x39c0,
        0x1d9b8,
        0x3a95c,
        0x5b6da]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 21) (by decide)
      ![0x19e60,
        0x5a168,
        0x68c58,
        0x1d4cae]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 23) (by decide)
      ![0x4e720,
        0x465a62,
        0x583c1a,
        0x657ea6]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 25) (by decide)
      ![0xeb5c0,
        0x58cc68,
        0xb28534,
        0x11b0362]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 27) (by decide)
      ![0x34f2c0,
        0x2ec6374,
        0x32a054c,
        0x60d6b06]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 29) (by decide)
      ![0x74cb80,
        0x38b3470,
        0x8ed2dc4,
        0x14ed2dca]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 31) (by decide)
      ![0x2dc3b40,
        0x6753cae6,
        0x6753cae6,
        0x7d23c4be]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 33) (by decide)
      ![0xa8fc540,
        0xa5e31e94,
        0xc8b4b44c,
        0x198279066]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 37) (by decide)
      ![0x17cf3cfa0,
        0x18bef3df46,
        0x1aa761b956,
        0x1c9a9e564e]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 39) (by decide)
      ![0x1afb3cdf58,
        0x1975bdae98,
        0xecf5af370,
        0x72be247d4e]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 41) (by decide)
      ![0x34267990b0,
        0x34267990b0,
        0x4abe31f548,
        0x1b541ce0ab6]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 43) (by decide)
      ![0x4f4c932f20,
        0x1cd53fcab38,
        0x285b198da14,
        0x4f85108a1f2]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 45) (by decide)
      ![0x764152a09b8,
        0x764152a09b9,
        0xd67821079ac,
        0xd67821079ac]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 49) (by decide)
      ![0x25c8e49c4e90,
        0x25c8e49c4e90,
        0x1e868a314585e,
        0x17975ceba7a0]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 51) (by decide)
      ![0x7128c1983148e,
        0x7128c1983148f,
        0x37a2836c145ed,
        0x37a2836c145ed]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 55) (by decide)
      ![0x5a9a08c310595a,
        0x5a9a08c310595b,
        0x1e4cf500af3278,
        0x1e4cf500af3278]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 57) (by decide)
      ![0x1cb089d02e4434e,
        0x1cb089d02e4434f,
        0x151b4e0841cb62b,
        0x151b4e0841cb62b]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 61) (by decide)
      ![0xd9a86fbf7d8566c,
        0xd9a86fbf7d8566c,
        0x1d439a5c0e9670ae,
        0x2bc65a3f1698f50]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 63) (by decide)
      ![0x2326d28ff14b64c4,
        0x2326d28ff14b64c5,
        0x942ee381c774290,
        0x942ee381c774290]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 69) (by decide)
      ![0x6daf11d002e23d6d8,
        0x19250ee2ffd1dc2926,
        0xb3bf2b1d2e353f734,
        0xb3bf2b1d2e353f734]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 75) (by decide)
      ![0x2c8b393d000bc9cd134,
        0x5374c6c2fff43632eca,
        0x3812c568ef716a3481c,
        0x3812c568ef716a3481c]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 79) (by decide)
      ![0x5e82ee2c300c3477417a,
        0x217d11d3cff3cb88be84,
        0x188b5396c81369cad118,
        0x188b5396c81369cad118]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 85) (by decide)
      ![0x1127e6158580686a19f922,
        0xed819ea7a7f9795e606dc,
        0x13cfa22612ad5219117cf2,
        0x13cfa22612ad5219117cf2]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 87) (by decide)
      ![0x7a45d2f26300c64f4ba25e,
        0x5ba2d0d9cff39b0b45da0,
        0x75277d9ea1c38579bee4ae,
        0x75277d9ea1c38579bee4ae]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 91) (by decide)
      ![0x571662349f000f92c4668ea,
        0x28e99dcb60fff06d3b99714,
        0x39bd2df2e5402a74fb4bd9c,
        0x39bd2df2e5402a74fb4bd9c]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 97) (by decide)
      ![0x6e70b351da00016e2b3439d8,
        0x6e70b351da00016e2b3439d9,
        0x87d1d35f32d4ad33eb2e2f84,
        0x87d1d35f32d4ad33eb2e2f84]
      (by decide +kernel) (by decide +kernel)

/-- Sufficient factorization criterion. The factors need not be coprime. -/
theorem from_factors {k t w : ℕ} (hk : 0 < k) (e : k = t*w)
    (ht : (t ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29,
        31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59,
        61, 63, 65, 67, 69, 71, 73, 75, 77, 79, 81, 83, 85, 87, 89} : Finset ℕ) ∨
        ∃ i j l : ℕ, t = 2 * (2^i * 10^j * 26^l) + 1))
    (hw : w ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29,
        31, 33, 37, 39, 41, 43, 45, 49, 51, 55, 57, 61, 63, 69, 75,
        79, 85, 87, 91, 97} : Finset ℕ)) :
    ∃ M, Hadamard.IsHadamard' (n := 4 * k) M := by
  have : NeZero t := ⟨by rintro rfl; simp at e; omega⟩
  have : NeZero w := ⟨by rintro rfl; simp at e; omega⟩
  subst k
  apply combine _ (wTable hw)
  rcases ht with ht | ⟨i, j, l, hr⟩
  · exact tTable ht
  · rw [two_mul] at hr
    subst t
    obtain ⟨a, b, pm, h⟩ := golay_lengths i j l
    exact pair_T a b pm (fun F hF => by rw [h, hF, mul_zero])

/- The displayed list is deliberately a superset. Only three of the
parent exclusions are used here, so 189 and 473 are handled as well. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem small_indices :
    ∀ i : Fin 721, i.val % 4 = 1 → (i.val < 537 ∨ ¬ 3 ∣ i.val) →
      ¬ IsPrimePow i.val → ¬ IsPrimePow (4 * i.val - 1) → ¬ IsPrimePow (2 * i.val - 1) →
      i.val ∈ ({65, 93, 133, 153, 189, 209, 213, 245, 249, 253, 305,
        325, 329, 341, 345, 369, 377, 413, 445, 473, 485, 493,
        513, 553, 581, 589, 605, 629, 637, 689, 697} : Finset ℕ) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem small_matrix {k : ℕ} (hi : k < 721) (range : k < 537 ∨ ¬ 3 ∣ k)
    (mod4 : k % 4 = 1) (hk : ¬ IsPrimePow k)
    (h4 : ¬ IsPrimePow (4 * k - 1)) (h2 : ¬ IsPrimePow (2 * k - 1)) :
    ∃ M, Hadamard.IsHadamard' (n := 4 * k) M := by
  have h := small_indices ⟨k, hi⟩ mod4 range hk h4 h2
  change k ∈ ({65, 93, 133, 153, 189, 209, 213, 245, 249, 253, 305,
        325, 329, 341, 345, 369, 377, 413, 445, 473, 485, 493,
        513, 553, 581, 589, 605, 629, 637, 689, 697} : Finset ℕ) at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl
  · exact from_factors (t := 13) (w := 5) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 31) (w := 3) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 19) (w := 7) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 9) (w := 17) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 7) (w := 27) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 19) (w := 11) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 71) (w := 3) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 49) (w := 5) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 83) (w := 3) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 23) (w := 11) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 61) (w := 5) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 13) (w := 25) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 47) (w := 7) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 31) (w := 11) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 23) (w := 15) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 41) (w := 9) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 29) (w := 13) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 59) (w := 7) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 89) (w := 5) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 43) (w := 11) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 5) (w := 97) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 29) (w := 17) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 19) (w := 27) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 79) (w := 7) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 83) (w := 7) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 19) (w := 31) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 55) (w := 11) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 37) (w := 17) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 49) (w := 13) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 53) (w := 13) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 41) (w := 17) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)

theorem gram_bounds {n d : ℕ} (h : 0 < n) (R : Matrix (Fin n) (Fin n) ℤ)
    (diag : ∀ x, R x x = d)
    (inner : ∀ x y, ∑ z, R x z * R y z = (n:ℤ) * R x y) :
    (∀ x y, -(d:ℤ) ≤ R x y ∧ R x y ≤ d) ∧
    ∀ x y, (R x y = d ∨ R x y = -(d:ℤ)) →
      (∀ z, R x z = R y z) ∨ (∀ z, R x z = -R y z) := by
  have sq (x y : Fin n) (t : ℤ) (ht : t = 1 ∨ t = -1) :
      ∑ z, (R x z - t * R y z)^2 = 2 * (n:ℤ) * (d - t * R x y) := by
    have e (z : Fin n) : (R x z - t * R y z)^2 =
        R x z * R x z + R y z * R y z - 2*t*(R x z * R y z) := by
      rcases ht with e | e <;> rw [e] <;> ring
    simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, inner, diag]
    ring
  have hn : (0:ℤ) < 2 * (n:ℤ) := by omega
  constructor
  · intro x y
    have le (t : ℤ) (ht : t = 1 ∨ t = -1) : 0 ≤ (d:ℤ) - t * R x y := by
      apply nonneg_of_mul_nonneg_right _ hn
      rw [← sq x y t ht]
      exact sum_nonneg fun z _ => sq_nonneg _
    have a := le 1 (Or.inl rfl)
    have b := le (-1) (Or.inr rfl)
    omega
  intro x y e
  have same (t : ℤ) (ht : t = 1 ∨ t = -1) (he : (d:ℤ) = t * R x y) :
      ∀ z, R x z = t * R y z := by
    have a := sq x y t ht
    rw [← he, sub_self, mul_zero] at a
    intro z
    have b := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp a z (mem_univ z)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp b)
  rcases e with e | e
  · left
    simpa using same 1 (Or.inl rfl) (by omega)
  · right
    simpa using same (-1) (Or.inr rfl) (by omega)

/-- Parallel residual rows have the same least representative. -/
theorem representatives {n d : ℕ} (R : Matrix (Fin n) (Fin n) ℤ)
    (diag : ∀ x, R x x = d)
    (parallel : ∀ x y, (R x y = d ∨ R x y = -(d:ℤ)) →
      (∀ z, R x z = R y z) ∨ (∀ z, R x z = -R y z)) :
    ∃ f : Fin n → Fin n, (∀ x, f (f x) = f x) ∧
      ∀ x y, f x = f y ↔ R x y = d ∨ R x y = -(d:ℤ) := by
  let S (x : Fin n) := univ.filter (fun y => R x y = d ∨ R x y = -(d:ℤ))
  have mem (x y : Fin n) : y ∈ S x ↔ R x y = d ∨ R x y = -(d:ℤ) := by simp [S]
  have ne (x) : (S x).Nonempty := ⟨x, (mem x x).mpr (Or.inl (diag x))⟩
  let f (x) := (S x).min' (ne x)
  have pick (x) : f x ∈ S x := min'_mem _ _
  have same (x y) (hy : y ∈ S x) : S x = S y := by
    ext z
    rw [mem, mem]
    rcases parallel x y ((mem x y).mp hy) with h | h
    · rw [h]
    · rw [h]; omega
  have eq (x y) (hy : y ∈ S x) : f x = f y := by
    unfold f
    simp only [same x y hy]
  refine ⟨f, fun x => (eq x _ (pick x)).symm, fun x y => ?_⟩
  refine ⟨fun h => ?_, fun h => eq x y ((mem x y).mpr h)⟩
  have hx := same x _ (pick x)
  rw [h, ← same y _ (pick y)] at hx
  rw [← mem, hx]
  exact (mem y y).mpr (Or.inl (diag y))

/-- At deficit four with no entries ±2, the residual rows have
disjoint supports up to sign. Take one representative of each support. -/
theorem four_disjoint {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (R : Matrix (Fin n) (Fin n) ℤ)
    (kernel : ∀ i x, ∑ z, A i z * R x z = 0)
    (f : Fin n → Fin n) (idem : ∀ x, f (f x) = f x)
    (mem : ∀ x y, f x = f y ↔ R x y = 4 ∨ R x y = -4)
    (vals : ∀ x y, R x y = 4 ∨ R x y = -4 ∨ R x y = 0) :
    ∃ a : Fin n → ℤ, (∀ z, a z = 1 ∨ a z = -1) ∧ (∀ i, ∑ z, A i z * a z = 0) := by
  let S := univ.filter (fun y => f y = y)
  let a (z : Fin n) := R (f z) z / 4
  have val (z : Fin n) := (mem (f z) z).mp (idem z)
  have split (z : Fin n) : 4 * a z = ∑ y ∈ S, R y z := by
    rw [sum_eq_single (f z)]
    · unfold a
      have := val z
      omega
    · intro y hy hne
      have fixed := (mem_filter.mp hy).2
      have := vals y z
      have out : f y ≠ f z := by rwa [fixed]
      have h := mt (mem y z).mpr out
      omega
    · simp [S, idem]
  refine ⟨a, fun z => by unfold a; have := val z; omega, ?_⟩
  intro i
  have eq : 4 * ∑ z, A i z * a z = 0 := by
    simp only [mul_sum, mul_left_comm (4:ℤ) (A i _), split]
    rw [sum_comm]
    simp only [kernel, sum_const_zero]
  omega

/-- At deficit five the absence of an entry ±3 forces two rows
of inner product ±n to agree in sign everywhere after alignment.
That is impossible, since one of the products has magnitude five. -/
theorem five_pair {n : ℕ} (R : Matrix (Fin n) (Fin n) ℤ)
    (diag : ∀ x, R x x = 5) (sym : ∀ x z, R x z = R z x)
    (inner : ∀ x y, ∑ z, R x z * R y z = (n:ℤ) * R x y)
    (mod4 : ∀ x y z (t : ℤ), t = 1 ∨ t = -1 →
        (4:ℤ) ∣ R x z + t * R y z - (R x x + t * R y x))
    (vals : ∀ x y, R x y = 5 ∨ R x y = -5 ∨ R x y = 1 ∨ R x y = -1)
    (x y : Fin n) (e : R y x = 1 ∨ R y x = -1) : False := by
  obtain ⟨t, sign, eq⟩ : ∃ t : ℤ, (t = 1 ∨ t = -1) ∧ t * R y x = 1 := by
    rcases e with e | e
    · exact ⟨1, Or.inl rfl, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega⟩
  have pos (z : Fin n) : 1 ≤ R x z * (t * R y z) := by
    have d := mod4 x y z (-t) (by omega)
    rw [diag, neg_mul, neg_mul, eq] at d
    have hx := vals x z
    have hy : t * R y z = 5 ∨ t * R y z = -5 ∨ t * R y z = 1 ∨ t * R y z = -1 := by
      have := vals y z
      rcases sign with h | h <;> rw [h] <;> omega
    rcases (show 1 ≤ R x z ∧ 1 ≤ t * R y z ∨
      R x z ≤ -1 ∧ t * R y z ≤ -1 by omega) with ⟨a,b⟩ | ⟨a,b⟩ <;> nlinarith
  have lt : (∑ _z : Fin n, (1:ℤ)) < ∑ z, R x z * (t * R y z) :=
    sum_lt_sum (fun z _ => pos z) ⟨x, mem_univ _, by rw [diag, eq]; norm_num⟩
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    mul_left_comm (R x _) t, ← mul_sum, inner] at lt
  rw [sym x y, mul_left_comm, eq, mul_one] at lt
  exact lt_irrefl _ lt

/- Suppose no residual entry has magnitude four. Nonzero supports
then coincide or are disjoint. The second moment counts parallel rows.
For two nonparallel rows in a support, their mixed moment forces it
to contain at least half the coordinates. -/
set_option maxHeartbeats 1500000 in
theorem six_pair {n p : ℕ} (size : n = 4*p) (odd : Odd p) (triple : ¬ 3 ∣ p)
    (R : Matrix (Fin n) (Fin n) ℤ)
    (diag : ∀ x, R x x = 6) (sym : ∀ x z, R x z = R z x)
    (inner : ∀ x y, ∑ z, R x z * R y z = (n:ℤ) * R x y)
    (mod4 : ∀ x y z (t : ℤ), t = 1 ∨ t = -1 →
        (4:ℤ) ∣ R x z + t * R y z - (R x x + t * R y x))
    (vals : ∀ x y, R x y = 6 ∨ R x y = -6 ∨ R x y = 2 ∨ R x y = -2 ∨ R x y = 0)
    (parallel : ∀ x y, (R x y = 6 ∨ R x y = -6) →
      (∀ z, R x z = R y z) ∨ (∀ z, R x z = -R y z))
    (f : Fin n → Fin n) (mem : ∀ x y, f x = f y ↔ R x y = 6 ∨ R x y = -6) : False := by
  let S (x : Fin n) := univ.filter (fun y => R x y ≠ 0)
  let r (x : Fin n) := (univ.filter fun y => f x = f y).card
  have smem (x y) : y ∈ S x ↔ R x y ≠ 0 := by simp [S]
  have same (x y : Fin n) (hy : y ∈ S x) : S x = S y := by
    ext z
    rw [smem, smem]
    have a := (smem x y).mp hy
    have d := mod4 x y z 1 (Or.inl rfl)
    rw [diag, sym y x] at d
    have b := vals x y
    have c := vals x z
    have e := vals y z
    omega
  have count (x) : (S x).card + 8*r x = 6*p := by
    have e (z) : R x z * R x z =
        (if R x z ≠ 0 then (4:ℤ) else 0) + (if f x = f z then (32:ℤ) else 0) := by
      have h := mem x z
      rcases vals x z with v | v | v | v | v <;> norm_num [v] at h ⊢ <;> simp [h]
    have b := inner x x
    simp only [e, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, diag] at b
    change (↑(S x).card:ℤ) * 4 + ↑(r x) * 32 = (n:ℤ)*6 at b
    omega
  have small (x) : 2*r x ≤ p := by
    have cx := count x
    obtain ⟨y, hy, ne⟩ : ∃ y ∈ S x, f x ≠ f y := by
      by_contra! h
      have eq : S x = univ.filter (fun y => f x = f y) := by
        ext y
        simp only [S, mem_filter, mem_univ, true_and]
        refine ⟨fun hy => h y ((smem x y).mpr hy), fun h' => ?_⟩
        rcases (mem x y).mp h' with hh | hh <;> omega
      have e : (S x).card = r x := congrArg Finset.card eq
      omega
    have xy : R x y = 2 ∨ R x y = -2 := by
      have := mt (mem x y).mpr ne
      have := (smem x y).mp hy
      have := vals x y
      omega
    have estimate (z : Fin n) :
        (if R x z ≠ 0 then (-8:ℤ) else 0) +
          (if f x = f z then 32 else 0) + (if f y = f z then 32 else 0)
          ≤ R x y * (R x z * R y z) := by
      by_cases a : f x = f z
      · have b : f y ≠ f z := by rw [← a]; exact Ne.symm ne
        rw [if_pos a, if_neg b]
        have e := (mem x z).mp a
        rw [if_pos (show R x z ≠ 0 by omega), sym x z, sym y z]
        rcases parallel x z e with v | v <;>
          have hx := v x <;> have hy := v y <;> rw [diag] at hx <;>
          rcases xy with q | q <;> rw [q] at hy ⊢ <;> nlinarith
      rw [if_neg a]
      by_cases b : f y = f z
      · rw [if_pos b, sym x z, sym y z]
        rcases parallel y z ((mem y z).mp b) with v | v <;>
          have hx := v x <;> have hy := v y <;> rw [diag] at hy <;>
          rw [sym y x] at hx <;> rcases xy with q | q <;>
          rw [q] at hx ⊢ <;> split <;> first | omega | nlinarith
      rw [if_neg b, add_zero, add_zero]
      have ax := mt (mem x z).mpr a
      have by' := mt (mem y z).mpr b
      have xx := vals x z
      have yy := vals y z
      rcases (show R x z = 2 ∨ R x z = -2 ∨ R x z = 0 by omega) with e | e | e <;>
        rcases xy with q | q <;> norm_num [e, q] <;> omega
    have est := sum_le_sum (s := univ) (fun z _ => estimate z)
    simp only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_sum, inner] at est
    change (↑(S x).card : ℤ) * (-8) + ↑(r x) * 32 + ↑(r y) * 32 ≤
      R x y * ((n:ℤ) * R x y) at est
    have cy := count y
    rw [← same x y hy] at cy
    rcases xy with q | q <;> rw [q] at est <;> omega
  obtain ⟨k, hk⟩ := odd
  let x : Fin n := ⟨0, by omega⟩
  have high (x : Fin n) : n < 2*(S x).card := by
    have := count x
    have := small x
    omega
  obtain ⟨y, hy⟩ : ∃ y, R x y = 0 := by
    by_contra! h
    have eq : S x = univ := by ext z; simp [S, h z]
    have c := count x
    rw [eq, card_univ, Fintype.card_fin] at c
    omega
  have dis : Disjoint (S x) (S y) := by
    refine disjoint_left.mpr fun z hx hz => ?_
    have eq := (same x z hx).trans (same y z hz).symm
    have memy : y ∈ S x := by rw [eq, smem, diag]; norm_num
    exact (smem x y).mp memy hy
  have cap := card_le_univ (S x ∪ S y)
  rw [card_union_of_disjoint dis, Fintype.card_fin] at cap
  have := high x
  have := high y
  omega

section Completion

/- When the residual matrix has a suitably small difference or
sum of rows its entries are automatically ±2 by congruence and norm.
The only remaining case is deficit four with disjoint supports. -/
set_option maxHeartbeats 1800000 in
theorem fill_one {m n d : ℕ} (size : m + d = n) (lo : 1 ≤ d) (hi : d ≤ 6)
    (side : d = 6 → ∃ k : ℕ, n = 4*k ∧ Odd k ∧ ¬ 3 ∣ k)
    (div4 : 4 ∣ n) (A : Matrix (Fin m) (Fin n) ℤ)
    (pm : ∀ i j, A i j = 1 ∨ A i j = -1)
    (ortho : A * Aᵀ = (n:ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)) :
    ∃ a : Fin n → ℤ, (∀ z, a z = 1 ∨ a z = -1) ∧ (∀ i, ∑ z, A i z * a z = 0) := by
  let R : Matrix (Fin n) (Fin n) ℤ := (n : ℤ) • 1 - Aᵀ * A
  have sym : Rᵀ = R := by simp [R]
  have orth : A * Rᵀ = 0 := by
    rw [sym]
    unfold R
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, ortho,
      Matrix.smul_mul, Matrix.one_mul, sub_self]
  have sqR : R * Rᵀ = (n : ℤ) • R := by
    calc
      _ = ((n:ℤ) • 1 - Aᵀ * A) * Rᵀ := rfl
      _ = _ := by
        rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, orth,
          Matrix.mul_zero, sub_zero, sym]
  have kernel (i : Fin m) (x : Fin n) : ∑ z, A i z * R x z = 0 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun orth i) x
  have inner (x y : Fin n) : ∑ z, R x z * R y z = (n:ℤ) * R x y := by
    simpa [Matrix.mul_apply, Matrix.smul_apply] using congrFun (congrFun sqR x) y
  have entry (x z : Fin n) :
      R x z = (if x = z then (n : ℤ) else 0) - ∑ i, A i x * A i z := by
    simp only [R, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have diag (x : Fin n) : R x x = d := by
    have unit (i : Fin m) : A i x * A i x = 1 := by
      rcases pm i x with h | h <;> simp [h]
    simp only [entry, if_true, unit, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    omega
  have dn : (4 : ℤ) ∣ n := by exact_mod_cast div4
  have mult (x z : Fin n) : (4 : ℤ) ∣ if x = z then (n:ℤ) else 0 := by
    split <;> simp [dn]
  have diff (x u v : Fin n) : (2 : ℤ) ∣ R x u - R x v := by
    rw [entry, entry]
    have h := dvd_sub (mult x u) (mult x v)
    have h' : (2:ℤ) ∣ ∑ i, (A i x * A i u - A i x * A i v) := by
      refine dvd_sum fun i _ => ?_
      rw [← mul_sub]
      apply dvd_mul_of_dvd_right
      rcases pm i u with a | a <;> rcases pm i v with b | b <;> simp [a, b]
    rw [sum_sub_distrib] at h'
    omega

  have mod4 (x y z : Fin n) (t : ℤ) (sign : t = 1 ∨ t = -1) :
      (4:ℤ) ∣ R x z + t * R y z - (R x x + t * R y x) := by
    have sumdiv : (4:ℤ) ∣ ∑ i, (A i x + t * A i y) * (A i z - A i x) := by
      refine dvd_sum fun i _ => ?_
      rcases pm i x with a | a <;> rcases pm i y with b | b <;>
        rcases pm i z with c | c <;> rcases sign with e | e <;> norm_num [a, b, c, e]
    simp only [add_mul, mul_sub, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum] at sumdiv
    rw [entry, entry, entry, entry]
    have h1 := mult x z
    have h2 := mult y z
    have h3 := mult x x
    have h4 := mult y x
    rcases sign with e | e <;> rw [e] at sumdiv ⊢ <;> simp only [one_mul, neg_one_mul] at sumdiv ⊢ <;> omega

  have sy (x y : Fin n) : R x y = R y x := congrFun (congrFun sym y) x
  obtain ⟨bound, par⟩ := gram_bounds (by omega) R diag inner
  obtain ⟨f, idem, mem⟩ := representatives R diag par
  have parity (x y : Fin n) : (2:ℤ) ∣ R x y - (d:ℤ) := by
    simpa only [diag] using diff x y x
  let u₀ : Fin n := ⟨0, by omega⟩
  have find (h : 2 ≤ d) : ∃ y, -(d:ℤ) < R y u₀ ∧ R y u₀ < (d:ℤ) := by
    by_contra! h'
    have bound' : ∀ y, (d:ℤ) * d ≤ R u₀ y * R u₀ y := by
      intro y
      rw [sy]
      by_cases e : -(d:ℤ) < R y u₀
      · have := h' y e; nlinarith
      · nlinarith
    have hsum := sum_le_sum (s := univ) (fun y _ => bound' y)
    rw [inner, diag, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have gt : (d:ℤ) < (d:ℤ) * (d:ℤ) := by nlinarith
    exact (not_lt_of_ge hsum) (mul_lt_mul_of_pos_left gt (by omega))
  by_cases pick : ∃ (x y : Fin n) (t : ℤ), (t = 1 ∨ t = -1) ∧ R x x + t * R y x = 2
  case neg =>
    have skip (x y : Fin n) : R x y ≠ (d:ℤ) - 2 ∧ R x y ≠ 2 - (d:ℤ) :=
      ⟨fun h => pick ⟨y, x, -1, Or.inr rfl, by rw [diag]; omega⟩,
       fun h => pick ⟨y, x, 1, Or.inl rfl, by rw [diag]; omega⟩⟩
    have low : 2 ≤ d := by
      by_contra h
      exact pick ⟨u₀, u₀, 1, Or.inl rfl, by rw [diag]; omega⟩
    obtain ⟨y, lt, gt⟩ := find low
    have p := parity y u₀
    have q := skip y u₀
    rcases (show d = 4 ∨ d = 5 ∨ d = 6 by omega) with rfl | rfl | rfl
    · exact four_disjoint A R kernel f idem mem (fun x z => by
        have := bound x z; have := skip x z; have := parity x z; omega)
    · exact (five_pair R diag sy inner mod4 (fun x z => by
        have := bound x z; have := skip x z; have := parity x z; omega)
        u₀ y (by omega)).elim
    · obtain ⟨p, hn, odd, triple⟩ := side rfl
      exact (six_pair hn odd triple R diag sy inner mod4 (fun x z => by
        have := bound x z; have := skip x z; have := parity x z; omega) par f mem).elim
  obtain ⟨x, y, t, sign, relation⟩ := pick
  let u (z : Fin n) := R x z + t * R y z
  have residue (z : Fin n) : (4:ℤ) ∣ u z - 2 := by
    have := mod4 x y z t sign
    rw [relation] at this
    exact this

  have energy : ∑ z, u z * u z = ∑ _z : Fin n, (4:ℤ) := by
    have eq (z : Fin n) : u z * u z =
        R x z * R x z + R y z * R y z + 2 * t * (R y z * R x z) := by
      unfold u
      rcases sign with e | e <;> rw [e] <;> ring
    simp only [eq, sum_add_distrib, ← mul_sum, inner, diag, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [diag] at relation
    linear_combination 2 * (n : ℤ) * relation
  have lower (z : Fin n) : 4 ≤ u z * u z := by
    have h := residue z
    rcases (show u z ≤ -2 ∨ 2 ≤ u z by omega) with hz | hz <;> nlinarith
  have signs (z : Fin n) : u z = 2 ∨ u z = -2 := by
    have eq := (sum_eq_sum_iff_of_le (fun z _ => lower z)).mp energy.symm z (mem_univ z)
    have : (u z - 2) * (u z + 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h <;> omega
  refine ⟨fun z => u z / 2, fun z => by change u z / 2 = 1 ∨ u z / 2 = -1; have := signs z; omega, ?_⟩
  intro i
  have van : ∑ z, A i z * u z = 0 := by
    simp only [u, mul_add, mul_left_comm (A i _) t, sum_add_distrib, ← mul_sum, kernel,
      mul_zero, add_zero]
  have dbl : 2 * ∑ z, A i z * (u z / 2) = 0 := by
    rw [mul_sum, ← van]
    apply sum_congr rfl
    intro z _
    rw [mul_left_comm, show 2 * (u z / 2) = u z by have := signs z; omega]
  change ∑ z, A i z * (u z / 2) = 0
  omega

/-- Augment any eligible partial matrix while preserving its rows. -/
theorem keep_rows {n : ℕ} (div4 : 4 ∣ n) (d : ℕ) (hi : d ≤ 6)
    (side : d = 6 → ∃ k : ℕ, n = 4*k ∧ Odd k ∧ ¬ 3 ∣ k) {m : ℕ}
    (size : m + d = n) (A : Matrix (Fin m) (Fin n) ℤ)
    (pm : ∀ i j, A i j = 1 ∨ A i j = -1)
    (ortho : A * Aᵀ = (n:ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)) :
    ∃ (H : Matrix (Fin n) (Fin n) ℤ) (σ : Fin m ↪ Fin n),
      (∀ i z, H (σ i) z = A i z) ∧ (∀ i z, H i z = 1 ∨ H i z = -1) ∧
        H * Hᵀ = (n:ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  induction d generalizing m with
  | zero =>
    simp only [Nat.add_zero] at size
    subst m
    exact ⟨A, Function.Embedding.refl _, fun _ _ => rfl, pm, ortho⟩
  | succ d ih =>
    obtain ⟨a, signs, dot⟩ := fill_one size (Nat.succ_pos d) hi side div4 A pm ortho
    let T : Matrix (Fin (m + 1)) (Fin n) ℤ :=
      Fin.cons (α := fun _ => Fin n → ℤ) a (fun i => A i)
    have top (z : Fin n) : T 0 z = a z := rfl
    have below (i : Fin m) (z : Fin n) : T i.succ z = A i z := by simp [T]
    suffices h : (∀ i j, T i j = 1 ∨ T i j = -1) ∧
        T * Tᵀ = (n:ℤ) • (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) by
      obtain ⟨H, σ, incl, signsH, gramH⟩ :=
        ih (by omega) (by intro hd; omega) (m := m + 1) (by omega) T h.1 h.2
      let emb : Fin m ↪ Fin n :=
        ⟨fun i => σ i.succ, fun _ _ eq => Fin.succ_inj.mp (σ.injective eq)⟩
      exact ⟨H, emb, fun i z => (incl i.succ z).trans (below i z), signsH, gramH⟩
    constructor
    · intro i j
      cases i using Fin.cases with
      | zero => exact signs j
      | succ i => rw [below]; exact pm i j
    · ext i j
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
      simp only [Matrix.transpose_apply]
      cases i using Fin.cases <;> cases j using Fin.cases
      · have unit (z : Fin n) : a z * a z = 1 := by
          rcases signs z with h | h <;> simp [h]
        simp [top, unit]
      · rename_i j
        simp only [top, below, Ne.symm (Fin.succ_ne_zero j), if_false, smul_zero]
        simpa only [mul_comm] using dot j
      · simp [below, top, dot]
      · rename_i i j
        simpa only [below, Fin.succ_inj, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.smul_apply, Matrix.one_apply] using congrFun (congrFun ortho i) j

theorem six_missing {p : ℕ} (odd : Odd p) (triple : ¬ 3 ∣ p) (big : 2 ≤ p)
    (A : Matrix (Fin (4*p - 6)) (Fin (4*p)) ℤ)
    (pm : ∀ i j, A i j = 1 ∨ A i j = -1)
    (ortho : A * Aᵀ = ((4*p:ℕ):ℤ) • (1 : Matrix (Fin (4*p - 6)) (Fin (4*p - 6)) ℤ)) :
    ∃ M, Hadamard.IsHadamard' (n := 4*p) M := by
  obtain ⟨H, _, _, signs, gram⟩ := keep_rows (dvd_mul_right 4 p) 6 le_rfl
    (fun _ => ⟨p, rfl, odd, triple⟩) (by omega) A pm ortho
  exact real_of_sign_gram (Fintype.card_fin _) H signs (by rw [Fintype.card_fin]; exact gram)

end Completion

theorem main : H1 → H2 → OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1.H1 := by
  intro h₁ h₂ k odd _ _ h4 h2 twin notpp tower spence family _ hm
  have hk : ¬ IsPrimePow k := fun h => notpp ⟨h, hm⟩
  by_cases factors : (∃ t w : ℕ, k = t*w ∧
      (t ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29,
        31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59,
        61, 63, 65, 67, 69, 71, 73, 75, 77, 79, 81, 83, 85, 87, 89} : Finset ℕ) ∨
        ∃ i j l : ℕ, t = 2 * (2^i * 10^j * 26^l) + 1) ∧
      w ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29,
        31, 33, 37, 39, 41, 43, 45, 49, 51, 55, 57, 61, 63, 69, 75,
        79, 85, 87, 91, 97} : Finset ℕ))
  · obtain ⟨t, w, eq, ht, hw⟩ := factors
    exact from_factors (by omega) eq ht hw
  by_cases h3 : 3 ∣ k
  · by_cases lo : k < 537
    · exact small_matrix (by omega) (Or.inl lo) hm hk h4 h2
    obtain ⟨A, pm, gram⟩ := h₁ k (by omega) hm h3 hk h4 h2 twin tower spence family factors
    obtain ⟨H, _, _, signs, prod⟩ := keep_rows (dvd_mul_right 4 k) 5 (by omega)
      (by intro h; omega) (by omega) A pm gram
    exact real_of_sign_gram (Fintype.card_fin _) H signs (by rw [Fintype.card_fin]; exact prod)
  · by_cases lo : k < 721
    · exact small_matrix lo (Or.inr h3) hm hk h4 h2
    obtain ⟨A, pm, gram⟩ := h₂ k (by omega) hm h3 hk h4 h2 twin tower spence family factors
    exact six_missing odd h3 (by omega) A pm gram

end OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H1_R1
