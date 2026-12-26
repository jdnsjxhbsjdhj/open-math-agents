import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H2_R1

-- Reduction Hadamard.HadamardConjecture.R1.H3.R1.H3.R3.H2.R1.H2.R1.H2.R1.H1.R1 of step Hadamard.HadamardConjecture.R1.H3.R1.H3.R3.H2.R1.H2.R1.H2.R1.H1
-- Credit: @oskarssarns

namespace OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1

/- Prime indices in the punctured-code problem.
Supply explicit matrices in the interval [251,500). For larger primes we
only ask for 4k-3 mutually orthogonal sign rows. The completion argument
constructs each new row using two columns of the residual Gram matrix.

For the cyclic tests we evaluate the sequences as signed polynomials at
a large integer. Multiplication modulo B^n-1 packs the correlations, and
a uniform bound on the coefficients rules out any ambiguity. -/

open Matrix Finset
open scoped Matrix
open OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H2_R1

/-- The remaining primes congruent to 3 modulo 8, with three rows left free. -/
def H1 : Prop :=
  ∀ k : ℕ, 500 ≤ k → k.Prime →
    ¬ IsPrimePow (4 * k - 1) → ¬ IsPrimePow (2 * k - 1) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ IsPrimePow (q + 2) ∧ q % 4 = 1 ∧ 4 * k = (q + 1) ^ 2) →
    (¬ ∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4 * k = q ^ t * (q + 1)) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧
      (Nat.Prime (q ^ 2 + q + 1) ∨ IsPrimePow (2 * (q ^ 2 + q + 1) + 1)) ∧ k = q ^ 2 + q + 1) →
    (¬ ∃ m : ℕ, ¬ 8 ∣ m ∧ 4 * k = 2 * (5 * 9 ^ m + 1)) → k ≠ 643 →
    k % 8 = 3 →
    ∃ A : Matrix (Fin (4 * k - 3)) (Fin (4 * k)) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A * A.transpose = (↑(4 * k) : ℤ) • 1

/-- The remaining primes congruent to 7 modulo 8, with three rows left free. -/
def H2 : Prop :=
  ∀ k : ℕ, 500 ≤ k → k.Prime →
    ¬ IsPrimePow (4 * k - 1) → ¬ IsPrimePow (2 * k - 1) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ IsPrimePow (q + 2) ∧ q % 4 = 1 ∧ 4 * k = (q + 1) ^ 2) →
    (¬ ∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4 * k = q ^ t * (q + 1)) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧
      (Nat.Prime (q ^ 2 + q + 1) ∨ IsPrimePow (2 * (q ^ 2 + q + 1) + 1)) ∧ k = q ^ 2 + q + 1) →
    (¬ ∃ m : ℕ, ¬ 8 ∣ m ∧ 4 * k = 2 * (5 * 9 ^ m + 1)) → k ≠ 643 →
    k % 8 = 7 →
    ∃ A : Matrix (Fin (4 * k - 3)) (Fin (4 * k)) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A * A.transpose = (↑(4 * k) : ℤ) • 1

/-- Normalize on one coordinate, discard this coordinate and any one column.
Every retained pair differs in exactly 2k positions. -/
theorem puncture {k : ℕ} (hk : 0 < k) (H : ∃ M, Hadamard.IsHadamard' (n := 4 * k) M) :
    ∃ c : Fin (4 * k - 1) → Fin (4 * k - 1) → Bool, ∀ i j, i ≠ j →
      2 * k ≤ (univ.filter fun x => c i x ≠ c j x).card := by
  classical
  obtain ⟨M, h⟩ := H
  let e := Fintype.equivOfCardEq (α := Option (Fin (4 * k - 1))) (β := Fin (4 * k))
    (by rw [Fintype.card_option, Fintype.card_fin, Fintype.card_fin]; omega)
  let a := fun i : Fin (4 * k - 1) => e (some i)
  let f := fun (i : Fin (4 * k - 1)) (x : Fin (4 * k)) => M (e none) (a i) * M x (a i)
  have pm (i x) : f i x = 1 ∨ f i x = -1 := by
    have hu := h.1 (e none) (a i)
    have hv := h.1 x (a i)
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> norm_num [f, hu, hv]
  have first (i) : f i (e none) = 1 := by
    have hu := h.1 (e none) (a i)
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with hu | hu <;> norm_num [f, hu]
  let c := fun i x => decide (f i (a x) = 1)
  refine ⟨c, ?_⟩
  intro i j hij
  have ne : a i ≠ a j := fun H => hij (Option.some.inj (e.injective H))
  have raw : ∑ x, M x (a i) * M x (a j) = 0 := by
    simpa [Matrix.mul_apply, Matrix.natCast_apply, ne] using congrFun (congrFun h.2 (a i)) (a j)
  have dot : ∑ x, f i x * f j x = 0 := by
    simp only [f, mul_mul_mul_comm (M (e none) (a i)) _ (M (e none) (a j)), ← mul_sum,
      raw, mul_zero]
  rw [← Equiv.sum_comp e, Fintype.sum_option, first, first, one_mul] at dot
  have term (x) : (if c i x ≠ c j x then (1:ℝ) else 0) * 2 =
      1 - f i (a x) * f j (a x) := by
    rcases pm i (a x) with u | u <;> rcases pm j (a x) with v | v <;> norm_num [c, u, v]
  have card : ((univ.filter fun x => c i x ≠ c j x).card : ℝ) * 2 = (4 * k : ℕ) := by
    rw [natCast_card_filter, sum_mul, sum_congr rfl (fun x _ => term x), sum_sub_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub (by omega : 1 ≤ 4 * k), Nat.cast_one]
    change 1 + ∑ x, f i (a x) * f j (a x) = 0 at dot
    linarith
  have eq : (univ.filter fun x => c i x ≠ c j x).card * 2 = 4 * k := by exact_mod_cast card
  omega

section Completion

/-- Two columns of the residual Gram matrix give the next sign row.
For deficit one the two columns can coincide. -/
theorem fill_one {m n d : ℕ} (size : m + d = n) (lo : 1 ≤ d) (hi : d ≤ 3)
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

  let x : Fin n := ⟨0, by omega⟩
  have pick : ∃ (y : Fin n) (t : ℤ), (t = 1 ∨ t = -1) ∧ R x x + t * R y x = 2 := by
    by_cases one : d = 1
    · exact ⟨x, 1, Or.inl rfl, by rw [diag, one]; norm_num⟩
    have find : ∃ y, -(d:ℤ) < R y x ∧ R y x < (d:ℤ) := by
      by_contra! h
      have bound : ∀ y, (d:ℤ) * d ≤ R x y * R x y := by
        intro y
        have hsym : R y x = R x y := by
          exact congrFun (congrFun sym x) y
        have alt : R x y ≤ -(d:ℤ) ∨ (d:ℤ) ≤ R x y := by specialize h y; omega
        rcases alt with a | a <;> nlinarith
      have hsum := sum_le_sum (s := univ) (fun y _ => bound y)
      rw [inner, diag, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      rcases (show d = 2 ∨ d = 3 by omega) with rfl | rfl <;> norm_num at hsum <;> omega
    obtain ⟨y, lt, gt⟩ := find
    have parity := diff y y x
    rw [diag] at parity
    by_cases eq : R y x = 1
    · exact ⟨y, -1, Or.inr rfl, by rw [diag, eq]; omega⟩
    · exact ⟨y, 1, Or.inl rfl, by rw [diag, one_mul]; omega⟩
  obtain ⟨y, t, sign, relation⟩ := pick
  let u (z : Fin n) := R x z + t * R y z
  have residue (z : Fin n) : (4:ℤ) ∣ u z - 2 := by
    change (4:ℤ) ∣ R x z + t * R y z - 2
    rw [← relation]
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

/-- With one, two or three rows still needed, augment the original rows. -/
theorem finish {n : ℕ} (div4 : 4 ∣ n) (d : ℕ) (hi : d ≤ 3) {m : ℕ}
    (size : m + d = n) (A : Matrix (Fin m) (Fin n) ℤ)
    (pm : ∀ i j, A i j = 1 ∨ A i j = -1)
    (ortho : A * Aᵀ = (n:ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)) :
    ∃ M, Hadamard.IsHadamard' (n := n) M := by
  induction d generalizing m with
  | zero =>
    simp only [Nat.add_zero] at size
    subst m
    exact real_of_sign_gram (Fintype.card_fin n) A pm (by rw [Fintype.card_fin]; exact ortho)
  | succ d ih =>
    obtain ⟨a, signs, dot⟩ := fill_one size (Nat.succ_pos d) hi div4 A pm ortho
    let T : Matrix (Fin (m + 1)) (Fin n) ℤ :=
      Fin.cons (α := fun _ => Fin n → ℤ) a (fun i => A i)
    have top (z : Fin n) : T 0 z = a z := rfl
    have below (i : Fin m) (z : Fin n) : T i.succ z = A i z := by simp [T]
    refine ih (by omega) (m := m + 1) (by omega) T ?_ ?_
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

theorem three_missing {n : ℕ} (h : 4 ∣ n) (hn : 4 ≤ n)
    (A : Matrix (Fin (n - 3)) (Fin n) ℤ)
    (pm : ∀ i j, A i j = 1 ∨ A i j = -1)
    (ortho : A * Aᵀ = (n:ℤ) • (1 : Matrix (Fin (n-3)) (Fin (n-3)) ℤ)) :
    ∃ M, Hadamard.IsHadamard' (n := n) M :=
  finish h 3 le_rfl (by omega) A pm ortho

end Completion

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

/-- All the cyclic correlations of two sequences occur in one product. -/
theorem cyclic_product [NeZero n] (f g : Fin n → ℤ) :
    (∑ x, f x * B ^ (-x).val) * (∑ y, g y * B ^ y.val) ≡
      ∑ s, (∑ x, f x * g (x + s)) * B ^ s.val [ZMOD B ^ n - 1] := by
  simp only [sum_mul]
  rw [Finset.sum_comm (f := fun s x : Fin n => f x * g (x + s) * B ^ s.val)]
  apply Int.ModEq.sum
  intro x _
  rw [mul_sum, ← Equiv.sum_comp (Equiv.addLeft x)]
  apply Int.ModEq.sum
  intro s _
  rw [Equiv.coe_addLeft, mul_mul_mul_comm]
  have h := (cyclic_pow B (-x) (x + s)).mul_left (f x * g (x + s))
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
theorem packed_correlations [NeZero n] {I : Type} [Fintype I]
    (size : 2 * (Fintype.card I : ℤ) * n + 2 ≤ B)
    (f g : I → Fin n → ℤ) (pm : ∀ i x, f i x = 1 ∨ f i x = -1)
    (pm' : ∀ i x, g i x = 1 ∨ g i x = -1)
    (t : Fin n → ℤ) (small : ∀ s, |t s| ≤ (Fintype.card I : ℤ) * n)
    (test : (∑ i, (∑ x, f i x * B ^ (-x).val) * (∑ x, g i x * B ^ x.val)) %
      (B ^ n - 1) = (∑ s, t s * B ^ s.val) % (B ^ n - 1)) (s : Fin n) :
    (∑ i, ∑ x, f i x * g i (x + s)) = t s := by
  let c (u : Fin n) := ∑ i, ∑ x, f i x * g i (x + u)
  have hc (u : Fin n) : |c u| ≤ (Fintype.card I : ℤ) * n := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    calc
      _ ≤ ∑ _ : I, ∑ _ : Fin n, (1 : ℤ) := by
        refine sum_le_sum fun i _ => le_trans (abs_sum_le_sum_abs _ _) ?_
        refine sum_le_sum fun x _ => ?_
        rcases pm i x with h | h <;> rcases pm' i (x + u) with g | g <;> simp [h, g]
      _ = _ := by simp
  have cmp : (∑ u, c u * B ^ u.val) ≡ ∑ u, t u * B ^ u.val [ZMOD B ^ n - 1] := by
    have eq (u : Fin n) : c u * B ^ u.val =
        ∑ i, (∑ x, f i x * g i (x + u)) * B ^ u.val := sum_mul _ _ _
    simp only [eq]
    rw [Finset.sum_comm]
    exact (Int.ModEq.sum (fun i _ => cyclic_product B (f i) (g i))).symm.trans test
  rw [mul_assoc] at size
  have nn := mul_nonneg (Nat.cast_nonneg (Fintype.card I) : (0:ℤ) ≤ _) (Nat.cast_nonneg n)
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

/-- A mask uses bit x for the negative sign at position x. -/
theorem fast_matrix {n : ℕ} [NeZero n] (small : 8 * n + 2 ≤ 16384)
    (border : Bool) (b : Fin 4 → ℕ)
    (test : let f (i : Fin 4) (x : Fin n) : ℤ := if (b i).testBit x.val then -1 else 1
            (∑ i, (∑ x, f i x * (16384:ℤ) ^ (-x).val) * (∑ x, f i x * (16384:ℤ) ^ x.val)) %
              ((16384:ℤ) ^ n - 1) =
            (∑ s : Fin n, (if s = 0 then 4 * (n:ℤ) else if border then -4 else 0) *
              (16384:ℤ) ^ s.val) % ((16384:ℤ) ^ n - 1))
    (sums : border = true → ∀ i : Fin 4,
      (∑ x : Fin n, if (b i).testBit x.val then (-1:ℤ) else 1) = if i = 3 then 2 else 0) :
    ∃ M, Hadamard.IsHadamard' (n := 4 * (n + if border then 1 else 0)) M := by
  let f (i : Fin 4) (x : Fin n) : ℤ := if (b i).testBit x.val then -1 else 1
  let t (s : Fin n) : ℤ := if s = 0 then 4 * (n:ℤ) else if border then -4 else 0
  have pm (i x) : f i x = 1 ∨ f i x = -1 := by
    simp only [f]
    split <;> simp
  have limit (s : Fin n) : |t s| ≤ 4 * (n:ℤ) := by
    have := NeZero.pos n
    unfold t
    split_ifs <;> rw [abs_le] <;> omega
  have checks := packed_correlations 16384 (by rw [Fintype.card_fin]; push_cast; omega) f f pm pm t limit test
  rw [← Fintype.card_fin n]
  refine four_blocks border (f 0) (f 1) (f 2) (f 3)
    (fun x => ⟨pm 0 x, pm 1 x, pm 2 x, pm 3 x⟩) ?_ ?_
  · intro s hs
    simpa only [Fin.sum_univ_four, t, if_neg hs] using checks s
  · intro h
    exact ⟨sums h 0, sums h 1, sums h 2, sums h 3⟩

/-- For a product of groups, pack the cyclic coordinate. The remaining
coordinate of the shift is checked explicitly. -/
theorem product_check {n : ℕ} [NeZero n] {U Q : Type} [Fintype U]
    [AddCommGroup U] [DecidableEq U] [AddCommGroup Q] [DecidableEq Q]
    (p : U × Fin n → Q) (b : ℕ)
    (small : 8 * Fintype.card U * n + 2 ≤ 16384)
    (ble : b ≤ 4 * Fintype.card U * n)
    (f : Fin 4 → U × Fin n → ℤ)
    (pm : ∀ i x, f i x = 1 ∨ f i x = -1)
    (test : ∀ a : U,
      (∑ i, ∑ u, (∑ x : Fin n, f i (u, x) * (16384:ℤ) ^ (-x).val) *
        (∑ y : Fin n, f i (u + a, y) * (16384:ℤ) ^ y.val)) % ((16384:ℤ) ^ n - 1) =
      (∑ s : Fin n, (if a = 0 ∧ s = 0 then 4 * (Fintype.card U : ℤ) * n
          else if p (a, s) = 0 then -(b:ℤ) else 4) * (16384:ℤ) ^ s.val) %
          ((16384:ℤ) ^ n - 1)) (d : U × Fin n) (hd : d ≠ 0) :
    (∑ i, ∑ x, f i x * f i (x+d)) = if p d = 0 then -(b:ℤ) else 4 := by
  obtain ⟨a, s⟩ := d
  let L (w : Fin 4 × U) (x : Fin n) := f w.1 (w.2, x)
  let R (w : Fin 4 × U) (x : Fin n) := f w.1 (w.2 + a, x)
  let t (j : Fin n) : ℤ := if a = 0 ∧ j = 0 then 4 * (Fintype.card U : ℤ) * n
      else if p (a, j) = 0 then -(b:ℤ) else 4
  have bound : 2 * (Fintype.card (Fin 4 × U) : ℤ) * n + 2 ≤ 16384 := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    exact_mod_cast (show 2 * (4 * Fintype.card U) * n + 2 ≤ 16384 by
      simpa only [← mul_assoc, show (2:ℕ) * 4 = 8 by rfl] using small)
  have lim (j : Fin n) : |t j| ≤ (Fintype.card (Fin 4 × U) : ℤ) * n := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    have pos : 4 ≤ 4 * (Fintype.card U : ℤ) * n := by
      have := Fintype.card_pos (α := U)
      have := NeZero.pos n
      exact_mod_cast (show 4 ≤ 4 * Fintype.card U * n from
        le_trans (Nat.le_mul_of_pos_right _ (Fintype.card_pos (α := U)))
          (Nat.le_mul_of_pos_right _ (NeZero.pos n)))
    have h : (b:ℤ) ≤ 4 * (Fintype.card U : ℤ) * n := by exact_mod_cast ble
    unfold t
    split_ifs <;> rw [abs_le] <;> omega
  have val := packed_correlations 16384 bound L R (fun i x => pm _ _) (fun i x => pm _ _)
    t lim (by simpa only [Fintype.sum_prod_type, L, R, t] using test a) s
  have ne : ¬ (a = 0 ∧ s = 0) := fun h => hd (Prod.ext h.1 h.2)
  simpa only [Fintype.sum_prod_type, Prod.mk_add_mk, L, R, t, if_neg ne] using val

-- Source: https://hexagonmath.org/pdf/2611.00637v1 (equation (1), Theorem 5, Appendix A).
-- The proof below checks the lifted row products directly over the integers.
-- The inner array adapts the calculation in the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/355355
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/431e26878ca7fa39480d0c0a6bf6598f99a9e80a/proofs/Hadamard.HadamardConjecture.variants.first_cases.lean (via LTS Wiki)
-- Credit: @koolkao for the integer constructions, correlation checks and sequence data.
/- The core is the Goethals–Seidel array in equation (1) of the source.
The two matrices on the quotient give the new rows and columns. Checking
the three smaller Gram products and one cross product suffices. -/
set_option maxHeartbeats 5500000 in
theorem framed {G Q Z : Type}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup Q] [Fintype Q]
    [DecidableEq Q] [Fintype Z] {b : ℕ}
    (p : G →+ Q) (e : Q × Z ≃ G) (he : ∀ u z, p (e (u,z)) = u)
    (f : Fin 4 → G → ℤ) (β : Fin 4 → Q → ℤ)
    (C : Fin b → Fin b → ℤ) (D E : Fin b → Fin 4 → Q → ℤ)
    (pm : ∀ i x, f i x = 1 ∨ f i x = -1)
    (cp : ∀ i j, C i j = 1 ∨ C i j = -1)
    (dp : ∀ j i x, D j i x = 1 ∨ D j i x = -1)
    (ep : ∀ j i x, E j i x = 1 ∨ E j i x = -1)
    (ac : ∀ s : G, s ≠ 0 → (∑ i, ∑ x, f i x * f i (x + s)) =
      if p s = 0 then -(b:ℤ) else 4)
    (fib : ∀ i u, ∑ z, f i (e (u, z)) = β i u)
    (cc : ∀ i j, (∑ l, C i l * C j l) = if i = j then (b:ℤ) else 0)
    (dd : ∀ i j x y, (∑ l, D l i x * D l j y) =
      if i = j then (if x = y then (b:ℤ) else -4) else 0)
    (ee : ∀ i j, (∑ l, ∑ u, E i l u * E j l u) =
      if i = j then 4 * (Fintype.card Q : ℤ) else 0)
    (cross :
      let qBlock (a b c d : Q → ℤ) : Fin 4 → Fin 4 → Q → Q → ℤ :=
        ![![fun x z => a (z + -x), fun x z => b (-z + -x), fun x z => c (-z + -x), fun x z => d (-z + -x)],
          ![fun x z => -b (-z + -x), fun x z => a (z + -x), fun x z => d (z + x), fun x z => -c (z + x)],
          ![fun x z => -c (-z + -x), fun x z => -d (z + x), fun x z => a (z + -x), fun x z => b (z + x)],
          ![fun x z => -d (-z + -x), fun x z => c (z + x), fun x z => -b (z + x), fun x z => a (z + -x)]]
      ∀ j i x, (∑ l, D l i x * C j l) +
        (∑ k, ∑ z, qBlock (β 0) (β 1) (β 2) (β 3) i k x z * E j k z) = 0) :
    ∃ M, Hadamard.IsHadamard' (n := b + 4 * Fintype.card G) M := by

  have shift (i : Fin 4) (x : G) (F : Q → ℤ) :
      (∑ z, f i (z + x) * F (p z)) = ∑ u, β i (u + p x) * F u := by
    calc
      _ = ∑ w, f i w * F (p w - p x) := by
        refine Fintype.sum_equiv (Equiv.addRight x) _ _ (fun z => ?_)
        simp
      _ = ∑ u, β i u * F (u - p x) := by
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        exact sum_congr rfl fun u _ => by simp only [he, ← sum_mul, fib]
      _ = _ := by
        symm
        refine Fintype.sum_equiv (Equiv.addRight (p x)) _ _ (fun u => ?_)
        simp
  have reflect (i : Fin 4) (x : G) (F : Q → ℤ) :
      (∑ z, f i (-z + x) * F (p z)) = ∑ u, β i (-u + p x) * F u := by
    rw [← Equiv.sum_comp (Equiv.neg G), ← Equiv.sum_comp (Equiv.neg Q)]
    simpa only [Equiv.neg_apply, neg_neg, map_neg] using shift i x (fun u => F (-u))
  have liftSum (F : Q → ℤ) : (∑ x, F (p x)) = (Fintype.card Z : ℤ) * ∑ u, F u := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, mul_sum]
    simp only [he, sum_const, card_univ, nsmul_eq_mul]
  have cg : Fintype.card G = Fintype.card Q * Fintype.card Z :=
    (Fintype.card_congr e).symm.trans (Fintype.card_prod Q Z)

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

  have autocorr_neg (f : G → ℤ) (s : G) : corr f f (-s) = corr f f s := by
    rw [← corr_swap]

  let gsV (a b c d : G → ℤ) : Fin 4 → Fin 4 → G → G → ℤ :=
    ![![fun x z => a (z + -x), fun x z => b (-z + -x), fun x z => c (-z + -x), fun x z => d (-z + -x)],
      ![fun x z => -b (-z + -x), fun x z => a (z + -x), fun x z => d (z + x), fun x z => -c (z + x)],
      ![fun x z => -c (-z + -x), fun x z => -d (z + x), fun x z => a (z + -x), fun x z => b (z + x)],
      ![fun x z => -d (-z + -x), fun x z => c (z + x), fun x z => -b (z + x), fun x z => a (z + -x)]]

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

  let T := gsV (f 0) (f 1) (f 2) (f 3)
  have tp (i k : Fin 4) (x z : G) : T i k x z = 1 ∨ T i k x z = -1 := by
    have sa := pm 0 (z + -x)
    have sb := pm 1 (-z + -x)
    have sc := pm 2 (-z + -x)
    have sd := pm 3 (-z + -x)
    have sb' := pm 1 (z + x)
    have sc' := pm 2 (z + x)
    have sd' := pm 3 (z + x)
    fin_cases i <;> fin_cases k <;> simp [T, gsV] <;> omega
  have mix (i : Fin 4) (x : G) (j : Fin b) :
      (∑ l, D l i (p x) * C j l) + (∑ k, ∑ z, T i k x z * E j k (p z)) = 0 := by
    have key := cross j i (p x)
    fin_cases i <;>
      simpa only [T, gsV, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val, neg_mul, sum_neg_distrib, shift, reflect, map_neg] using key

  have times (s : G) : (∑ i, ∑ z, f i z * f i (z + s)) =
      if s = 0 then 4 * (Fintype.card G : ℤ) else if p s = 0 then -(b:ℤ) else 4 := by
    by_cases h : s = 0
    · subst s
      have unit (i z) : f i z * f i z = 1 := by rcases pm i z with u | u <;> simp [u]
      simp [unit]
    · simpa only [if_neg h] using ac s h
  have prod (i j : Fin 4) (x y : G) :
      (∑ k, ∑ z, T i k x z * T j k y z) =
        if i = j then (if x = y then 4 * (Fintype.card G : ℤ)
          else if p x = p y then -(b:ℤ) else 4) else 0 := by
    unfold T
    rw [gsV_prod]
    have h := times (-1 • y + x)
    simp only [Fin.sum_univ_four] at h
    unfold corr
    rw [h]
    simp only [neg_one_zsmul, neg_add_eq_sub, map_sub, sub_eq_zero]
  let H : Matrix (Fin b ⊕ Fin 4 × G) (Fin b ⊕ Fin 4 × G) ℤ := fun i j =>
    match i, j with
    | .inl r, .inl l => C r l
    | .inl r, .inr kz => E r kz.1 (p kz.2)
    | .inr ix, .inl l => D l ix.1 (p ix.2)
    | .inr ix, .inr kz => T ix.1 kz.1 ix.2 kz.2
  have card : Fintype.card (Fin b ⊕ Fin 4 × G) = b + 4 * Fintype.card G := by simp
  refine real_of_sign_gram card H ?_ ?_
  · rintro (r | ⟨i,x⟩) (l | ⟨k,z⟩)
    · exact cp _ _
    · exact ep _ _ _
    · exact dp _ _ _
    · exact tp _ _ _ _
  · rw [card]
    ext (r | ⟨i,x⟩) (l | ⟨j,y⟩) <;> rw [Matrix.mul_apply] <;>
      simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        Fintype.sum_sum_type, Fintype.sum_prod_type, smul_eq_mul] <;>
      simp only [H, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, if_false, mul_zero]
    · have h (k : Fin 4) := liftSum (fun u => E r k u * E l k u)
      simp only [h, ← mul_sum, ee, cc]
      by_cases hl : r = l <;> simp [hl, cg]
      ring
    · simpa only [mul_comm] using mix j y r
    · exact mix i x l
    · rw [dd, prod]
      by_cases hij : i = j
      · subst j
        by_cases hxy : x = y
        · subst y
          simp
        · by_cases eq : p x = p y <;> simp [hxy, eq]
      · simp [hij]

-- Source: https://arxiv.org/abs/1301.3671 (§3.2, first orbit family, multiplier order 5).
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem order1004 : ∃ M, Hadamard.IsHadamard' (n := 1004) M :=
  fast_matrix (n := 251) (by decide) false
    ![0x1dfa2f73f4e7a02f51e0604652793659508b305c59d7d0eb6389e2a948fef4,
      0x122b5347306ac6dc9a7f3dc824629beb53d6c0706b22a686ba9df0c45af0844,
      0xa4e80c7c43c3212edfbbb2a66d20295ba66382724b29960817e13404f6ae56,
      0x64a238ec30c78363f28e2410c8add02a43d075c993a877fb32ab3c14a6981ac]
    (by decide +kernel) (by simp)

-- Source: https://hexagonmath.org/pdf/2611.00637v1 (Appendix A, Tables A1 and A2).
-- For A1 expand the orbits using the listed primitive roots.
-- For A2 put the sequence of sum 2 last. Bit zero denotes position zero.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem order1132 : ∃ M, Hadamard.IsHadamard' (n := 1132) M :=
  fast_matrix (n := 283) (by decide) false
    ![0x2ae58b59a137a99346b9965b6179e3c200dc46408692a8735a3e0755184944cf7bb2f4,
      0x71c858e3189a9e427e6e1aa8b2cde6949f054962e840072ef807820591aa5fb99f5a14c,
      0x3ce056980a970ce2ac3b89c0891849e88b173dd4686cffb36e83a10b837da8035e4725a,
      0x133645529084b7ca79f5aa6df4c19ebdbd11098d3634177891f89ab00c15c85f2be0b8e]
    (by decide +kernel) (by simp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem order1244 : ∃ M, Hadamard.IsHadamard' (n := 1244) M :=
  fast_matrix (n := 311) (by decide) false
    ![0x5ae575a42ac8fb0e89661029524bb93b37298d1f080ea21f187bc6a02c8df61013a1d15c961d6e,
      0x5e6477ba0b075b0f591fc1534e0a342e9a74f50dbae11a020483d989883128f69b13b8e84b1567,
      0x7b5f30fcad683fa6a2d62cee00ade14130188f5ea8920483c5398cf764a3676c84a8a34c1c982c,
      0x334611670370682d2ccfea4f229f3a3ec64513ed61932367bd554bff214cf58611a96f5f5c3c]
    (by decide +kernel) (by simp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem order1676 : ∃ M, Hadamard.IsHadamard' (n := 1676) M :=
  fast_matrix (n := 418) (by decide) true
    ![0x260fa343383a6bc50d37f12a4877cab7a954171389b71708ec3b8c5c76fc7f66639cadfd04fe5ac232122e596f9c0924353a05e68,
      0x2161b2e5192ff3053d358529481f5b46097537c4cd077383f8a96e645e280c6eabddfcd92ffcdda62216274c7fd4b30443550786a,
      0x2441b758bb3f7397db39d72903c67a0e0a5a5751ed03ce09ec295c9652fa1ca573ecb4d9009c1c862ebba558bfee44083155cc5e9,
      0x2471b6f0493bb3156875d469014b5a020e7063c1dd0326d3ede95e351e790cadfe9cb0d92aa8d8b62e1377587fe4e7441251c6d3b]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem order1772 : ∃ M, Hadamard.IsHadamard' (n := 1772) M :=
  fast_matrix (n := 442) (by decide) true
    ![0x27aa14c59df702b87698268de792c0072504d9860d75f7b7a76615ee2fc203689df139bff13e140a7c330bd684ba326e6ce3eb81b0bacc2,
      0xb6416a6b05db65c1cdf17fdf5389cadfeb8db9c021d9b2f457d715a03989841b596997dc32e3d48e8b540c2af9e348e07788330b6cc604,
      0x926fcfe061d2a52982a9edbcc7875ecafcaeb68a6ed5e2d44403f5385c8a902f3db350ce999242868b8157cae1a9852c6f9c56dfe26271,
      0x274131458f3649bcd2a566096e92c2905556c4a305c7d4de8ef3952c7f6221bc89791be2743a86c31f54aff6d6e43e4858c543db11b98ef]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem order1948 : ∃ M, Hadamard.IsHadamard' (n := 1948) M :=
  fast_matrix (n := 487) (by decide) false
    ![0x6214b55564c358ddf21e26c78d2554046751c8ec61e1fad621ca010caad7a7b3381b2d984d49c9831d680a293d25029e7f86af92f84dd5bf7489b3c497,
      0x97558ee882adb3e6dcf96ea38561d21890fa0b93d22e488bdda39823211c90cc7a5ce5d0e00173f9c1ff182c31b6dab5a6e72fec6f22f5458235badd8,
      0x60778795a9cb47243b40a393a0c56764fe68171203d99113d752196f79e411ab18710234154d38e03602a5d267e9fb695386677f985a5c8755daa89a3f,
      0x20618799ad8d0e905f40b09084cb6b41e6ec4738c6db5483d950143757255ca80be204205345e8cb2060fdda6ec3fee5c328c76158987d8147dabb5a64]
    (by decide +kernel) (by simp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem order1964 : ∃ M, Hadamard.IsHadamard' (n := 1964) M :=
  fast_matrix (n := 491) (by decide) false
    ![0x668e0bcf630a4daa0265e0ad681d21bd711a3aec440159e8d9a44ec91d55c040b26f3ae5978887085864e09ab5a1ea251d63d7d67fc1de4d6674a4d2e8,
      0x10839da181caf3096adcf11d2666af3cb8c68109fd01eea32448029adcbe68faf7db839c328c4ff08895b2df514348f456453243a4a83231389c1bad58b,
      0x31c26f85a7f25a1a50fffbfbba02ab3528836684e805f22daa4752520d3a312aeed158f21993e15118a78f82338ba0f6d190078e4ca7c373e79251dca38,
      0x41715da3f5fe344b9216f4c020a4f318217c27ee5d101ac00aa979d9085791e45bb5c185ba4cd6f39b3c135f33aeceaeb63708f1a1a14eb41d8d88b416d]
    (by decide +kernel) (by simp)

-- Source: https://doi.org/10.1016/S0195-6698(05)80030-7 (Đoković, order 1852).
-- Numerical sets from https://github.com/cran/HadamardR/blob/master/R/sysdata.rda (SDS, N=463).
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem order1852 : ∃ M, Hadamard.IsHadamard' (n := 1852) M :=
  fast_matrix (n := 463) (by decide) false
    ![0x11919578697646e84d50622c1a0e9f8e53cb282e90b85f9a53441df29368b0ccc2b1fb8c991d535a88b169810b7fec53a291aa76948e09e0500,
      0x4bde2617741079c8944e8f8e45a08e6a9982f61e13d0fe4f4b891f242f628f787df5edcfd359bd22ed1a41ef01158f30c8084db8616e0afe7352,
      0x431f9f52ec151ca6c2d1448280a3e7b2263ed294fb4ae3b32fbc4bcf0377073dcb3a60de0fb8dcb3a918965812b5fa95760908cf2a0e41fe6732,
      0x6628c4956d60eed86e3466d169cf9f4b830329e79666a6fb1beaa201eabdfcbb06012d0ac52759ea137eba90cec8041a6dcaa0eed3591545ebb8]
    (by decide +kernel) (by simp)

-- Source: https://hexagonmath.org/pdf/2611.00637v1 (Appendix A, Table A2).
-- D and E are listed by column and row respectively, with low bit first here.
-- C is computed from the compressed core, then verified with the other data.
-- For order 1436 use Z/88 ≃ Z/8 × Z/11 via the two remainders.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem order1388 : ∃ M, Hadamard.IsHadamard' (n := 1388) M := by
  let p : (Fin 6 × Fin 57) →+ Fin 6 := AddMonoidHom.fst _ _
  let e : Fin 6 × Fin 57 ≃ (Fin 6 × Fin 57) := Equiv.refl _
  have he (u : Fin 6) (z : Fin 57) : p (e (u,z)) = u := rfl
  let idx (u : Fin 6) : ℕ := u.val
  let num (v : Fin 6) : ℕ := idx v
  let F : Fin 4 → ℕ :=
    ![0xc48c77664485fef9db31a9c5d005f3241ed28996d1d740c706d1bd4d7a93a2c0be25e922bb4857690aed3,
      0x1129c513c2fb4eb5db19c53c2a531936813db5816cd3a7eac7ce0700573f3a10118f27c63097073ae4765c,
      0x27ba2c765d10230b029c97e5f1831415e642b4d857920aeb31223dd29e1ba4cd2551ca3889bcca52ab8278,
      0x23e0e802cb197aeabd869a88f90a2510627921d97756342130787ef4c037aec109b1958e5b03520d7cd88f]
  let W : Fin 20 → ℕ :=
    ![0x4113,0xf72d3,0x6578e,0x95bbd,0x5a3b6,0x55c76,
      0x59499,0x56769,0xf1120,0xd2e0,0x99747,0x69b7b,
      0xcfda3,0xcf15c,0xc0fd0,0xc00ef,0x235f5,0x139ca,
      0x8363a,0x43a05]
  let X : Fin 20 → ℕ :=
    ![0x2cb1d6,0x659e32,0xcb2716,0x5968f2,0xb384da,0x6b896c,
      0x3a5b1a,0x3936ac,0xe252e6,0x1ec674,0xb0ed26,0x9719b4,
      0xd0ba5c,0x666c9c,0xa56378,0xc8d5b8,0x55c38e,0x8d5c4e,
      0x56356a,0x8eaaaa]
  let Y : Fin 20 → ℕ :=
    ![0x726356,0x8f4a72,0xd31c96,0x98e5b2,0x4d339a,0x9653ac,
      0x34de1a,0x596e2c,0x3992e6,0xc4b674,0x2e3d26,0x65c9b4,
      0xa564ce,0xc8d94e,0x6a54f8,0xb13978,0x1f855c,0xaaaa9c,
      0xe3872a,0x56a8ea]
  let sums : Fin 4 → Fin 6 → ℤ :=
    ![![1, 1, 1, 1, 1, 1],
      ![3, 1, 1, 3, 1, 1],
      ![5, 5, 3, 5, 3, 5],
      ![3, 3, 5, 5, 5, 3]]
  let f (i : Fin 4) (x : (Fin 6 × Fin 57)) : ℤ :=
    if (F i).testBit (idx x.1 * 57 + x.2.val) then -1 else 1
  let β (i : Fin 4) (v : Fin 6) : ℤ := sums i (Fin.ofNat 6 (num v))
  let C (i j : Fin 20) : ℤ := if (W i).testBit j.val then -1 else 1
  let D (j : Fin 20) (i : Fin 4) (v : Fin 6) : ℤ :=
    if (X j).testBit (i.val * 6 + num v) then -1 else 1
  let E (j : Fin 20) (i : Fin 4) (v : Fin 6) : ℤ :=
    if (Y j).testBit (i.val * 6 + num v) then -1 else 1
  have pm (i x) : f i x = 1 ∨ f i x = -1 := by unfold f; split <;> simp
  rw [show (1388:ℕ) = 20 + 4 * Fintype.card (Fin 6 × Fin 57) by simp]
  refine framed p e he f β C D E pm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j; unfold C; split <;> simp
  · intro j i v; unfold D; split <;> simp
  · intro j i v; unfold E; split <;> simp
  · exact product_check p 20 (by simp) (by simp) f pm (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem order1436 : ∃ M, Hadamard.IsHadamard' (n := 1436) M := by
  let p : ((Fin 2 × Fin 2) × Fin 88) →+ ((Fin 2 × Fin 2) × Fin 2) :=
    { toFun := fun x => (x.1, ⟨x.2.val % 2, by omega⟩)
      map_zero' := rfl
      map_add' := by
        intro x y
        apply Prod.ext
        · rfl
        · apply Fin.ext
          change (x.2 + y.2).val % 2 = ((⟨x.2.val % 2, by omega⟩ : Fin 2) + ⟨y.2.val % 2, by omega⟩).val
          rw [Fin.val_add, Fin.val_add]
          dsimp
          omega }
  let e : ((Fin 2 × Fin 2) × Fin 2) × Fin 44 ≃ ((Fin 2 × Fin 2) × Fin 88) :=
    { toFun := fun w => (w.1.1, ⟨w.2.val * 2 + w.1.2.val, by omega⟩)
      invFun := fun x => ((x.1, ⟨x.2.val % 2, by omega⟩), ⟨x.2.val / 2, by omega⟩)
      left_inv := by
        rintro ⟨⟨u,i⟩,j⟩
        refine Prod.ext (Prod.ext rfl (Fin.ext ?_)) (Fin.ext ?_)
        · change (j.val * 2 + i.val) % 2 = i.val
          omega
        · change (j.val * 2 + i.val) / 2 = j.val
          omega
      right_inv := by
        rintro ⟨u,j⟩
        exact Prod.ext rfl (Fin.ext (by dsimp; omega)) }
  have he (u : ((Fin 2 × Fin 2) × Fin 2)) (z : Fin 44) : p (e (u,z)) = u := by
    refine Prod.ext rfl (Fin.ext ?_)
    change (z.val * 2 + u.2.val) % 2 = u.2.val
    omega
  let idx (u : (Fin 2 × Fin 2)) : ℕ := 2 * u.1.val + u.2.val
  let num (v : ((Fin 2 × Fin 2) × Fin 2)) : ℕ := 2 * idx v.1 + v.2.val
  let F : Fin 4 → ℕ :=
    ![0xeae444f04e58da623c76d7fef054e4da5ccc76286ac3e6e84cfc4254d66e307adb133dbd09b7b1239bc5872e,
      0x6a45c4300e8959a3bcf7168483a2d660f7b5c59299f0fcd352a6181fcf352a6180e7c849bd0304d62e31729b,
      0x7778dd2d139446bee1ea0b0a25a450eef93bc3dc9f771837b642fcfb2bd1ce8d650926a753edfa3ac0df9c75,
      0x5b54f5013fa86892cdc62689a623d3ed7ab8401f14f5230c897947d012eab5be5f2d23836749df0fe5aba141]
  let W : Fin 28 → ℕ :=
    ![0x5992071,0xc4c443c,0x176102b,0xb10c25a,0x8a34166,0x2c58817,
      0x62a80cd,0x543dc40,0x98eb204,0xa5b0aa0,0xc358701,0x6966482,
      0xf8e908,0x32d5190,0xf762954,0xbe5a4e8,0xfb91c0e,0xee37219,
      0xfd0d1a5,0xdec4ac3,0x7ea8732,0xa483543,0x6841b68,0x9820d99,
      0xc20b8b2,0xf016d4,0x541238e,0x3206e25]
  let X : Fin 28 → ℕ :=
    ![0x1db45574,0x276a3372,0xc94e696c,0xe1d4c3d2,0x593a999a,0x17c60f8e,
      0xa3b8a5ac,0xd22ec636,0x729c3a5c,0xac56b41e,0x6cb26aa6,0x9ae4b8e2,
      0x8e784ed8,0x74cad4e8,0x5671e14e,0x2e8dc93a,0xca93176a,0x9c8ba3d4,
      0xe42d1dc6,0xb25359b4,0x786527b8,0x39598e66,0xb1a36c5a,0xc5e19a3c,
      0x4bc97496,0x4717acf0,0x2b27d2cc,0x951d72aa]
  let Y : Fin 28 → ℕ :=
    ![0x95a9b835,0xe1d29371,0x8be2e84b,0xd88dc559,0xb2d4e436,0xc69c9a4e,
      0xaca3872e,0xd18772aa,0xb19a2dcc,0xc9e41d96,0xb4e856c3,0xa6c52b99,
      0x8e935cf0,0xcab863a5,0x93350f63,0xc571665c,0x874e552d,0x9a4b3356,
      0xb8365a1d,0xe42e6972,0xe8593c2b,0x8d1ea693,0xa339d19a,0xa94dcae4,
      0xd453c987,0x9c74b1e8,0xd26a8eb8,0xe227b4c5]
  let sums : Fin 4 → Fin 8 → ℤ :=
    ![![-2, -2, -2, -2, -2, -2, -2, 0],
      ![2, 2, 2, 2, 2, 2, 2, 4],
      ![-4, -4, -4, -4, -4, -4, -4, -2],
      ![0, 0, 0, 0, 0, 0, 0, 4]]
  let f (i : Fin 4) (x : ((Fin 2 × Fin 2) × Fin 88)) : ℤ :=
    if (F i).testBit (idx x.1 * 88 + x.2.val) then -1 else 1
  let β (i : Fin 4) (v : ((Fin 2 × Fin 2) × Fin 2)) : ℤ := sums i (Fin.ofNat 8 (num v))
  let C (i j : Fin 28) : ℤ := if (W i).testBit j.val then -1 else 1
  let D (j : Fin 28) (i : Fin 4) (v : ((Fin 2 × Fin 2) × Fin 2)) : ℤ :=
    if (X j).testBit (i.val * 8 + num v) then -1 else 1
  let E (j : Fin 28) (i : Fin 4) (v : ((Fin 2 × Fin 2) × Fin 2)) : ℤ :=
    if (Y j).testBit (i.val * 8 + num v) then -1 else 1
  have pm (i x) : f i x = 1 ∨ f i x = -1 := by unfold f; split <;> simp
  rw [show (1436:ℕ) = 28 + 4 * Fintype.card ((Fin 2 × Fin 2) × Fin 88) by simp]
  refine framed p e he f β C D E pm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j; unfold C; split <;> simp
  · intro j i v; unfold D; split <;> simp
  · intro j i v; unfold E; split <;> simp
  · exact product_check p 28 (by simp) (by simp) f pm (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem order1916 : ∃ M, Hadamard.IsHadamard' (n := 1916) M := by
  let p : ((Fin 2 × Fin 2) × Fin 119) →+ (Fin 2 × Fin 2) := AddMonoidHom.fst _ _
  let e : (Fin 2 × Fin 2) × Fin 119 ≃ ((Fin 2 × Fin 2) × Fin 119) := Equiv.refl _
  have he (u : (Fin 2 × Fin 2)) (z : Fin 119) : p (e (u,z)) = u := rfl
  let idx (u : (Fin 2 × Fin 2)) : ℕ := 2 * u.1.val + u.2.val
  let num (v : (Fin 2 × Fin 2)) : ℕ := idx v
  let F : Fin 4 → ℕ :=
    ![0xce1ec0f11d984ff6e014423714bfe28dceeab22a3652cc64a809ff613e579c3c094d4cf92db802dcb6dc467c4e837e1b2ea413dd59cb946420f6352,
      0x3b90b49eca253411db81eb68af615dc9d77a9666af94ca18b8293aa88c1d000d73b7d76e33c194617a1d48fb8fa8525219b367f161a1f780b2c9f31,
      0xd7143a58ce2acbcf56e66940320e363d5c6442fe9a59049f742121a0574f042503b2c74d1166e17254eb9e1560749bf42065e14ca7350765582e47,
      0x3f1016bb4aa538bdd8a7ab34094196f5e143ed95182921868194d57c7b940f8adc7244c491246fcd85a69d8d7adcb106acc100c99e5c8d1b65de38f]
  let W : Fin 12 → ℕ :=
    ![0x98c,0x52f,0xc5d,0x3fd,0x4b4,0x8e7,
      0xea9,0xdfa,0xf64,0xf97,0x5c1,0x6ce]
  let X : Fin 12 → ℕ :=
    ![0xca5a,0x355a,0x96aa,0x69aa,0x5c6c,0xa36c,
      0xac9c,0x539c,0x3a36,0xc536,0x66c6,0x99c6]
  let Y : Fin 12 → ℕ :=
    ![0x93aa,0x635a,0x3cca,0xcc3a,0x66ac,0x965c,
      0xc9cc,0x393c,0xaa66,0x5566,0x5a96,0xa596]
  let sums : Fin 4 → Fin 4 → ℤ :=
    ![![3, 1, 1, 1],
      ![1, 1, 1, 3],
      ![9, 11, 9, 9],
      ![5, 5, 5, 5]]
  let f (i : Fin 4) (x : ((Fin 2 × Fin 2) × Fin 119)) : ℤ :=
    if (F i).testBit (idx x.1 * 119 + x.2.val) then -1 else 1
  let β (i : Fin 4) (v : (Fin 2 × Fin 2)) : ℤ := sums i (Fin.ofNat 4 (num v))
  let C (i j : Fin 12) : ℤ := if (W i).testBit j.val then -1 else 1
  let D (j : Fin 12) (i : Fin 4) (v : (Fin 2 × Fin 2)) : ℤ :=
    if (X j).testBit (i.val * 4 + num v) then -1 else 1
  let E (j : Fin 12) (i : Fin 4) (v : (Fin 2 × Fin 2)) : ℤ :=
    if (Y j).testBit (i.val * 4 + num v) then -1 else 1
  have pm (i x) : f i x = 1 ∨ f i x = -1 := by unfold f; split <;> simp
  rw [show (1916:ℕ) = 12 + 4 * Fintype.card ((Fin 2 × Fin 2) × Fin 119) by simp]
  refine framed p e he f β C D E pm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j; unfold C; split <;> simp
  · intro j i v; unfold D; split <;> simp
  · intro j i v; unfold E; split <;> simp
  · exact product_check p 12 (by simp) (by simp) f pm (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/- In this interval the two Paley exclusions already leave just eleven primes.
The kernel checks the entire implication including both boundary values. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem prime_indices : ∀ i : Fin 500, 251 ≤ i.val → i.val.Prime → i.val % 4 = 3 →
    ¬ IsPrimePow (4 * i.val - 1) → ¬ IsPrimePow (2 * i.val - 1) →
    i.val ∈ ({251, 283, 311, 347, 359, 419, 443, 463, 479, 487, 491} : Finset ℕ) := by
  decide +kernel

theorem prime_matrix {k : ℕ} (low : 251 ≤ k) (high : k < 500) (hp : k.Prime)
    (mod4 : k % 4 = 3) (h4 : ¬ IsPrimePow (4 * k - 1)) (h2 : ¬ IsPrimePow (2 * k - 1)) :
    ∃ M, Hadamard.IsHadamard' (n := 4 * k) M := by
  have hk := prime_indices ⟨k,high⟩ low hp mod4 h4 h2
  change k ∈ ({251, 283, 311, 347, 359, 419, 443, 463, 479, 487, 491} : Finset ℕ) at hk
  simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact order1004
  · exact order1132
  · exact order1244
  · exact order1388
  · exact order1436
  · exact order1676
  · exact order1772
  · exact order1852
  · exact order1916
  · exact order1948
  · exact order1964

theorem main : H1 → H2 → OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro h3 h7 k low hp h4 h2 twin tower spence family h643 mod4
  apply puncture (k := k) (by omega)
  by_cases high : k < 500
  · exact prime_matrix low high hp mod4 h4 h2
  rcases (show k % 8 = 3 ∨ k % 8 = 7 by omega) with h | h
  · obtain ⟨A, pm, gram⟩ := h3 k (by omega) hp h4 h2 twin tower spence family h643 h
    exact three_missing (dvd_mul_right 4 k) (by omega) A pm gram
  · obtain ⟨A, pm, gram⟩ := h7 k (by omega) hp h4 h2 twin tower spence family h643 h
    exact three_missing (dvd_mul_right 4 k) (by omega) A pm gram

end OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1
