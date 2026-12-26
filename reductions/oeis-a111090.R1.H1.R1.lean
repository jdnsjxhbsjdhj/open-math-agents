import OMAReductions.R_oeis_a111090_R1

-- Reduction oeis-a111090.R1.H1.R1 of step oeis-a111090.R1.H1
-- Credit: @MonMothma1ABY

/-!
Sign the digits once, then extend that finite vector periodically, even
when the length is odd. Put k = floor(n/5). A local mean square at width
2^k and one-sided correlations of adjacent blocks at widths 2^k through
2^(2k-1) control the energy at width 4^k. Neither estimate is proved here.
The length bootstrap uses only the parent identity and monotonicity.
-/

namespace OMA.R_oeis_a111090_R1_H1_R1

open Finset
open Filter hiding seq
open OMA.S_oeis_a111090
open scoped Fin.CommRing

/-- Mean square of small sliding windows, allowing growth 2.08 per doubling. -/
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) [NeZero (seq n).length],
    let v := fun i : Fin (seq n).length => (-1 : ℝ)^i.val * ((seq n).get i : ℝ)
    let W := fun i : Fin (seq n).length => ∑ t ∈ range (2^(n/5)), v (i + (t : Fin (seq n).length))
    (∑ i, W i ^ 2) ≤ A * (seq n).length * (52/25 : ℝ)^(n/5)

/-- Only the positive side of the correlation costs energy. -/
def H2 : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) [NeZero (seq n).length] (j : ℕ), n/5 ≤ j → j < 2*(n/5) →
    let v := fun i : Fin (seq n).length => (-1 : ℝ)^i.val * ((seq n).get i : ℝ)
    let h := (2^j : ℕ)
    let W := fun i : Fin (seq n).length => ∑ t ∈ range h, v (i + (t : Fin (seq n).length))
    (∑ i, W i * W (i + (h : Fin (seq n).length))) ≤ B * (seq n).length * (52/25 : ℝ)^j

lemma signedSum (w : List ℕ) :
    (∑ i : Fin w.length, (-1 : ℝ)^i.val * (w.get i : ℝ)) =
      w.foldr (fun (x : ℕ) (z : ℝ) => (x:ℝ) - z) 0 := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.foldr_cons]
    rw [Fin.sum_univ_succ, ← ih]
    simp [pow_succ, sum_neg_distrib, sub_eq_add_neg]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a111090.R1.lean (via LTS Wiki)
-- Credit: @Zihanbubu
lemma lengthStep (n : ℕ) : (seq n).length ≤ (seq (n+1)).length := by
  rw [OMA.R_oeis_a111090_R1.lenNext]
  have aux (w : List ℕ) (hw : ∀ x ∈ w, x = 1 ∨ x = 2) : w.length ≤ w.sum := by
    induction w with
    | nil => simp
    | cons x xs ih =>
      have h := hw x (by simp)
      have t := ih (fun y hy => hw y (by simp [hy]))
      simp only [List.length_cons, List.sum_cons]
      omega
  exact aux _ (OMA.R_oeis_a111090_R1.digits n)

lemma positiveLength (n : ℕ) : 0 < (seq n).length := by
  induction n with
  | zero => simp [seq]
  | succ n ih => exact lt_of_lt_of_le ih (lengthStep n)

/-- Energy at the last scale from one local bound and signed cross terms. -/
lemma liftEnergy (E P : ℕ → ℝ) (k : ℕ) (A B L : ℝ) (ha : 0 < A) (hb : 0 < B)
    (hl : 0 ≤ L) (step : ∀ j, E (j+1) = 2 * E j + 2 * P j)
    (localE : E k ≤ A * L * (52/25 : ℝ)^k)
    (corr : ∀ j, k ≤ j → j < 2*k → P j ≤ B * L * (52/25 : ℝ)^j) :
    E (2*k) ≤ (A+25*B) * L * (52/25 : ℝ)^(2*k) := by
  have aux (j : ℕ) (lo : k ≤ j) (hi : j ≤ 2*k) :
      E j ≤ (A+25*B) * L * (52/25 : ℝ)^j := by
    induction j, lo using Nat.le_induction with
    | base =>
      exact localE.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hl) (by positivity))
    | succ j hj ih =>
      rw [step, pow_succ]
      have pos : 0 ≤ A * L * (52/25 : ℝ)^j := by positivity
      linarith only [ih (by omega), corr j hj hi, pos]
  exact aux (2*k) (by omega) le_rfl

lemma relativeBound (m k : ℕ) (D K E : ℝ) (hk : 0 < K)
    (cs : (((2:ℕ)^(2*k) : ℕ) * D)^2 ≤ (m : ℝ) * E)
    (energy : E ≤ K * m * (52/25 : ℝ)^(2*k)) :
    |D| ≤ Real.sqrt K * (13/25 : ℝ)^k * m := by
  have scale : (0:ℝ) < 2^(2*k) := by positivity
  push_cast at cs
  apply (mul_le_mul_iff_right₀ scale).mp
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  calc
    _ = ((2:ℝ)^(2*k) * D)^2 := by rw [mul_pow, sq_abs, ← mul_pow]
    _ ≤ (m : ℝ) * E := cs
    _ ≤ (m : ℝ) * (K * m * (52/25 : ℝ)^(2*k)) :=
      mul_le_mul_of_nonneg_left energy (by positivity)
    _ = _ := by
      have factor : (52/25 : ℝ)^(2*k) = (2^(2*k) * (13/25 : ℝ)^k)^2 := by
        rw [pow_mul (2:ℝ), ← mul_pow, show (2:ℝ)^2 * (13/25) = (52/25) by norm_num,
          ← pow_mul, Nat.mul_comm k 2]
      rw [factor, mul_pow ((2:ℝ)^(2*k)) (Real.sqrt K * _ * _),
        mul_pow (Real.sqrt K * _) (m:ℝ), mul_pow (Real.sqrt K), Real.sq_sqrt hk.le]
      ring

lemma windowCS {m : ℕ} [NeZero m] (v : Fin m → ℝ) (h : ℕ) :
    let W := fun (i : Fin m) => ∑ t ∈ range h, v (i + (t : Fin m))
    ((h : ℝ) * ∑ i, v i)^2 ≤ (m : ℝ) * ∑ i, (W i)^2 := by
  intro W
  have shift (t : ℕ) : ∑ i : Fin m, v (i + (t : Fin m)) = ∑ i, v i :=
    Equiv.sum_comp (Equiv.addRight (t : Fin m)) v
  have total : ∑ i, W i = (h : ℝ) * ∑ i, v i := by
    unfold W
    rw [sum_comm]
    simp_rw [shift]
    rw [sum_const, card_range, nsmul_eq_mul]
  rw [← total]
  simpa only [card_univ, Fintype.card_fin] using
    (sq_sum_le_card_mul_sum_sq (s := univ) (f := W))

lemma windowDouble {m : ℕ} [NeZero m] (v : Fin m → ℝ) (h : ℕ) :
    let W := fun (r : ℕ) (i : Fin m) => ∑ t ∈ range r, v (i + (t : Fin m))
    ∑ i, (W (h+h) i)^2 = 2 * (∑ i, (W h i)^2) +
      2 * ∑ i, W h i * W h (i + (h : Fin m)) := by
  intro W
  have splitW (i : Fin m) : W (h+h) i = W h i + W h (i + (h : Fin m)) := by
    unfold W
    rw [sum_range_add]
    simp only [Nat.cast_add, add_assoc]
  have shift : ∑ i : Fin m, (W h (i + (h : Fin m)))^2 = ∑ i, (W h i)^2 :=
    Equiv.sum_comp (Equiv.addRight (h : Fin m)) (fun i ↦ (W h i)^2)
  calc
    _ = ∑ i : Fin m, ((W h i)^2 + (W h (i + (h : Fin m)))^2 +
        2 * (W h i * W h (i + (h : Fin m)))) := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [splitW]
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, shift, ← mul_sum, ← two_mul]

lemma rateBound (L D : ℕ → ℝ) (hL : ∀ n, 0 ≤ L n) (hm : ∀ n, L n ≤ L (n+1))
    (hd : ∀ n, |2*L (n+2) - 3*L (n+1)| = |D n|) (C : ℝ) (hc : 0 < C)
    (hb : ∀ n, |D n| ≤ C * (13/25 : ℝ)^(n/5) * L n) :
    ∃ B q : ℝ, 0 < B ∧ 0 < q ∧ q < 4/3 ∧ ∀ n : ℕ, |D n| ≤ B * q^n := by
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 13/25) (by norm_num)).const_mul C
  rw [mul_zero] at hz
  obtain ⟨N, hN⟩ := (hz.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/50))).exists
  have step (n : ℕ) (hn : 5*N ≤ n) : L (n+2) ≤ L (n+1) * (151/100) := by
    have hp : (13/25 : ℝ)^(n/5) ≤ (13/25 : ℝ)^N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hsmall : C * (13/25 : ℝ)^(n/5) ≤ 1/50 :=
      (mul_le_mul_of_nonneg_left hp hc.le).trans hN.le
    have he : 2*L (n+2) - 3*L (n+1) ≤ (1/50) * L (n+1) := by
      calc
        _ ≤ |D n| := (le_abs_self _).trans_eq (hd n)
        _ ≤ _ := hb n
        _ ≤ (1/50) * L n := mul_le_mul_of_nonneg_right hsmall (hL n)
        _ ≤ _ := mul_le_mul_of_nonneg_left (hm n) (by norm_num)
    linarith only [he]
  let A := L (5*N+1) + 1
  have hA : 0 < A := by unfold A; linarith [hL (5*N+1)]
  have hmono : Monotone L := monotone_nat_of_le_succ hm
  have small (n : ℕ) (hn : n ≤ 5*N+1) : L n ≤ A * (151/100)^n := by
    have h : L n ≤ A := (hmono hn).trans (by unfold A; linarith)
    exact h.trans (le_mul_of_one_le_right hA.le (one_le_pow₀ (by norm_num)))
  have growth (n : ℕ) : L n ≤ A * (151/100)^n := by
    induction n with
    | zero => exact small 0 (by omega)
    | succ n ih =>
      by_cases h : n+1 ≤ 5*N+1
      · exact small _ h
      obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
      calc
        L (m+2) ≤ L (m+1) * (151/100) := step m (by omega)
        _ ≤ A * (151/100)^(m+1) * (151/100) := mul_le_mul_of_nonneg_right ih (by norm_num)
        _ = A * (151/100)^(m+2) := by rw [pow_succ _ (m+1), mul_assoc]
  refine ⟨C*A*(151/100)^4, 133/100, by positivity, by norm_num, by norm_num, ?_⟩
  intro n
  have hbase : (13/25 : ℝ) * (151/100)^5 ≤ (133/100)^5 := by norm_num
  have rate : (13/25 : ℝ)^(n/5) * (151/100)^n ≤ (151/100)^4 * (133/100)^n := by
    calc
      _ = ((13/25 : ℝ) * (151/100)^5)^(n/5) * (151/100)^(n%5) := by
        rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add, Nat.div_add_mod]
      _ ≤ ((133/100 : ℝ)^5)^(n/5) * (151/100)^4 := by
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hbase _)
          (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← pow_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  calc
    _ ≤ C * (13/25 : ℝ)^(n/5) * L n := hb n
    _ ≤ C * (13/25 : ℝ)^(n/5) * (A * (151/100)^n) :=
      mul_le_mul_of_nonneg_left (growth n) (by positivity)
    _ = C*A * ((13/25)^(n/5) * (151/100)^n) := by ring
    _ ≤ C*A * ((151/100)^4 * (133/100)^n) := mul_le_mul_of_nonneg_left rate (by positivity)
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_oeis_a111090_R1.H1 := by
  rintro ⟨A, ha, localE⟩ ⟨B, hb, corr⟩
  let L := fun n : ℕ => ((seq n).length : ℝ)
  let D := fun n : ℕ => (seq n).foldr (fun (x : ℕ) (z : ℝ) => (x:ℝ) - z) 0
  have mono (n : ℕ) : L n ≤ L (n+1) := by
    unfold L
    exact_mod_cast lengthStep n
  have identity (n : ℕ) : |2*L (n+2) - 3*L (n+1)| = |D n| :=
    (OMA.R_oeis_a111090_R1.H2_holds n).2
  refine rateBound L D (fun n => Nat.cast_nonneg _) mono identity
    (Real.sqrt (A+25*B)) (by positivity) ?_
  intro n
  let _ : NeZero (seq n).length := ⟨(positiveLength n).ne'⟩
  let v := fun i : Fin (seq n).length => (-1 : ℝ)^i.val * ((seq n).get i : ℝ)
  let W := fun (j : ℕ) (i : Fin (seq n).length) =>
    ∑ t ∈ range (2^j), v (i + (t : Fin (seq n).length))
  let E := fun j : ℕ => ∑ i, (W j i)^2
  let P := fun j : ℕ => ∑ i, W j i * W j (i + ((2^j : ℕ) : Fin (seq n).length))
  have step (j : ℕ) : E (j+1) = 2 * E j + 2 * P j := by
    unfold E P W
    rw [pow_succ (2:ℕ) j, mul_two]
    exact windowDouble v (2^j)
  have e := liftEnergy E P (n/5) A B (L n) ha hb (Nat.cast_nonneg _) step (localE n) (corr n)
  have eq : ∑ i, v i = D n := signedSum (seq n)
  have cs := windowCS v (2^(2*(n/5)))
  rw [eq] at cs
  exact relativeBound (seq n).length (n/5) (D n) (A+25*B) (E (2*(n/5))) (by positivity) cs e

end OMA.R_oeis_a111090_R1_H1_R1

