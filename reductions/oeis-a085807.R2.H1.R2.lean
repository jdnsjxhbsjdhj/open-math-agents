import OMAReductions.R_oeis_a085807_R2
import Mathlib

/-!
# A centred quadratic comparison for Spezia's Toeplitz question

-- Credit: @qtyan0721, OpenAI Codex (GPT-6)
The owner chose the problem and requested rigorous verification. Codex
designed, implemented and checked the argument. The analytic motivation
includes W853 on scaling and Gaussian expansions and our desk note #2910426.

At row and column sum n, the constant contribution is n!, and all single
marks vanish. Averaging two distinct marked rows by transpositions gives
exactly (n-2)!/2 times the squared norm of the centred entries. This
accounts for all pair interactions before allowing a signed remainder.
For q ≤ 2 the geometric step reserves q/(2+2q) times n! for that remainder, where
q is the squared displacement divided by n^2. The second step concerns
the signed terms with at least three marks. For q > 2 the scale certificate
and the van der Waerden bound suffice. The four hypotheses are sufficient
conditions requiring separate proofs. The argument applies to
both positions of the unit label, including the parent step here.
-/

namespace CentredBand
open Finset

/-- Averaging a marked entry by moving its column over the entire row. -/
theorem oneMark {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    (n : ℝ) * (∑ p : Equiv.Perm (Fin n), u (p i)) =
    (n.factorial : ℝ) * (∑ a, u a) := by
  have h (k : Fin n) :
      (∑ p : Equiv.Perm (Fin n), u (p i)) = ∑ p : Equiv.Perm (Fin n), u (p k) := by
    simpa [Equiv.Perm.mul_apply] using
      (Equiv.sum_comp (Equiv.mulRight (Equiv.swap i k))
        (fun p : Equiv.Perm (Fin n) => u (p i))).symm
  calc
    _ = ∑ _k : Fin n, ∑ p : Equiv.Perm (Fin n), u (p i) := by simp
    _ = ∑ k : Fin n, ∑ p : Equiv.Perm (Fin n), u (p k) :=
        sum_congr rfl fun k _ => h k
    _ = _ := by
      rw [sum_comm]
      simp only [Equiv.sum_comp, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]

/-- Fix i. The other marked row can take any of the remaining columns. -/
theorem twoMarks {n : ℕ} (u v : Fin n → ℝ) (hv : ∑ j, v j = 0)
    (i j : Fin n) (hne : j ≠ i) :
    (n : ℝ) * (n - 1 : ℝ) * (∑ p : Equiv.Perm (Fin n), u (p i) * v (p j)) =
    -(n.factorial : ℝ) * (∑ a, u a * v a) := by
  have h (k : Fin n) (hk : k ∈ univ.erase i) :
      (∑ p : Equiv.Perm (Fin n), u (p i) * v (p j)) =
      ∑ p : Equiv.Perm (Fin n), u (p i) * v (p k) := by
    have hi : Equiv.swap j k i = i :=
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hne) (Ne.symm (mem_erase.mp hk).1)
    simpa [Equiv.Perm.mul_apply, hi] using
      (Equiv.sum_comp (Equiv.mulRight (Equiv.swap j k))
        (fun p : Equiv.Perm (Fin n) => u (p i) * v (p j))).symm
  have hn : 1 ≤ n := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  rw [mul_assoc]
  calc
    _ = (n : ℝ) * (∑ _k ∈ univ.erase i, ∑ p : Equiv.Perm (Fin n), u (p i) * v (p j)) := by
      rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ,
        Fintype.card_fin, Nat.cast_sub hn, Nat.cast_one]
    _ = (n : ℝ) * (∑ k ∈ univ.erase i, ∑ p : Equiv.Perm (Fin n), u (p i) * v (p k)) :=
      congrArg _ (sum_congr rfl h)
    _ = (n : ℝ) * (∑ p : Equiv.Perm (Fin n), -(u (p i) * v (p i))) := by
      rw [sum_comm]
      congr 1
      refine sum_congr rfl fun p _ => ?_
      rw [← mul_sum, sum_erase_eq_sub (mem_univ _), Equiv.sum_comp, hv]
      ring
    _ = _ := by
      rw [sum_neg_distrib, mul_neg, oneMark (fun a => u a * v a) i, neg_mul]

theorem halfSum {n : ℕ} (F : Fin n → Fin n → ℝ)
    (h : ∀ i j, F i j = F j i) :
    2 * (∑ i, ∑ j with j < i, F i j) =
    ∑ i, ∑ j ∈ univ.erase i, F i j := by
  have e : (∑ i, ∑ j with j < i, F i j) = ∑ i, ∑ j with i < j, F i j := by
    simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h]
  rw [two_mul]
  conv_lhs => rhs; rw [e]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_filter, sum_filter, ← sum_add_distrib, sum_erase_eq_sub (mem_univ _)]
  have hd : (∑ j : Fin n, if j = i then F i j else 0) = F i i := by simp
  rw [← hd, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy j i with hij | hij | hij
  · simp [hij, hij.not_gt, hij.ne]
  · subst j; simp
  · simp [hij, hij.not_gt, hij.ne']

/-- The centred second-order term, with both rows and columns summed out. -/
theorem quadratic {n : ℕ} (X : Fin n → Fin n → ℝ)
    (hr : ∀ i, ∑ j, X i j = 0) (hc : ∀ j, ∑ i, X i j = 0) :
    2 * (n : ℝ) * (n - 1 : ℝ) *
      (∑ p : Equiv.Perm (Fin n), ∑ i, ∑ j with j < i, X i (p i) * X j (p j)) =
      (n.factorial : ℝ) * ∑ i, ∑ a, X i a ^ 2 := by
  let F (i j : Fin n) := ∑ p : Equiv.Perm (Fin n), X i (p i) * X j (p j)
  have ee :
      (∑ p : Equiv.Perm (Fin n), ∑ i, ∑ j with j < i, X i (p i) * X j (p j)) =
      ∑ i, ∑ j with j < i, F i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  have sym (i j) : F i j = F j i :=
    sum_congr rfl fun p _ => mul_comm _ _
  rw [ee, show 2 * (n : ℝ) * (n-1 : ℝ) = (n : ℝ)*(n-1 : ℝ)*2 by ring, mul_assoc,
    halfSum F sym, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  calc
    _ = ∑ j ∈ univ.erase i, -(n.factorial : ℝ) * (∑ a, X i a * X j a) :=
      sum_congr rfl fun j hj => twoMarks (X i) (X j) (hr j) i j (mem_erase.mp hj).1
    _ = _ := by
      rw [← mul_sum, sum_comm, neg_mul, ← mul_neg]
      congr 1
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [← mul_sum, sum_erase_eq_sub (mem_univ _), hc]
      ring

theorem threeMarks {n : ℕ} (u : Fin n → ℝ) :
    (∏ i, (1+u i)) =
    1 + ∑ i, u i + (∑ i, ∑ j with j < i, u i * u j) +
      (∑ i, ∑ j with j < i, ∑ k with k < j,
        u i * u j * u k * ∏ l with l < k, (1 + u l)) := by
  have cut (i : Fin n) :
      (∏ j with j < i, (1+u j)) = 1 + ∑ j with j < i,
          u j * ∏ k with k < j, (1+u k) := by
    rw [prod_one_add_ordered]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hji := (mem_filter.mp hj).2
    have he : ((univ.filter fun k => k < i).filter fun k => k < j) =
        (univ.filter fun k => k < j) := by
      ext a
      simp only [mem_filter, mem_univ, true_and]
      exact and_iff_right_of_imp (fun h => lt_trans h hji)
    rw [he]
  rw [prod_one_add_ordered, add_assoc, add_assoc, ← sum_add_distrib, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [cut, mul_add, mul_one, mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [cut, ← mul_assoc, mul_add, mul_one, mul_sum]
  congr 1
  exact sum_congr rfl fun k _ => by ring

/-- Exact Taylor formula at the all-ones matrix. No stochastic sign assumption. -/
theorem expand {n : ℕ} (X : Fin n → Fin n → ℝ) (hn : 1 < n)
    (hr : ∀ i, ∑ j, X i j = 0) (hc : ∀ j, ∑ i, X i j = 0) :
    (∑ p : Equiv.Perm (Fin n), ∏ i, (1+X i (p i))) =
      (n.factorial : ℝ) * (1 + (∑ i, ∑ j, X i j ^ 2) / (2*n*(n-1 : ℝ))) +
      ∑ p : Equiv.Perm (Fin n), ∑ i, ∑ j with j < i, ∑ k with k < j,
        X i (p i) * X j (p j) * X k (p k) * ∏ l with l < k, (1 + X l (p l)) := by
  have hp : 1 < (n : ℝ) := by exact_mod_cast hn
  have hp' : 0 < (n : ℝ) := by linarith
  have ht : 0 < (n : ℝ)-1 := by linarith
  have elin : (∑ p : Equiv.Perm (Fin n), ∑ i, X i (p i)) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    have g := oneMark (X i) i
    rw [hr, mul_zero] at g
    exact (mul_eq_zero.mp g).resolve_left hp'.ne'
  have aux (p : Equiv.Perm (Fin n)) := threeMarks (fun i => X i (p i))
  simp_rw [aux]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one, elin, add_zero]
  congr 1
  rw [mul_add, mul_one, ← mul_div_assoc, add_right_inj]
  exact (eq_div_iff (by positivity)).2 ((mul_comm _ _).trans (quadratic X hr hc))

/-- Extract both copies of the diagonal scale from every permutation. -/
theorem rescale {n : ℕ} (D : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℝ) :
    (∑ p : Equiv.Perm (Fin n), ∏ i, (1 + (x i * x (p i) * (D i (p i) : ℝ) - 1))) =
      (∏ i, x i)^2 *
        ((∑ p : Equiv.Perm (Fin n), ∏ i, D i (p i) : ℤ) : ℝ) := by
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [
    show ∀ a : ℝ, 1 + (a-1) = a from fun a => by ring]
  rw [prod_mul_distrib, prod_mul_distrib, Equiv.prod_comp p x, sq]

/-- Index-free gluing of the two estimates. The terms b cancel exactly. -/
theorem transfer {n : ℕ} (hn : 1 < n) (D A : Matrix (Fin n) (Fin n) ℤ)
    (x y : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (b : ℝ) :
    let X := fun i j => x i * x j * (D i j : ℝ) - 1
    let Y := fun i j => y i * y j * (A i j : ℝ) - 1
    let Q := fun Z : Fin n → Fin n → ℝ =>
      1 + (∑ i, ∑ j, Z i j ^ 2) / (2*n*(n-1 : ℝ))
    let T := fun Z : Fin n → Fin n → ℝ =>
      ∑ p : Equiv.Perm (Fin n), ∑ i, ∑ j with j < i, ∑ k with k < j,
        Z i (p i) * Z j (p j) * Z k (p k) * ∏ l with l < k, (1 + Z l (p l))
    (∀ i, ∑ j, X i j = 0) → (∀ j, ∑ i, X i j = 0) →
    (∀ i, ∑ j, Y i j = 0) → (∀ j, ∑ i, Y i j = 0) →
    (∏ i, y i)^2 * Q X + (∏ i, x i)^2 * b ≤ (∏ i, x i)^2 * Q Y →
    (∏ i, y i)^2 * T X ≤ (∏ i, x i)^2 * (T Y + n.factorial * b) →
    (∑ p : Equiv.Perm (Fin n), ∏ i, D i (p i)) ≤ ∑ p : Equiv.Perm (Fin n), ∏ i, A i (p i) := by
  intro X Y Q T hr hc hr' hc' hq ht
  let s := (∏ i, x i)^2
  let t := (∏ i, y i)^2
  have hs : 0 < s := pow_pos (prod_pos fun i _ => hx i) _
  have hv : 0 < t := pow_pos (prod_pos fun i _ => hy i) _
  have hg : t * ((n.factorial : ℝ) * Q X + T X) ≤ s * ((n.factorial : ℝ) * Q Y + T Y) := by
    change t * Q X + s * b ≤ s * Q Y at hq
    change t * T X ≤ s * (T Y + n.factorial * b) at ht
    linarith only [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ) n.factorial), ht]
  have left : s * ((∑ p : Equiv.Perm (Fin n), ∏ i, D i (p i) : ℤ) : ℝ) =
      (n.factorial : ℝ) * Q X + T X := (rescale D x).symm.trans (expand X hn hr hc)
  have right : t * ((∑ p : Equiv.Perm (Fin n), ∏ i, A i (p i) : ℤ) : ℝ) =
      (n.factorial : ℝ) * Q Y + T Y := (rescale A y).symm.trans (expand Y hn hr' hc')
  rw [← left, ← right, ← mul_assoc, ← mul_assoc, mul_comm t s] at hg
  exact_mod_cast (le_of_mul_le_mul_left hg (mul_pos hs hv))

end CentredBand
namespace OMA.R_oeis_a085807_R2_H1_R2
open Finset OMA.S_oeis_a085807

/-- An inequality involving only the two positive diagonal scalings and
their squared centred norms. There is no permanent in this step. -/
def H1 : Prop :=
  ∀ (n : ℕ) (f : ℕ → ℕ), 6 < n → f 0 = 0 → Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
    (∑ d ∈ Ico 1 n, ((f d : ℝ) - d)^2) / (n : ℝ)^2 ≤ 2 →
    ∃ (x y : Fin n → ℝ), (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
    let X := fun i j => x i * x j * (toeplitzMatrix n id i j : ℝ) - 1
    let Y := fun i j => y i * y j * (toeplitzMatrix n f i j : ℝ) - 1
    let Q := fun Z : Fin n → Fin n → ℝ =>
      1 + (∑ i, ∑ j, Z i j ^ 2) / (2*n*(n-1 : ℝ))
    let q := (∑ d ∈ Ico 1 n, ((f d : ℝ) - d)^2) / (n : ℝ)^2
    (∀ i, ∑ j, X i j = 0) ∧ (∀ j, ∑ i, X i j = 0) ∧
    (∀ i, ∑ j, Y i j = 0) ∧ (∀ j, ∑ i, Y i j = 0) ∧
    (∏ i, y i)^2 * Q X + (∏ i, x i)^2 * (q/(2+2*q)) ≤ (∏ i, x i)^2 * Q Y

/-- Only terms of degree at least three in the centred entries remain.
The indices i, j and k are the largest three marked rows. -/
def H2 : Prop :=
  ∀ (n : ℕ) (f : ℕ → ℕ), 6 < n → f 0 = 0 → Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
    (∑ d ∈ Ico 1 n, ((f d : ℝ) - d)^2) / (n : ℝ)^2 ≤ 2 →
    ∀ x y : Fin n → ℝ, (∀ i, 0 < x i) → (∀ i, 0 < y i) →
    let X := fun i j => x i * x j * (toeplitzMatrix n id i j : ℝ) - 1
    let Y := fun i j => y i * y j * (toeplitzMatrix n f i j : ℝ) - 1
    let T := fun Z : Fin n → Fin n → ℝ =>
      ∑ p : Equiv.Perm (Fin n), ∑ i, ∑ j with j < i, ∑ k with k < j,
        Z i (p i) * Z j (p j) * Z k (p k) * ∏ l with l < k, (1 + Z l (p l))
    let q := (∑ d ∈ Ico 1 n, ((f d : ℝ) - d)^2) / (n : ℝ)^2
    (∀ i, ∑ j, X i j = 0) → (∀ j, ∑ i, X i j = 0) →
    (∀ i, ∑ j, Y i j = 0) → (∀ j, ∑ i, Y i j = 0) →
    (∏ i, y i)^2 * T X ≤ (∏ i, x i)^2 * (T Y + n.factorial * (q/(2+2*q)))

/-- For large displacements, a certificate comparing only the scaling of
the competitor with the natural value. The scaled row sums equal n. -/
def H3 : Prop :=
  ∀ (n : ℕ) (f : ℕ → ℕ), 6 < n → f 0 = 0 → Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
    2 < (∑ d ∈ Ico 1 n, ((f d : ℝ) - d)^2) / (n : ℝ)^2 →
    ∃ y : Fin n → ℝ, (∀ i, 0 < y i) ∧
      (∀ i, ∑ j, y i * y j * (toeplitzMatrix n f i j : ℝ) = n) ∧
      (∀ j, ∑ i, y i * y j * (toeplitzMatrix n f i j : ℝ) = n) ∧
      (∏ i, y i)^2 * (a n : ℝ) ≤ n.factorial

/-- The van der Waerden bound in the row sum n convention. -/
def H4 : Prop :=
  ∀ (n : ℕ) (U : Fin n → Fin n → ℝ), (∀ i j, 0 ≤ U i j) →
    (∀ i, ∑ j, U i j = n) → (∀ j, ∑ i, U i j = n) →
    (n.factorial : ℝ) ≤ ∑ p : Equiv.Perm (Fin n), ∏ i, U i (p i)

theorem compareAll (g : H1) (t : H2) (s : H3) (w : H4) (n : ℕ) (f : ℕ → ℕ)
    (hn : 6 < n) (hz : f 0 = 0) (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n)) :
    a n ≤ matrixPerm (toeplitzMatrix n f) := by
  let q := (∑ d ∈ Ico 1 n, ((f d : ℝ) - d)^2) / (n : ℝ)^2
  rcases le_or_gt q 2 with h | h
  · obtain ⟨x,y,hx,hy,rx,cx,ry,cy,hq⟩ := g n f hn hz hf h
    exact CentredBand.transfer (n := n) (by omega) (toeplitzMatrix n id)
      (toeplitzMatrix n f) x y hx hy (q/(2+2*q)) rx cx ry cy hq
      (t n f hn hz hf h x y hx hy rx cx ry cy)
  · obtain ⟨y,hy,hr,hc,hcst⟩ := s n f hn hz hf h
    let U := fun i j => y i * y j * (toeplitzMatrix n f i j : ℝ)
    have hpos (i j : Fin n) : 0 ≤ U i j := by
      dsimp only [U, toeplitzMatrix]
      exact mul_nonneg (mul_pos (hy i) (hy j)).le (by positivity)
    have hlow := hcst.trans (w n U hpos hr hc)
    have he := CentredBand.rescale (toeplitzMatrix n f) y
    simp only [show ∀ a : ℝ, 1 + (a-1) = a from fun a => by ring] at he
    have hp : 0 < (∏ i, y i)^2 := pow_pos (prod_pos fun i _ => hy i) _
    have hh : (a n : ℝ) ≤ (matrixPerm (toeplitzMatrix n f) : ℝ) :=
      le_of_mul_le_mul_left (hlow.trans_eq he) hp
    exact_mod_cast hh

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a085807_R2.H1 := by
  intro g t s w n f hn hz hf _ _ _
  exact compareAll g t s w n f hn hz hf

end OMA.R_oeis_a085807_R2_H1_R2
