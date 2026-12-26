import OMAStatements.S_mo_209580
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Polynomial.Pochhammer

open OMA.S_mo_209580

namespace OMA.P_mo_209580

lemma binom_nat (n k : ℕ) : binomInt n (k : ℤ) = (n.choose k : ℤ) := by
  simp [binomInt]

lemma zero_c (t : ℕ) (a : Fin t → ℕ) : (binomMat a 0).det = 1 := by
  classical
  rw [Matrix.det_of_isLowerTriangular]
  · apply Finset.prod_eq_one
    intro i hi
    simp [binomMat, binomInt]
  · intro i j hij
    change i.val < j.val at hij
    change binomInt (a i + 0) ((a i : ℤ) - (i.val : ℤ) + (j.val : ℤ)) = 0
    unfold binomInt
    rw [if_pos (by omega)]
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma two (a b c : ℕ) (hb : 1 ≤ b) :
    ((a + 1 : ℤ) * (c + 1 : ℤ)) * (binomMat ![a, b] c).det =
      ((Nat.choose (a + c) a : ℤ) * (Nat.choose (b + c) b : ℤ)) *
        ((a + 1 : ℤ) * (c + 1 : ℤ) - (c : ℤ) * (b : ℤ)) := by
  have e00 : binomMat ![a,b] c 0 0 = (Nat.choose (a+c) a : ℤ) := by
    simp [binomMat, binom_nat]
  have e11 : binomMat ![a,b] c 1 1 = (Nat.choose (b+c) b : ℤ) := by
    simp [binomMat, binom_nat]
  have e01 : binomMat ![a,b] c 0 1 = (Nat.choose (a+c) (a+1) : ℤ) := by
    simp [binomMat]
    rw [← binom_nat]
    congr 1
  have e10 : binomMat ![a,b] c 1 0 = (Nat.choose (b+c) (b-1) : ℤ) := by
    simp [binomMat]
    rw [← binom_nat]
    congr 1
    omega
  have h1n := Nat.choose_succ_right_eq (a+c) a
  rw [show a+c-a=c by omega] at h1n
  have h1 : (Nat.choose (a+c) (a+1) : ℤ) * (a+1 : ℤ) =
      (Nat.choose (a+c) a : ℤ) * c := by exact_mod_cast h1n
  have h2n := Nat.choose_succ_right_eq (b+c) (b-1)
  rw [show b - 1 + 1 = b by omega, show b+c-(b-1)=c+1 by omega] at h2n
  have h2 : (Nat.choose (b+c) b : ℤ) * b =
      (Nat.choose (b+c) (b-1) : ℤ) * (c+1 : ℤ) := by exact_mod_cast h2n
  rw [Matrix.det_fin_two, e00, e11, e01, e10]
  calc
    _ = (a+1 : ℤ) * (c+1 : ℤ) * ((Nat.choose (a+c) a : ℤ) * (Nat.choose (b+c) b : ℤ)) -
      ((Nat.choose (a+c) (a+1) : ℤ) * (a+1 : ℤ)) *
      ((Nat.choose (b+c) (b-1) : ℤ) * (c+1 : ℤ)) := by ring
    _ = _ := by rw [h1, ← h2]; ring

end OMA.P_mo_209580

theorem OMA.solution : type_of% @OMA.S_mo_209580.main := by
  refine ⟨OMA.P_mo_209580.zero_c, OMA.P_mo_209580.two, ?_⟩
  intro a c ha
  rw [OMA.P_mo_209580.two a a c ha]
  ring

namespace OMA.S_mo_209580.Shift

open OMA.P_mo_209580 Polynomial

private theorem binomMat_diag {t : ℕ} (a : Fin t → ℕ) (c : ℕ) (i : Fin t) :
    binomMat a c i i = (Nat.choose (a i + c) (a i) : ℤ) := by
  simp only [binomMat, Matrix.of_apply, Int.sub_add_cancel, binom_nat]

private theorem choose_succ_mul_int (n k d : ℕ) (h : n - k = d) :
    (Nat.choose n (k + 1) : ℤ) * (k + 1 : ℤ) =
      (Nat.choose n k : ℤ) * (d : ℤ) := by
  have hNat := Nat.choose_succ_right_eq n k
  rw [h] at hNat
  simpa only [Int.natCast_mul, Int.natCast_add, Int.natCast_one] using
    congrArg (fun x : ℕ => (x : ℤ)) hNat

theorem det_slice (u v : ℕ) (hv : 0 < v) :
    D u v = (2 * (v : ℤ) + 1) * u - (v : ℤ)^2 + v + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, v = k + 1 := ⟨v - 1, by omega⟩
  let M := binomMat ![u, k+1, 1] 1
  have h01 : M 0 1 = 1 := by
    change binomInt (u+1) ((u : ℤ) - 0 + 1) = 1
    rw [show (u : ℤ) - 0 + 1 = ((u + 1 : ℕ) : ℤ) by omega, binom_nat]
    simp
  have h02 : M 0 2 = 0 := by
    change binomInt (u+1) ((u : ℤ) - 0 + 2) = 0
    rw [show (u : ℤ) - 0 + 2 = ((u + 2 : ℕ) : ℤ) by omega, binom_nat,
      Nat.choose_eq_zero_of_lt (by omega), Int.natCast_zero]
  have h10 : M 1 0 = (Nat.choose (k+1+1) k : ℤ) := by
    change binomInt (k+1+1) (((k+1 : ℕ) : ℤ) - 1 + 0) = _
    rw [show ((k+1 : ℕ) : ℤ) - 1 + 0 = (k : ℤ) by omega, binom_nat]
  have h12 : M 1 2 = 1 := by
    change binomInt (k+1+1) (((k+1 : ℕ) : ℤ) - 1 + 2) = _
    rw [show ((k+1 : ℕ) : ℤ) - 1 + 2 = ((k+1+1 : ℕ) : ℤ) by omega, binom_nat]
    simp
  have h20 : M 2 0 = 0 := rfl
  have h21 : M 2 1 = 1 := rfl
  have hc := choose_succ_mul_int (k+1+1) k 2 (by omega)
  rw [Nat.choose_succ_self_right] at hc
  push_cast at hc
  change M.det = _
  rw [Matrix.det_fin_three, h01, h02, h10, h12, h20, h21]
  simp only [M, binomMat_diag, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Nat.choose_succ_self_right, Int.natCast_add, Int.natCast_one]
  linear_combination hc

private theorem grid (p q : ℂ[X]) (h : ∀ n : ℕ, 0 < n → p.eval (n : ℂ) = q.eval (n : ℂ)) : p = q := by
  apply eq_of_infinite_eval_eq
  have hi : Function.Injective (fun n : ℕ => ((n+1 : ℕ) : ℂ)) := by
    intro a b hab
    exact Nat.succ.inj (Nat.cast_injective hab)
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨n,rfl⟩
  exact h (n+1) (Nat.succ_pos _)

private noncomputable def curve (l : Form) : ℂ[X] :=
  C l.a * (X^2 - X - 1) + (C l.b * X + C l.c) * (2 * X + 1)

private theorem curve_ne {l : Form} (hl : l.Nontrivial) : curve l ≠ 0 := by
  intro he
  have h (t : ℂ) := congrArg (Polynomial.eval t) he
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  norm_num [curve] at h₀ h₁ h₂
  rcases hl with ha | hb | hc
  · apply ha
    linear_combination (norm := ring) (-15 * h₀ + 10 * h₁ - 3 * h₂) / 2
  · apply hb
    linear_combination 4 * h₀ - 3 * h₁ + h₂
  · apply hc
    linear_combination (-13 * h₀ + 10 * h₁ - 3 * h₂) / 2

private noncomputable def line (l : Form) (v : ℂ) : ℂ[X] :=
  C l.a * X + C (l.b * v + l.c)

private noncomputable def poly (v : ℂ) : ℂ[X] :=
  C (2*v+1) * X - C (v^2) + C v + 1

/-- Even on the positive lattice, the shift quotient cannot be a quotient
of products of affine forms. Cross multiplication also allows zeros of D. -/
theorem no_shift_product {I J : Type*} [Fintype I] [Fintype J]
    (A : I → Form) (B : J → Form) (hB : ∀ j, (B j).Nontrivial) :
    ¬ ∀ u v : ℕ, 0 < u → 0 < v →
      (D (u+1) v : ℂ) * ∏ j, (B j).atPoint u v =
      (D u v : ℂ) * ∏ i, (A i).atPoint u v := by
  intro h
  have hpoly (v : ℕ) (hv : 0 < v) :
      (poly v + C (2*(v : ℂ)+1)) * ∏ j, line (B j) v =
      poly v * ∏ i, line (A i) v := by
    apply grid
    intro u hu
    have e := h u v hu hv
    rw [det_slice _ _ hv, det_slice _ _ hv] at e
    push_cast at e
    simp only [poly, line, eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one, eval_prod]
    unfold Form.atPoint at e
    convert e using 2
    · ring
    · apply Finset.prod_congr rfl
      intro j _
      ring
    · apply Finset.prod_congr rfl
      intro i _
      ring
  have hz : (∏ j, curve (B j)) = 0 := by
    apply grid
    intro v hv
    let z : ℂ := v
    have hn : 2 * z + 1 ≠ 0 := by
      change 2 * (v : ℂ) + 1 ≠ 0
      exact_mod_cast (show (2 : ℕ) * v + 1 ≠ 0 by omega)
    let t := (z^2 - z - 1) / (2*z+1)
    have he : (poly z).eval t = 0 := by
      simp only [poly, eval_add, eval_mul, eval_C, eval_X, eval_sub, eval_one, t]
      field_simp
      ring
    have e := congrArg (Polynomial.eval t) (hpoly v hv)
    change eval t ((poly z + C (2*z+1)) * _) = eval t (poly z * _) at e
    rw [eval_mul, eval_add, he, zero_add, eval_C, eval_mul, he, zero_mul, eval_prod] at e
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left hn)
    rw [eval_prod, eval_zero]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp only [line, eval_add, eval_mul, eval_C, eval_X, t] at hj
    change (B j).a * ((z^2-z-1) / (2*z+1)) + ((B j).b * z + (B j).c) = 0 at hj
    rw [← mul_div_assoc, ← eq_neg_iff_add_eq_zero, div_eq_iff hn] at hj
    change eval z (curve (B j)) = 0
    simp [curve]
    linear_combination hj
  exact (Finset.prod_ne_zero_iff.mpr fun j _ => curve_ne (hB j)) hz

end OMA.S_mo_209580.Shift

/-! Finite determinant expansion, with zero-based indices. -/
namespace OMA.S_mo_209580.FiniteSum
open Matrix Finset Polynomial
open scoped BigOperators
variable {t : ℕ}

def B (n : ℕ) (k : ℤ) : ℚ := if 0 ≤ k then n.choose k.toNat else 0

lemma complement (n : ℕ) (k : ℤ) : B n k = B n (n - k) := by
  unfold B
  split_ifs with h g g
  · rw [← Nat.choose_symm (show k.toNat ≤ n by omega),
      show n - k.toNat = ((n : ℤ) - k).toNat by omega]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  · rfl

lemma convolution (d b : ℕ) (k : ℤ) :
    B (d+b) k = ∑ h : Fin (d+1), (d.choose h.val : ℚ) * B b (k-h.val) := by
  rw [Fin.sum_univ_eq_sum_range (fun h => (d.choose h : ℚ) * B b (k-h))]
  by_cases hk : 0 ≤ k
  · let f := fun h : ℕ => (d.choose h : ℚ) * B b (k-h)
    have aux (n : ℕ) (hn : n = d ∨ n = k.toNat) :
        ∑ h ∈ range (n+1), f h = ∑ h ∈ range (max d k.toNat + 1), f h := by
      apply sum_subset (range_mono (by omega))
      intro h _ hh
      simp only [mem_range] at hh
      rcases hn with rfl | rfl
      · simp [f, Nat.choose_eq_zero_of_lt (show n < h by omega)]
      · simp [f, B]; omega
    rw [aux d (.inl rfl), ← aux k.toNat (.inr rfl)]
    unfold B
    rw [if_pos hk, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => d.choose i * b.choose j), Nat.cast_sum]
    apply sum_congr rfl
    intro h hh
    simp only [mem_range] at hh
    simp [f, B]; omega
  · rw [show B (d+b) k = 0 by simp [B,hk]]
    symm
    exact sum_eq_zero fun h _ => by simp [B]; omega

def fac (n : ℕ) : ℚ := n.factorial
lemma fnz (n : ℕ) : fac n ≠ 0 := by
  unfold fac
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

def scale (N u : ℕ) := fac u * fac (N-u)
noncomputable def P (b t : ℕ) (j : Fin t) : ℚ[X] :=
  C (fac b) * descPochhammer ℚ j.val *
    (descPochhammer ℚ (t-1-j.val)).comp (C ((b+(t-1) : ℕ) : ℚ) - X)

lemma degreeP (b : ℕ) (j : Fin t) : (P b t j).natDegree < t := by
  unfold P
  refine lt_of_le_of_lt (natDegree_mul_le.trans
    (Nat.add_le_add natDegree_mul_le natDegree_comp_le)) ?_
  simp only [natDegree_C, descPochhammer_natDegree, ← neg_sub X (C ((b+(t-1) : ℕ) : ℚ)), natDegree_neg, natDegree_X_sub_C, mul_one]
  omega

lemma normalize (b u : ℕ) (j : Fin t) (hu : u ≤ b+(t-1)) :
    scale (b+(t-1)) u * B b ((u : ℤ)-j.val) = (P b t j).eval (u : ℚ) := by
  simp only [P, eval_mul, eval_C, eval_comp, eval_sub, eval_X,
    ← Nat.cast_sub hu, descPochhammer_eval_eq_descFactorial]
  unfold scale B fac
  split_ifs with h
  · rw [show ((u : ℤ)-j.val).toNat = u-j.val by omega]
    by_cases g : u-j.val ≤ b
    · have e : b+(t-1)-u-(t-1-j.val) = b-(u-j.val) := by omega
      have a := Nat.factorial_mul_descFactorial (show j.val ≤ u by omega)
      have c := Nat.factorial_mul_descFactorial (show t-1-j.val ≤ b+(t-1)-u by omega)
      rw [e] at c
      have z := Nat.choose_mul_factorial_mul_factorial g
      norm_cast
      rw [← a, ← c, ← z]
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.descFactorial_of_lt
        (show b+(t-1)-u < t-1-j.val by omega)]
      simp
  · rw [Nat.descFactorial_of_lt (show u < j.val by omega)]
    simp

def coeffs (p : Fin t → ℚ[X]) : Matrix (Fin t) (Fin t) ℚ :=
  of fun i j => (p j).coeff i.val

lemma evaluation (p : Fin t → ℚ[X]) (hp : ∀ j, (p j).natDegree < t) (u : Fin t → ℕ) :
    (of fun i j => (p j).eval (u i : ℚ)).det =
    (vandermonde fun i => (u i : ℚ)).det * (coeffs p).det := by
  rw [← det_mul]
  congr 1
  ext i j
  rw [of_apply, eval_eq_sum_range' (hp j), ← Fin.sum_univ_eq_sum_range, Matrix.mul_apply]
  apply sum_congr rfl
  intro k _
  simp [coeffs, vandermonde_apply, mul_comm]

lemma grid (t : ℕ) :
    (vandermonde fun i : Fin t => (i.val : ℚ)).det = ∏ i : Fin t, fac i.val := by
  let p := fun j : Fin t => descPochhammer ℚ j.val
  have h : (coeffs p).det = 1 := by
    rw [det_of_isUpperTriangular]
    · apply prod_eq_one
      intro i _
      have hm : (p i).coeff (p i).natDegree = 1 := monic_descPochhammer ℚ i.val
      simpa [p, coeffs] using hm
    · intro i j hij
      change j.val < i.val at hij
      exact coeff_eq_zero_of_natDegree_lt (by simpa [p, descPochhammer_natDegree] using hij :
        (p j).natDegree < i.val)
  have e := evaluation p (by intro j; simp [p]) Fin.val
  rw [h, mul_one] at e
  rw [← e, det_of_isLowerTriangular]
  · apply prod_congr rfl
    intro i _
    simp [p, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self, fac]
  · intro i j hij
    change i.val < j.val at hij
    simp [p, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_of_lt hij]

def core (b : ℕ) (u : Fin t → ℕ) : Matrix (Fin t) (Fin t) ℚ :=
  of fun i j => B b ((u i : ℤ)-j.val)

lemma factor (b : ℕ) (u : Fin t → ℕ) (hu : ∀ i, u i ≤ b+(t-1)) :
    (∏ i, scale (b+(t-1)) (u i)) * (core b u).det =
    (vandermonde fun i => (u i : ℚ)).det * (coeffs (P b t)).det := by
  rw [← det_mul_column, ← evaluation _ (degreeP b)]
  congr 1
  ext i j
  exact normalize b (u i) j (hu i)

lemma constant (b t : ℕ) : (coeffs (P b t)).det = ∏ j : Fin t, fac (b+j.val) := by
  have e := factor b (@Fin.val t) (by intro i; omega)
  have h : (core b (@Fin.val t)).det = 1 := by
    rw [det_of_isLowerTriangular]
    · simp [core, B]
    · intro i j hij
      change i.val < j.val at hij
      simp [core, B]; omega
  rw [h, mul_one, grid] at e
  apply mul_left_cancel₀ (show (∏ i : Fin t, fac i.val) ≠ 0 from
    prod_ne_zero_iff.mpr fun i _ => fnz _)
  rw [← e, ← Equiv.prod_comp (@Fin.revPerm t) (fun j => fac (b+j.val)), ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  unfold scale
  rw [show b+(t-1)-i.val = b+(Fin.revPerm i).val by
    change _ = b+(t-(i.val+1))
    omega]

def valid (b : ℕ) (u : Fin t → ℤ) := ∀ i, 0 ≤ u i ∧ u i ≤ (↑(b+(t-1) : ℕ) : ℤ)

def kernel (b : ℕ) (u : Fin t → ℤ) : Matrix (Fin t) (Fin t) ℚ :=
  of fun i j => B b (u i-j.val)

lemma kernel_det (b : ℕ) (u : Fin t → ℤ) (h : valid b u) :
    (kernel b u).det = (∏ j : Fin t, fac (b+j.val)) *
      ((∏ i, (scale (b+(t-1)) (u i).toNat)⁻¹) *
       ∏ i, ∏ j ∈ Ioi i, ((u j : ℚ) - u i)) := by
  let v := fun i => (u i).toNat
  have he : ∀ i, (v i : ℤ) = u i := fun i => Int.toNat_of_nonneg (h i).1
  have hv : ∀ i, v i ≤ b+(t-1) := by
    intro i
    exact Int.toNat_le.mpr (h i).2
  have hk : kernel b u = core b v := by ext; simp [kernel, core, he]
  have e := factor b v hv
  rw [constant, det_vandermonde] at e
  have hc : ∀ i, (v i : ℚ) = (u i : ℚ) := by intro i; exact_mod_cast he i
  simp_rw [hc] at e
  rw [hk, prod_inv_distrib]
  have hn : (∏ i, scale (b+(t-1)) (v i)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ => mul_ne_zero (fnz _) (fnz _)
  apply mul_left_cancel₀ hn
  rw [e]
  change _ = (∏ i, scale (b+(t-1)) (v i)) * (_ * ((∏ i, scale (b+(t-1)) (v i))⁻¹ * _))
  field_simp

lemma outside (b : ℕ) (u : Fin t → ℤ) (h : ¬ valid b u) : (kernel b u).det = 0 := by
  unfold valid at h
  obtain ⟨i, hi⟩ := not_forall.mp h
  apply det_eq_zero_of_row_eq_zero i
  intro j
  simp only [kernel, of_apply, B]
  split
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  · rfl

abbrev Choices (a : Fin t → ℕ) (m : ℕ) := ∀ i, Fin (a i-m+1)
def nodes {a : Fin t → ℕ} {m : ℕ} (c : ℕ) (h : Choices a m) (i : Fin t) : ℤ :=
  (c : ℤ) + i.val - (h i).val

lemma expansion (a : Fin t → ℕ) (c m : ℕ) (hm : ∀ i, m ≤ a i) :
    ((binomMat a c).det : ℚ) = ∑ h : Choices a m,
      (∏ i, ((a i-m).choose (h i).val : ℚ)) * (kernel (m+c) (nodes (a:=a) (m:=m) c h)).det := by
  classical
  let g := fun (i : Fin t) (r : Fin (a i-m+1)) (j : Fin t) =>
    ((a i-m).choose r.val : ℚ) * B (m+c) ((c : ℤ)+i.val-r.val-j.val)
  have eq : (binomMat a c).map (fun z => (z : ℚ)) = of (fun i => ∑ r, g i r) := by
    ext i j
    rw [map_apply, of_apply, Finset.sum_apply]
    have h := hm i
    rw [show ((binomMat a c i j : ℤ) : ℚ) = B (a i+c) ((a i : ℤ)-i.val+j.val) by
      simp [binomMat, binomInt, B, apply_ite (Int.cast : ℤ → ℚ)]]
    rw [complement, show ((a i+c : ℕ) : ℤ) - ((a i : ℤ)-i.val+j.val) =
        (c : ℤ)+i.val-j.val by omega,
        show a i+c = a i-m+(m+c) by omega, convolution]
    apply sum_congr rfl
    intro r _
    unfold g
    rw [show (c : ℤ)+i.val-j.val-r.val = (c : ℤ)+i.val-r.val-j.val by omega]
  rw [Int.cast_det, eq]
  let D := (detRowAlternating (n:=Fin t) (R:=ℚ)).toMultilinearMap
  change D (fun i => ∑ r, g i r) = _
  rw [D.map_sum g]
  apply sum_congr rfl
  intro h _
  exact det_mul_column (fun i => ((a i-m).choose (h i).val : ℚ))
    (kernel (m+c) (nodes (a:=a) (m:=m) c h))

open scoped Classical in
/-- The finite factorial and signed Vandermonde expansion from #184253.
Any common lower bound m works. Taking the minimum minimizes the number of tuples. -/
theorem finite_sum (a : Fin t → ℕ) (c m : ℕ) (hm : ∀ i, m ≤ a i) :
    ((binomMat a c).det : ℚ) =
    (∏ j : Fin t, fac (m+c+j.val)) *
    ∑ h : Choices a m,
      let u := nodes (a:=a) (m:=m) c h
      if valid (m+c) u then
        (∏ i, ((a i-m).choose (h i).val : ℚ) / scale (m+c+(t-1)) (u i).toNat) *
          ∏ i, ∏ j ∈ Ioi i, ((u j : ℚ) - u i)
      else 0 := by
  classical
  rw [expansion a c m hm, mul_sum]
  apply sum_congr rfl
  intro h _
  dsimp only
  split
  next hv =>
    rw [kernel_det _ _ hv]
    simp only [div_eq_mul_inv, prod_mul_distrib]
    ring
  next hv => rw [outside _ _ hv, mul_zero, mul_zero]

end OMA.S_mo_209580.FiniteSum
