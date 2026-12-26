import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Proof of `R1.H2.R2.H2.R1.H1`: Merkurjev index reduction for `AlmostEssential`

We prove that for every `d >= 4`, every field `F` of characteristic not `2`, every nondegenerate
diagonal `(2 * d + 1)`-form `a` over `F` whose even Clifford algebra `C_0(a)` has no three
nonzero pairwise orthogonal idempotents, and every anisotropic diagonal `(2 * d + 2)`-form `b`
over `F`, the base-changed even Clifford algebra `C_0(a_Q)` over the explicit affine quadric
function field `Q = QuadraticAlgebra (FractionRing (MvPolynomial (Fin (2 * d)) F)) δ 0` still
has no three nonzero pairwise orthogonal idempotents.

Proof outline:
1. Identify `C_0(a)` with the explicit Clifford algebra `CliffordAlg F (2 * d) t` of dimension
   `4 ^ d` over `F`, and prove base change `Q ⊗[F] CliffordAlg F (2 * d) t ≃ₐ[Q] C_0(a_Q)`.
2. Prove `IsSimpleRing (CliffordAlg F (2 * d) t)` by conjugation averaging with `gen i` and
   `even_erasure_parity_injective`.
3. Apply Wedderburn-Artin (`IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite`) to write
   `CliffordAlg F (2 * d) t ≃ₐ[F] Matrix (Fin n) (Fin n) Δ` for a finite-dimensional division
   `F`-algebra `Δ`. The no-three-idempotents hypothesis forces `n = 1` or `n = 2`.
4. Identify the iterated rational function field `iteratedRatFunc F (2 * d)` with
   `L = FractionRing (MvPolynomial (Fin (2 * d)) F)`.
5. For `n = 1`: `D := L ⊗[F] Δ` is a division ring, and `Q ⊗[L] D` is a 2-dimensional left
   `D`-vector space, hence has no three nonzero pairwise orthogonal idempotents.
6. For `n = 2`: `finrank F Δ = 4 ^ (d - 1) = 2 ^ (2 * d - 2) < 2 ^ (2 * d)`. By Merkurjev's
   polynomial lattice straightening (`pencil_induction` + `no_frame_below_pow`), `δ` has no
   square root in `L ⊗[F] Δ`, so `Q ⊗[F] Δ` is a division ring, and `Matrix (Fin 2) (Fin 2) (Q ⊗ Δ)`
   has no three nonzero pairwise orthogonal idempotents.
-/

namespace OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H2_R1_H1

open scoped BigOperators TensorProduct
open Polynomial
open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2

-- Section 1: Explicit Clifford algebra and isomorphism with `CliffordAlgebra.even`

def invCount {m : ℕ} (S T : Finset (Fin m)) : ℕ :=
  ∑ i ∈ S, (T.filter (· < i)).card

def cliffSign {m : ℕ} (S T : Finset (Fin m)) : ℤ :=
  (-1) ^ invCount S T

def cliffWeight {K : Type} [CommRing K] {m : ℕ} (c : Fin m → K) (S T : Finset (Fin m)) : K :=
  (cliffSign S T : K) * ∏ i ∈ S ∩ T, c i

lemma invCount_empty_left {m : ℕ} (T : Finset (Fin m)) : invCount ∅ T = 0 := by simp [invCount]
lemma invCount_empty_right {m : ℕ} (S : Finset (Fin m)) : invCount S ∅ = 0 := by simp [invCount]

lemma cliffWeight_empty_left {K : Type} [CommRing K] {m : ℕ} (c : Fin m → K)
    (T : Finset (Fin m)) : cliffWeight c ∅ T = 1 := by
  simp [cliffWeight, cliffSign, invCount_empty_left]

lemma cliffWeight_empty_right {K : Type} [CommRing K] {m : ℕ} (c : Fin m → K)
    (S : Finset (Fin m)) : cliffWeight c S ∅ = 1 := by
  simp [cliffWeight, cliffSign, invCount_empty_right]

lemma invCount_eq_double_sum {m : ℕ} (S T : Finset (Fin m)) :
    invCount S T =
      ∑ i : Fin m, ∑ j : Fin m, if i ∈ S ∧ j ∈ T ∧ j < i then 1 else 0 := by
  unfold invCount
  have hSf : Finset.univ.filter (· ∈ S) = S := by ext i; simp
  rw [← hSf, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · rw [if_pos hi, Finset.card_eq_sum_ones]
    have hTf : Finset.univ.filter (fun j => j ∈ T ∧ j < i) = T.filter (· < i) := by ext j; simp
    rw [← hTf, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => by simp [hi]
  · rw [if_neg hi]; symm; exact Finset.sum_eq_zero fun j _ => by simp [hi]

lemma invCount_mod_two {m : ℕ} (S T : Finset (Fin m)) :
    (invCount S T : ZMod 2) =
      ∑ i : Fin m, ∑ j : Fin m,
        (if i ∈ S then (1 : ZMod 2) else 0) *
        (if j ∈ T then (1 : ZMod 2) else 0) *
        (if j < i then (1 : ZMod 2) else 0) := by
  rw [invCount_eq_double_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ T <;> by_cases hlt : j < i <;>
    simp [hi, hj, hlt]

lemma ind_symmDiff_zmod2 {m : ℕ} (A B : Finset (Fin m)) (i : Fin m) :
    (if i ∈ symmDiff A B then (1 : ZMod 2) else 0) =
      (if i ∈ A then (1 : ZMod 2) else 0) + (if i ∈ B then (1 : ZMod 2) else 0) := by
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [Finset.mem_symmDiff, hA, hB]
  decide

lemma invCount_cocycle_zmod2 {m : ℕ} (S T U : Finset (Fin m)) :
    ((invCount S T + invCount (symmDiff S T) U : ℕ) : ZMod 2) =
      ((invCount T U + invCount S (symmDiff T U) : ℕ) : ZMod 2) := by
  push_cast
  simp only [invCount_mod_two, ind_symmDiff_zmod2]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma neg_one_pow_eq_of_zmod2 {a b : ℕ} (h : (a : ZMod 2) = (b : ZMod 2)) :
    ((-1 : ℤ) ^ a) = (-1 : ℤ) ^ b := by
  have hmod : a % 2 = b % 2 := by
    have h1 : ((a % 2 : ℕ) : ZMod 2) = ((b % 2 : ℕ) : ZMod 2) := by
      simpa [ZMod.natCast_mod] using h
    have ha : a % 2 < 2 := Nat.mod_lt a (by decide)
    have hb : b % 2 < 2 := Nat.mod_lt b (by decide)
    interval_cases (a % 2) <;> interval_cases (b % 2) <;>
      first | rfl | (exfalso; revert h1; decide)
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, hmod]
  simp [pow_add, pow_mul]

lemma cliffWeight_cocycle {K : Type} [CommRing K] {m : ℕ} (c : Fin m → K)
    (S T U : Finset (Fin m)) :
    cliffWeight c S T * cliffWeight c (symmDiff S T) U =
      cliffWeight c T U * cliffWeight c S (symmDiff T U) := by
  unfold cliffWeight cliffSign
  have hsign : ((((-1 : ℤ) ^ invCount S T : ℤ) : K) * (((-1 : ℤ) ^ invCount (symmDiff S T) U : ℤ) : K)) =
      ((((-1 : ℤ) ^ invCount T U : ℤ) : K) * (((-1 : ℤ) ^ invCount S (symmDiff T U) : ℤ) : K)) := by
    have hZ := neg_one_pow_eq_of_zmod2 (invCount_cocycle_zmod2 S T U)
    have hK := congrArg (Int.cast (R := K)) hZ
    simpa [pow_add] using hK
  have hprod : (∏ i ∈ S ∩ T, c i) * (∏ i ∈ symmDiff S T ∩ U, c i) =
      (∏ i ∈ T ∩ U, c i) * (∏ i ∈ S ∩ symmDiff T U, c i) := by
    have hfilt : ∀ A : Finset (Fin m), ∏ i ∈ A, c i = ∏ i : Fin m, if i ∈ A then c i else 1 := by
      intro A; rw [← Finset.prod_filter]; congr 1; ext i; simp
    rw [hfilt, hfilt, hfilt, hfilt, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> by_cases hU : i ∈ U <;>
      simp [Finset.mem_inter, Finset.mem_symmDiff, hS, hT, hU]
  calc ((((-1 : ℤ) ^ invCount S T : ℤ) : K) * ∏ i ∈ S ∩ T, c i) *
        ((((-1 : ℤ) ^ invCount (symmDiff S T) U : ℤ) : K) * ∏ i ∈ symmDiff S T ∩ U, c i)
      = ((((-1 : ℤ) ^ invCount S T : ℤ) : K) * (((-1 : ℤ) ^ invCount (symmDiff S T) U : ℤ) : K)) *
        ((∏ i ∈ S ∩ T, c i) * (∏ i ∈ symmDiff S T ∩ U, c i)) := by ring
    _ = ((((-1 : ℤ) ^ invCount T U : ℤ) : K) * (((-1 : ℤ) ^ invCount S (symmDiff T U) : ℤ) : K)) *
        ((∏ i ∈ T ∩ U, c i) * (∏ i ∈ S ∩ symmDiff T U, c i)) := by rw [hsign, hprod]
    _ = ((((-1 : ℤ) ^ invCount T U : ℤ) : K) * ∏ i ∈ T ∩ U, c i) *
        ((((-1 : ℤ) ^ invCount S (symmDiff T U) : ℤ) : K) * ∏ i ∈ S ∩ symmDiff T U, c i) := by ring

lemma map_cliffWeight {K L : Type} [CommRing K] [CommRing L] {m : ℕ}
    (φ : K →+* L) (c : Fin m → K) (S T : Finset (Fin m)) :
    φ (cliffWeight c S T) = cliffWeight (fun i => φ (c i)) S T := by
  simp [cliffWeight, cliffSign, map_mul, map_prod]

structure CliffordAlg (K : Type) (m : ℕ) (c : Fin m → K) where
  val : Finset (Fin m) → K

namespace CliffordAlg

variable {K : Type} [CommRing K] {m : ℕ} {c : Fin m → K}

omit [CommRing K] in
lemma ext {x y : CliffordAlg K m c} (h : ∀ U, x.val U = y.val U) : x = y := by
  cases x; cases y; congr; funext U; exact h U

instance : Zero (CliffordAlg K m c) := ⟨⟨0⟩⟩
instance : One (CliffordAlg K m c) := ⟨⟨fun U => if U = ∅ then 1 else 0⟩⟩
instance : Add (CliffordAlg K m c) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg (CliffordAlg K m c) := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub (CliffordAlg K m c) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance : SMul K (CliffordAlg K m c) := ⟨fun a x => ⟨fun U => a * x.val U⟩⟩
instance : Mul (CliffordAlg K m c) :=
  ⟨fun x y => ⟨fun U =>
    ∑ S : Finset (Fin m), cliffWeight c S (symmDiff S U) * x.val S * y.val (symmDiff S U)⟩⟩

@[simp] lemma zero_val (U : Finset (Fin m)) : (0 : CliffordAlg K m c).val U = 0 := rfl
@[simp] lemma one_val (U : Finset (Fin m)) :
    (1 : CliffordAlg K m c).val U = if U = ∅ then 1 else 0 := rfl
@[simp] lemma add_val (x y : CliffordAlg K m c) (U : Finset (Fin m)) :
    (x + y).val U = x.val U + y.val U := rfl
@[simp] lemma neg_val (x : CliffordAlg K m c) (U : Finset (Fin m)) :
    (-x).val U = -x.val U := rfl
@[simp] lemma sub_val (x y : CliffordAlg K m c) (U : Finset (Fin m)) :
    (x - y).val U = x.val U - y.val U := rfl
@[simp] lemma smul_val (a : K) (x : CliffordAlg K m c) (U : Finset (Fin m)) :
    (a • x).val U = a * x.val U := rfl
lemma mul_val (x y : CliffordAlg K m c) (U : Finset (Fin m)) :
    (x * y).val U =
      ∑ S : Finset (Fin m), cliffWeight c S (symmDiff S U) * x.val S * y.val (symmDiff S U) := rfl

lemma symmDiff_cancel_left (S U : Finset (Fin m)) : symmDiff S (symmDiff S U) = U := by
  ext i; by_cases hS : i ∈ S <;> by_cases hU : i ∈ U <;> simp [hU]

lemma symmDiff_empty_left (U : Finset (Fin m)) : symmDiff (∅ : Finset (Fin m)) U = U := by
  rw [← Finset.bot_eq_empty, bot_symmDiff]

lemma symmDiff_empty_right (S : Finset (Fin m)) : symmDiff S (∅ : Finset (Fin m)) = S := by
  rw [← Finset.bot_eq_empty, symmDiff_bot]

instance : AddCommGroup (CliffordAlg K m c) where
  add_assoc a b d := ext fun U => add_assoc (a.val U) (b.val U) (d.val U)
  zero_add a := ext fun U => zero_add (a.val U)
  add_zero a := ext fun U => add_zero (a.val U)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext fun U => neg_add_cancel (a.val U)
  add_comm a b := ext fun U => add_comm (a.val U) (b.val U)
  sub_eq_add_neg a b := ext fun U => sub_eq_add_neg (a.val U) (b.val U)

instance : Ring (CliffordAlg K m c) where
  left_distrib a b d := ext fun U => by
    simp only [mul_val, add_val, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => by ring
  right_distrib a b d := ext fun U => by
    simp only [mul_val, add_val, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => by ring
  zero_mul a := ext fun U => by simp [mul_val]
  mul_zero a := ext fun U => by simp [mul_val]
  one_mul a := ext fun U => by
    rw [mul_val, Finset.sum_eq_single ∅]
    · simp [cliffWeight_empty_left, symmDiff_empty_left]
    · intro S _ hS; simp [hS]
    · intro h; exact absurd (Finset.mem_univ _) h
  mul_one a := ext fun U => by
    rw [mul_val, Finset.sum_eq_single U]
    · simp [symmDiff_self, cliffWeight_empty_right]
    · intro S _ hSU
      have hne : symmDiff S U ≠ ∅ := fun h => hSU (by
        have := congrArg (symmDiff S) h
        simpa [symmDiff_cancel_left, symmDiff_empty_right] using this.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  mul_assoc x y z := ext fun W => by
    simp only [mul_val]
    have hL :
        ∑ A : Finset (Fin m),
          cliffWeight c A (symmDiff A W) *
            (∑ S : Finset (Fin m), cliffWeight c S (symmDiff S A) * x.val S * y.val (symmDiff S A)) *
            z.val (symmDiff A W) =
        ∑ S : Finset (Fin m), ∑ T : Finset (Fin m),
          cliffWeight c (symmDiff S T) (symmDiff (symmDiff S T) W) *
            cliffWeight c S T * x.val S * y.val T * z.val (symmDiff (symmDiff S T) W) := by
      have h1 : ∀ A : Finset (Fin m),
          cliffWeight c A (symmDiff A W) *
            (∑ S : Finset (Fin m), cliffWeight c S (symmDiff S A) * x.val S * y.val (symmDiff S A)) *
            z.val (symmDiff A W) =
          ∑ S : Finset (Fin m),
            cliffWeight c A (symmDiff A W) * cliffWeight c S (symmDiff S A) *
              x.val S * y.val (symmDiff S A) * z.val (symmDiff A W) := by
        intro A; rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun S _ => by ring
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      refine Finset.sum_bij (fun A _ => symmDiff S A) (fun _ _ => Finset.mem_univ _)
        (fun A₁ _ A₂ _ h => by have := congrArg (symmDiff S) h; simpa [symmDiff_cancel_left] using this)
        (fun T _ => ⟨symmDiff S T, Finset.mem_univ _, symmDiff_cancel_left S T⟩)
        (fun A _ => by rw [symmDiff_cancel_left])
    have hR :
        ∑ S : Finset (Fin m),
          cliffWeight c S (symmDiff S W) * x.val S *
            (∑ T : Finset (Fin m),
              cliffWeight c T (symmDiff T (symmDiff S W)) * y.val T *
                z.val (symmDiff T (symmDiff S W))) =
        ∑ S : Finset (Fin m), ∑ T : Finset (Fin m),
          cliffWeight c S (symmDiff S W) * cliffWeight c T (symmDiff T (symmDiff S W)) *
            x.val S * y.val T * z.val (symmDiff T (symmDiff S W)) := by
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ => by ring
    rw [hL, hR]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
    have hU : symmDiff (symmDiff S T) W = symmDiff T (symmDiff S W) := by
      ext i; by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> by_cases hW : i ∈ W <;>
        simp [Finset.mem_symmDiff, hS, hT, hW]
    set U := symmDiff (symmDiff S T) W
    have hTU : symmDiff T U = symmDiff S W := by rw [hU, symmDiff_cancel_left]
    rw [← hU]
    have hcoc := cliffWeight_cocycle c S T U
    rw [hTU] at hcoc
    calc cliffWeight c (symmDiff S T) U * cliffWeight c S T * x.val S * y.val T * z.val U
        = (cliffWeight c S T * cliffWeight c (symmDiff S T) U) * x.val S * y.val T * z.val U := by ring
      _ = (cliffWeight c T U * cliffWeight c S (symmDiff S W)) * x.val S * y.val T * z.val U := by rw [hcoc]
      _ = cliffWeight c S (symmDiff S W) * cliffWeight c T U * x.val S * y.val T * z.val U := by ring

instance : Module K (CliffordAlg K m c) where
  one_smul x := ext fun U => one_mul (x.val U)
  mul_smul a b x := ext fun U => mul_assoc a b (x.val U)
  smul_zero a := ext fun _ => mul_zero a
  smul_add a x y := ext fun U => mul_add a (x.val U) (y.val U)
  add_smul a b x := ext fun U => add_mul a b (x.val U)
  zero_smul x := ext fun U => zero_mul (x.val U)

instance : Algebra K (CliffordAlg K m c) where
  algebraMap :=
    { toFun := fun a => a • (1 : CliffordAlg K m c)
      map_one' := ext fun U => by simp
      map_mul' := fun a b => ext fun U => by
        rw [mul_val, Finset.sum_eq_single ∅]
        · simp [cliffWeight_empty_left, symmDiff_empty_left]
        · intro S _ hS; simp [hS]
        · intro h; exact absurd (Finset.mem_univ _) h
      map_zero' := ext fun U => by simp
      map_add' := fun a b => ext fun U => by by_cases hU : U = ∅ <;> simp [hU] }
  smul_def' a x := ext fun U => by
    rw [mul_val, Finset.sum_eq_single ∅]
    · simp [cliffWeight_empty_left, symmDiff_empty_left]
    · intro S _ hS; simp [hS]
    · intro h; exact absurd (Finset.mem_univ _) h
  commutes' a x := ext fun U => by
    rw [mul_val, mul_val, Finset.sum_eq_single ∅, Finset.sum_eq_single U]
    · simp [cliffWeight_empty_left, cliffWeight_empty_right, symmDiff_empty_left, symmDiff_self, mul_comm]
    · intro S _ hSU
      have hne : symmDiff S U ≠ ∅ := fun h => hSU (by
        have := congrArg (symmDiff S) h
        simpa [symmDiff_cancel_left, symmDiff_empty_right] using this.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro S _ hS; simp [hS]
    · intro h; exact absurd (Finset.mem_univ _) h

def basis (S : Finset (Fin m)) : CliffordAlg K m c := ⟨fun U => if U = S then 1 else 0⟩
def gen (i : Fin m) : CliffordAlg K m c := basis {i}

lemma basis_mul_basis (S T : Finset (Fin m)) :
    (basis S : CliffordAlg K m c) * basis T = cliffWeight c S T • basis (symmDiff S T) := by
  apply ext; intro U
  rw [mul_val, Finset.sum_eq_single S]
  · simp only [basis, smul_val, if_true, mul_one]
    by_cases hU : U = symmDiff S T
    · subst hU; rw [symmDiff_cancel_left]; simp
    · have hne : symmDiff S U ≠ T := fun h => hU (by rw [← h, symmDiff_cancel_left])
      simp [hU, hne]
  · intro A _ hA; simp [basis, hA]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma gen_mul_gen_self (i : Fin m) :
    (gen i : CliffordAlg K m c) * gen i = algebraMap K (CliffordAlg K m c) (c i) := by
  unfold gen; rw [basis_mul_basis, symmDiff_self]
  apply ext; intro U
  have hinv : invCount ({i} : Finset (Fin m)) {i} = 0 := by simp [invCount]
  simp [cliffWeight, cliffSign, hinv, basis, Algebra.algebraMap_eq_smul_one]

lemma gen_mul_gen_anticomm {i j : Fin m} (hij : i ≠ j) :
    (gen i : CliffordAlg K m c) * gen j = -((gen j : CliffordAlg K m c) * gen i) := by
  unfold gen; rw [basis_mul_basis, basis_mul_basis, symmDiff_comm ({j} : Finset (Fin m)) {i}]
  have hinter : ({i} : Finset (Fin m)) ∩ {j} = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton.mpr hij)
  have hinter' : ({j} : Finset (Fin m)) ∩ {i} = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton.mpr hij.symm)
  apply ext; intro U
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h1 : invCount ({i} : Finset (Fin m)) {j} = 0 := by
      simp [invCount, Finset.filter_singleton, not_lt.mpr (le_of_lt hlt)]
    have h2 : invCount ({j} : Finset (Fin m)) {i} = 1 := by
      simp [invCount, Finset.filter_singleton, hlt]
    simp [cliffWeight, cliffSign, hinter, hinter', h1, h2]
  · have h1 : invCount ({i} : Finset (Fin m)) {j} = 1 := by
      simp [invCount, Finset.filter_singleton, hgt]
    have h2 : invCount ({j} : Finset (Fin m)) {i} = 0 := by
      simp [invCount, Finset.filter_singleton, not_lt.mpr (le_of_lt hgt)]
    simp [cliffWeight, cliffSign, hinter, hinter', h1, h2]

lemma gen_mul_basis_lt (i : Fin m) (S : Finset (Fin m)) (hS : ∀ j ∈ S, i < j) :
    (gen i : CliffordAlg K m c) * basis S = basis (insert i S) := by
  unfold gen; rw [basis_mul_basis]
  have hiS : i ∉ S := fun h => lt_irrefl i (hS i h)
  have hinter : ({i} : Finset (Fin m)) ∩ S = ∅ := by
    ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl; exact hiS
  have hsd : symmDiff ({i} : Finset (Fin m)) S = insert i S := by
    ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
    by_cases hx : x = i
    · subst hx; simp [hiS]
    · simp [hx]
  have hinv : invCount ({i} : Finset (Fin m)) S = 0 := by
    simp only [invCount, Finset.sum_singleton, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj; exact not_lt.mpr (le_of_lt (hS j hj))
  rw [hsd]; simp [cliffWeight, cliffSign, hinter, hinv]

lemma sum_val_smul_basis (x : CliffordAlg K m c) :
    ∑ S : Finset (Fin m), x.val S • (basis S : CliffordAlg K m c) = x := by
  apply ext; intro U
  have hsum : ∀ (T : Finset (Finset (Fin m))) (g : Finset (Fin m) → CliffordAlg K m c),
      (∑ S ∈ T, g S).val U = ∑ S ∈ T, (g S).val U := by
    intro T g
    induction T using Finset.induction_on with
    | empty => rfl
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum, Finset.sum_eq_single U]
  · simp [basis]
  · intro S _ hne; simp [basis, hne.symm]
  · intro h; exact absurd (Finset.mem_univ U) h

def linearEquivFun : CliffordAlg K m c ≃ₗ[K] (Finset (Fin m) → K) where
  toFun := fun x => x.val
  invFun := fun f => ⟨f⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

lemma finrank_eq {F : Type} [Field F] {m : ℕ} (c : Fin m → F) :
    Module.finrank F (CliffordAlg F m c) = 2 ^ m := by
  rw [(linearEquivFun (K := F) (c := c)).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_finset, Fintype.card_fin]

lemma finiteDimensional {F : Type} [Field F] {m : ℕ} (c : Fin m → F) :
    FiniteDimensional F (CliffordAlg F m c) :=
  (linearEquivFun (K := F) (c := c)).symm.finiteDimensional

-- Conjugation by `gen i` on `basis S`
lemma gen_mul_basis_mul_gen (i : Fin m) (S : Finset (Fin m)) :
    (gen i : CliffordAlg K m c) * basis S * gen i =
      (((((-1 : ℤ) ^ (S.erase i).card : ℤ) : K)) * c i) • (basis S : CliffordAlg K m c) := by
  unfold gen
  rw [basis_mul_basis, smul_mul_assoc, basis_mul_basis, smul_smul]
  have hsd : symmDiff (symmDiff ({i} : Finset (Fin m)) S) {i} = S := by
    rw [symmDiff_comm, symmDiff_cancel_left]
  rw [hsd]
  congr 1
  unfold cliffWeight cliffSign
  have hprod : (∏ j ∈ ({i} : Finset (Fin m)) ∩ S, c j) *
      (∏ j ∈ symmDiff ({i} : Finset (Fin m)) S ∩ {i}, c j) = c i := by
    by_cases hi : i ∈ S
    · have h1 : ({i} : Finset (Fin m)) ∩ S = {i} := by ext j; simp [hi]
      have h2 : symmDiff ({i} : Finset (Fin m)) S ∩ {i} = ∅ := by
        ext j; simp [Finset.mem_symmDiff, hi]
      rw [h1, h2]; simp
    · have h1 : ({i} : Finset (Fin m)) ∩ S = ∅ := by ext j; simp [hi]
      have h2 : symmDiff ({i} : Finset (Fin m)) S ∩ {i} = {i} := by
        ext j; simp [Finset.mem_symmDiff, hi]
      rw [h1, h2]; simp
  have hinv : invCount ({i} : Finset (Fin m)) S +
      invCount (symmDiff ({i} : Finset (Fin m)) S) {i} = (S.erase i).card := by
    have h1 : invCount ({i} : Finset (Fin m)) S = (S.filter (· < i)).card := by
      simp [invCount]
    have h2 : invCount (symmDiff ({i} : Finset (Fin m)) S) {i} = (S.filter (i < ·)).card := by
      unfold invCount
      have hterm : ∀ j ∈ symmDiff ({i} : Finset (Fin m)) S,
          (({i} : Finset (Fin m)).filter (· < j)).card = if i < j then 1 else 0 := by
        intro j _; by_cases hij : i < j <;> simp [Finset.filter_singleton, hij]
      rw [Finset.sum_congr rfl hterm, ← Finset.card_filter]
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    rw [h1, h2]
    have hdisj : Disjoint (S.filter (· < i)) (S.filter (i < ·)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact lt_asymm (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨hj, hlt⟩ | ⟨hj, hgt⟩)
      · exact ⟨ne_of_lt hlt, hj⟩
      · exact ⟨ne_of_gt hgt, hj⟩
    · rintro ⟨hne, hj⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hj, hlt⟩
      · exact Or.inr ⟨hj, hgt⟩
  have hsign : ((((-1 : ℤ) ^ invCount ({i} : Finset (Fin m)) S : ℤ) : K) *
      (((-1 : ℤ) ^ invCount (symmDiff ({i} : Finset (Fin m)) S) {i} : ℤ) : K)) =
      (((-1 : ℤ) ^ (S.erase i).card : ℤ) : K) := by
    rw [← hinv, pow_add, Int.cast_mul]
  calc ((((-1 : ℤ) ^ invCount ({i} : Finset (Fin m)) S : ℤ) : K) * ∏ j ∈ {i} ∩ S, c j) *
        ((((-1 : ℤ) ^ invCount (symmDiff {i} S) {i} : ℤ) : K) * ∏ j ∈ symmDiff {i} S ∩ {i}, c j)
      = ((((-1 : ℤ) ^ invCount ({i} : Finset (Fin m)) S : ℤ) : K) *
          (((-1 : ℤ) ^ invCount (symmDiff {i} S) {i} : ℤ) : K)) *
        ((∏ j ∈ {i} ∩ S, c j) * (∏ j ∈ symmDiff {i} S ∩ {i}, c j)) := by ring
    _ = (((-1 : ℤ) ^ (S.erase i).card : ℤ) : K) * c i := by rw [hsign, hprod]

lemma gen_mul_mul_gen_val (i : Fin m) (x : CliffordAlg K m c) (U : Finset (Fin m)) :
    ((gen i : CliffordAlg K m c) * x * gen i).val U =
      (((-1 : ℤ) ^ (U.erase i).card : ℤ) : K) * c i * x.val U := by
  have hlin : (gen i : CliffordAlg K m c) * x * gen i =
      ∑ S : Finset (Fin m), x.val S • ((gen i : CliffordAlg K m c) * basis S * gen i) := by
    conv_lhs => rw [← sum_val_smul_basis x]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => by rw [mul_smul_comm, smul_mul_assoc]
  rw [hlin]
  have hsum : ∀ (T : Finset (Finset (Fin m))) (g : Finset (Fin m) → CliffordAlg K m c),
      (∑ S ∈ T, g S).val U = ∑ S ∈ T, (g S).val U := by
    intro T g
    induction T using Finset.induction_on with
    | empty => rfl
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum, Finset.sum_eq_single U]
  · rw [gen_mul_basis_mul_gen, smul_val, smul_val]; simp [basis]; ring
  · intro S _ hSU
    rw [gen_mul_basis_mul_gen, smul_val, smul_val]; simp [basis, hSU.symm]
  · intro h; exact absurd (Finset.mem_univ U) h

end CliffordAlg

-- Base change `S ⊗[K] CliffordAlg K m c ≃ₐ[S] CliffordAlg S m (algebraMap K S ∘ c)`
noncomputable def cliffordAlgBaseChange (K S : Type) [CommRing K] [CommRing S] [Algebra K S]
    {m : ℕ} (c : Fin m → K) :
    S ⊗[K] CliffordAlg K m c ≃ₐ[S] CliffordAlg S m (fun i => algebraMap K S (c i)) := by
  let c' : Fin m → S := fun i => algebraMap K S (c i)
  letI : Algebra K (CliffordAlg S m c') :=
    ((algebraMap S (CliffordAlg S m c')).comp (algebraMap K S)).toAlgebra'
      (fun r x => Algebra.commutes (algebraMap K S r) x)
  letI : IsScalarTower K S (CliffordAlg S m c') := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let emb : CliffordAlg K m c →ₐ[K] CliffordAlg S m c' :=
    { toFun := fun x => ⟨fun U => algebraMap K S (x.val U)⟩
      map_one' := CliffordAlg.ext fun U => by by_cases h : U = ∅ <;> simp [h]
      map_mul' := fun x y => CliffordAlg.ext fun U => by
        simp only [CliffordAlg.mul_val, map_sum, map_mul]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [map_cliffWeight]
      map_zero' := CliffordAlg.ext fun U => by simp
      map_add' := fun x y => CliffordAlg.ext fun U => by simp
      commutes' := fun r => CliffordAlg.ext fun U => by
        change algebraMap K S ((r • (1 : CliffordAlg K m c)).val U) =
          ((algebraMap K S r) • (1 : CliffordAlg S m c')).val U
        by_cases h : U = ∅ <;>
          simp only [CliffordAlg.smul_val, CliffordAlg.one_val, h, ↓reduceIte, mul_one, mul_zero, map_zero] }
  let fwd : S ⊗[K] CliffordAlg K m c →ₐ[S] CliffordAlg S m c' :=
    Algebra.TensorProduct.lift (Algebra.ofId S (CliffordAlg S m c')) emb
      (fun _ _ => Algebra.commutes _ _)
  have hfwd_tmul : ∀ (s : S) (x : CliffordAlg K m c), fwd (s ⊗ₜ[K] x) = s • emb x :=
    fun s x => by
      change Algebra.ofId S (CliffordAlg S m c') s * emb x = s • emb x
      rw [Algebra.ofId_apply, ← Algebra.smul_def]
  let bwd : CliffordAlg S m c' →ₗ[S] S ⊗[K] CliffordAlg K m c :=
    { toFun := fun y => ∑ U : Finset (Fin m), y.val U ⊗ₜ[K] CliffordAlg.basis U
      map_add' := fun x y => by
        simp only [CliffordAlg.add_val, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [CliffordAlg.smul_val, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [TensorProduct.smul_tmul', smul_eq_mul] }
  have hfg : ∀ y : CliffordAlg S m c', fwd (bwd y) = y := by
    intro y
    apply CliffordAlg.ext; intro U
    have hsum : fwd (bwd y) = ∑ A : Finset (Fin m), y.val A • (CliffordAlg.basis A : CliffordAlg S m c') := by
      dsimp only [bwd, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [hfwd_tmul]
      congr 1
      apply CliffordAlg.ext; intro W
      by_cases h : W = A <;> simp [emb, CliffordAlg.basis, h]
    rw [hsum, CliffordAlg.sum_val_smul_basis]
  have hgf : ∀ z : S ⊗[K] CliffordAlg K m c, bwd (fwd z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul s x =>
      rw [hfwd_tmul]
      dsimp only [bwd, LinearMap.coe_mk, AddHom.coe_mk]
      have hx : s ⊗ₜ[K] x = ∑ U : Finset (Fin m), (s * algebraMap K S (x.val U)) ⊗ₜ[K] CliffordAlg.basis U := by
        conv_lhs => rw [← CliffordAlg.sum_val_smul_basis x]
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun U _ => ?_
        calc s ⊗ₜ[K] (x.val U • CliffordAlg.basis U)
            = (x.val U • s) ⊗ₜ[K] CliffordAlg.basis U := (TensorProduct.smul_tmul _ _ _).symm
          _ = (s * algebraMap K S (x.val U)) ⊗ₜ[K] CliffordAlg.basis U := by
              rw [Algebra.smul_def, mul_comm]
      rw [hx]
      refine Finset.sum_congr rfl fun U _ => rfl
  exact AlgEquiv.ofLinearEquiv (LinearEquiv.ofLinear fwd.toLinearMap bwd
    (LinearMap.ext hfg) (LinearMap.ext hgf)) (map_one fwd) (map_mul fwd)

-- Section 2: `CliffordAlgebra.even ≃ₐ[F] CliffordAlg` (reusing explicit lift)

lemma sum_sq_of_anticomm {R ι : Type*} [Ring R] (f : ι → R)
    (anti : ∀ i j, i ≠ j → f i * f j = -(f j * f i)) (S : Finset ι) :
    (∑ i ∈ S, f i) * (∑ i ∈ S, f i) = ∑ i ∈ S, f i * f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_mul, mul_add, mul_add, ih]
    have hcross : f i * (∑ j ∈ s, f j) = -((∑ j ∈ s, f j) * f i) := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => anti i j fun h => hi (h ▸ hj)
    rw [hcross]; abel

noncomputable def cliffordToExplicit {K : Type} [CommRing K] {m : ℕ} (t : Fin m → K) :
    CliffordAlgebra (QuadraticMap.weightedSumSquares K t) →ₐ[K] CliffordAlg K m t :=
  CliffordAlgebra.lift (QuadraticMap.weightedSumSquares K t)
    ⟨{ toFun := fun v => ∑ i : Fin m, v i • CliffordAlg.gen i
       map_add' := fun u v => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
       map_smul' := fun r v => by
         simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply] },
     fun v => by
       dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
       rw [sum_sq_of_anticomm (fun i => v i • (CliffordAlg.gen i : CliffordAlg K m t))]
       · rw [QuadraticMap.weightedSumSquares_apply, map_sum]
         refine Finset.sum_congr rfl fun i _ => ?_
         rw [smul_mul_smul_comm, CliffordAlg.gen_mul_gen_self, smul_eq_mul,
           Algebra.smul_def, ← map_mul, mul_comm (t i)]
       · intro i j hij
         rw [smul_mul_smul_comm, smul_mul_smul_comm, CliffordAlg.gen_mul_gen_anticomm hij,
           smul_neg, mul_comm (v i)]⟩

noncomputable def embList {K : Type} [CommRing K] {m : ℕ} (t : Fin m → K) :
    List (Fin m) → CliffordAlgebra (QuadraticMap.weightedSumSquares K t)
  | [] => 1
  | i :: l => CliffordAlgebra.ι (QuadraticMap.weightedSumSquares K t) (Pi.single i 1) * embList t l

noncomputable def embBasis {K : Type} [CommRing K] {m : ℕ} (t : Fin m → K) (S : Finset (Fin m)) :
    CliffordAlgebra (QuadraticMap.weightedSumSquares K t) :=
  embList t (S.sort (· ≤ ·))

lemma cliffordToExplicit_ι_single {K : Type} [CommRing K] {m : ℕ} (t : Fin m → K) (i : Fin m) :
    cliffordToExplicit t (CliffordAlgebra.ι (QuadraticMap.weightedSumSquares K t) (Pi.single i 1)) =
      CliffordAlg.gen i := by
  unfold cliffordToExplicit; rw [CliffordAlgebra.lift_ι_apply]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma embList_to_explicit {K : Type} [CommRing K] {m : ℕ} (t : Fin m → K) :
    ∀ (l : List (Fin m)), l.Pairwise (· < ·) →
      cliffordToExplicit t (embList t l) = CliffordAlg.basis l.toFinset
  | [], _ => by
    simp only [embList, map_one, List.toFinset_nil]
    apply CliffordAlg.ext; intro U; simp [CliffordAlg.basis]
  | i :: l, hl => by
    obtain ⟨hi, hl'⟩ := List.pairwise_cons.mp hl
    simp only [embList, map_mul, cliffordToExplicit_ι_single, embList_to_explicit t l hl',
      List.toFinset_cons]
    exact CliffordAlg.gen_mul_basis_lt i l.toFinset (fun j hj => hi j (List.mem_toFinset.mp hj))

lemma sort_pairwise_lt {m : ℕ} (S : Finset (Fin m)) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle ⊢
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle i j hi hj hij) (fun h => (Nat.ne_of_lt hij) (hnd.getElem_inj_iff.mp h))

lemma embBasis_to_explicit {K : Type} [CommRing K] {m : ℕ} (t : Fin m → K) (S : Finset (Fin m)) :
    cliffordToExplicit t (embBasis t S) = CliffordAlg.basis S := by
  unfold embBasis
  rw [embList_to_explicit t (S.sort (· ≤ ·)) (sort_pairwise_lt S)]
  congr 1; ext x; simp

lemma cliffordToExplicit_surjective {K : Type} [CommRing K] {m : ℕ} (t : Fin m → K) :
    Function.Surjective (cliffordToExplicit t) := by
  intro x
  refine ⟨∑ S : Finset (Fin m), x.val S • embBasis t S, ?_⟩
  rw [map_sum]; simp only [map_smul, embBasis_to_explicit]
  exact CliffordAlg.sum_val_smul_basis x

lemma ι_single_sq {K : Type} [CommRing K] {m : ℕ} (t : Fin m → K) (i : Fin m) :
    CliffordAlgebra.ι (QuadraticMap.weightedSumSquares K t) (Pi.single i 1) *
      CliffordAlgebra.ι (QuadraticMap.weightedSumSquares K t) (Pi.single i 1) =
      algebraMap K _ (t i) := by
  rw [CliffordAlgebra.ι_sq_scalar]; congr 1
  rw [QuadraticMap.weightedSumSquares_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma ι_single_anticomm {K : Type} [CommRing K] {m : ℕ} (t : Fin m → K) {i j : Fin m} (hij : i ≠ j) :
    CliffordAlgebra.ι (QuadraticMap.weightedSumSquares K t) (Pi.single i 1) *
        CliffordAlgebra.ι (QuadraticMap.weightedSumSquares K t) (Pi.single j 1) =
      -(CliffordAlgebra.ι (QuadraticMap.weightedSumSquares K t) (Pi.single j 1) *
        CliffordAlgebra.ι (QuadraticMap.weightedSumSquares K t) (Pi.single i 1)) := by
  have hsum := CliffordAlgebra.ι_mul_ι_add_swap (Q := QuadraticMap.weightedSumSquares K t)
    (Pi.single i (1 : K)) (Pi.single j 1)
  have hpol : QuadraticMap.polar (QuadraticMap.weightedSumSquares K t)
      (Pi.single i 1) (Pi.single j 1) = 0 := by
    unfold QuadraticMap.polar
    simp only [QuadraticMap.weightedSumSquares_apply, Pi.add_apply, smul_eq_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k = i <;> by_cases hkj : k = j
    · exact absurd (hki.symm.trans hkj) hij
    · subst hki; simp [Pi.single_eq_of_ne hkj]
    · subst hkj; simp [Pi.single_eq_of_ne hki]
    · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
  rw [hpol, map_zero] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

lemma iota_single_mul_embList {K : Type} [CommRing K] {m : ℕ} (t : Fin m → K) :
    ∀ (l : List (Fin m)), l.Pairwise (· < ·) → ∀ i : Fin m,
      ∃ (c : K) (l' : List (Fin m)), l'.Pairwise (· < ·) ∧
        (∀ x ∈ l', x = i ∨ x ∈ l) ∧
        CliffordAlgebra.ι (QuadraticMap.weightedSumSquares K t) (Pi.single i 1) * embList t l =
          c • embList t l'
  | [], _, i => ⟨1, [i], List.pairwise_singleton _ _, fun x hx => Or.inl (List.mem_singleton.mp hx),
      by simp [embList]⟩
  | j :: l, hl, i => by
    obtain ⟨hj, hl'⟩ := List.pairwise_cons.mp hl
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · refine ⟨1, i :: j :: l, List.pairwise_cons.mpr ⟨fun k hk => ?_, hl⟩, fun x hx => ?_,
        by simp [embList]⟩
      · rcases List.mem_cons.mp hk with rfl | hk
        · exact hlt
        · exact lt_trans hlt (hj k hk)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr hx
    · refine ⟨t i, l, hl', fun x hx => Or.inr (List.mem_cons_of_mem _ hx), ?_⟩
      simp only [embList, ← mul_assoc, ι_single_sq, Algebra.smul_def]
    · obtain ⟨c, l', hl'_pair, hl'_mem, heq⟩ := iota_single_mul_embList t l hl' i
      have hj_lt : ∀ k ∈ l', j < k := fun k hk =>
        (hl'_mem k hk).elim (fun h => h ▸ hgt) (hj k)
      refine ⟨-c, j :: l', List.pairwise_cons.mpr ⟨hj_lt, hl'_pair⟩, fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr List.mem_cons_self
        · exact (hl'_mem x hx).elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem _ h))
      · simp only [embList, ← mul_assoc]
        rw [ι_single_anticomm t (ne_of_gt hgt), neg_mul, mul_assoc, heq, mul_smul_comm, neg_smul]

lemma embList_mem_span {K : Type} [CommRing K] {m : ℕ} (t : Fin m → K)
    (l : List (Fin m)) (hl : l.Pairwise (· < ·)) :
    embList t l ∈ Submodule.span K (Set.range (embBasis t)) := by
  have hsort : l.toFinset.sort (· ≤ ·) = l := by
    have hle : l.Pairwise (· ≤ ·) := hl.imp le_of_lt
    have hnd : l.Nodup := hl.imp ne_of_lt
    have h1 : (l.toFinset.sort (· ≤ ·)).Perm l := by
      rw [List.perm_ext_iff_of_nodup (l.toFinset.sort_nodup (· ≤ ·)) hnd]
      intro x; simp
    exact h1.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (l.toFinset.pairwise_sort (· ≤ ·)) hle
  have heq : embBasis t l.toFinset = embList t l := by unfold embBasis; rw [hsort]
  rw [← heq]; exact Submodule.subset_span (Set.mem_range_self l.toFinset)

lemma span_embBasis_eq_top {K : Type} [CommRing K] {m : ℕ} (t : Fin m → K) :
    Submodule.span K (Set.range (embBasis t)) = ⊤ := by
  let Q := QuadraticMap.weightedSumSquares K t
  have hmul_single : ∀ (i : Fin m) (x : CliffordAlgebra Q),
      x ∈ Submodule.span K (Set.range (embBasis t)) →
      CliffordAlgebra.ι Q (Pi.single i 1) * x ∈ Submodule.span K (Set.range (embBasis t)) := by
    intro i x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨S, rfl⟩
      obtain ⟨c, l', hl'_pair, _, hl'_eq⟩ :=
        iota_single_mul_embList t (S.sort (· ≤ ·)) (sort_pairwise_lt S) i
      change CliffordAlgebra.ι Q (Pi.single i 1) * embList t (S.sort (· ≤ ·)) ∈ _
      rw [hl'_eq]; exact Submodule.smul_mem _ c (embList_mem_span t l' hl'_pair)
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
    · intro r a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha
  have hmul_vec : ∀ (v : Fin m → K) (x : CliffordAlgebra Q),
      x ∈ Submodule.span K (Set.range (embBasis t)) →
      CliffordAlgebra.ι Q v * x ∈ Submodule.span K (Set.range (embBasis t)) := by
    intro v x hx
    have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : K) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, smul_mul_assoc]; exact Submodule.smul_mem _ (v i) (hmul_single i x hx)
  have hmul_all : ∀ (y : CliffordAlgebra Q), ∀ x ∈ Submodule.span K (Set.range (embBasis t)),
      y * x ∈ Submodule.span K (Set.range (embBasis t)) := by
    intro y
    induction y using CliffordAlgebra.induction with
    | algebraMap r => intro x hx; rw [← Algebra.smul_def]; exact Submodule.smul_mem _ r hx
    | ι v => exact hmul_vec v
    | mul a b ha hb => intro x hx; rw [mul_assoc]; exact ha _ (hb x hx)
    | add a b ha hb => intro x hx; rw [add_mul]; exact Submodule.add_mem _ (ha x hx) (hb x hx)
  rw [eq_top_iff]; intro y _
  have h1 : (1 : CliffordAlgebra Q) ∈ Submodule.span K (Set.range (embBasis t)) := by
    simpa [embBasis, embList] using Submodule.subset_span (Set.mem_range_self (f := embBasis t) ∅)
  simpa using hmul_all y 1 h1

lemma cliffordToExplicit_injective {K : Type} [CommRing K] {m : ℕ} (t : Fin m → K) :
    Function.Injective (cliffordToExplicit t) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  have hmem : x ∈ Submodule.span K (Set.range (embBasis t)) := by rw [span_embBasis_eq_top t]; trivial
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
  obtain ⟨c, rfl⟩ := hmem
  have hsum : (c.sum fun i a => a • embBasis t i) = ∑ S : Finset (Fin m), c S • embBasis t S :=
    Finsupp.sum_fintype c (fun i a => a • embBasis t i) (fun _ => zero_smul K _)
  rw [hsum] at hx ⊢
  have hmap : ∑ S : Finset (Fin m), c S • (CliffordAlg.basis S : CliffordAlg K m t) = 0 := by
    simpa only [map_sum, map_smul, embBasis_to_explicit] using hx
  have hc0 : ∀ S : Finset (Fin m), c S = 0 := by
    intro S
    have hval := congrArg (fun z : CliffordAlg K m t => z.val S) hmap
    have hsum_val : ∀ (T : Finset (Finset (Fin m))) (g : Finset (Fin m) → CliffordAlg K m t),
        (∑ U ∈ T, g U).val S = ∑ U ∈ T, (g U).val S := by
      intro T g
      induction T using Finset.induction_on with
      | empty => rfl
      | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hsum_val, Finset.sum_eq_single S] at hval
    · simpa [CliffordAlg.basis] using hval
    · intro U _ hne; simp [CliffordAlg.basis, hne.symm]
    · intro h; exact absurd (Finset.mem_univ S) h
  simp [hc0]

noncomputable def cliffordEquivExplicit {K : Type} [CommRing K] {m : ℕ} (t : Fin m → K) :
    CliffordAlgebra (QuadraticMap.weightedSumSquares K t) ≃ₐ[K] CliffordAlg K m t :=
  AlgEquiv.ofBijective (cliffordToExplicit t)
    ⟨cliffordToExplicit_injective t, cliffordToExplicit_surjective t⟩

noncomputable def evenMapOfIsometry {K M₁ M₂ : Type} [CommRing K]
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    {Q₁ : QuadraticForm K M₁} {Q₂ : QuadraticForm K M₂} (e : Q₁.IsometryEquiv Q₂) :
    CliffordAlgebra.even Q₁ →ₐ[K] CliffordAlgebra.even Q₂ :=
  CliffordAlgebra.even.lift Q₁
    { bilin := (CliffordAlgebra.even.ι Q₂).bilin.compl₁₂ e.toLinearMap e.toLinearMap
      contract := fun x => by
        change (CliffordAlgebra.even.ι Q₂).bilin (e x) (e x) = algebraMap K _ (Q₁ x)
        simpa only [e.map_app] using (CliffordAlgebra.even.ι Q₂).contract (e x)
      contract_mid := fun x y z => by
        change (CliffordAlgebra.even.ι Q₂).bilin (e x) (e y) *
          (CliffordAlgebra.even.ι Q₂).bilin (e y) (e z) =
          Q₁ y • (CliffordAlgebra.even.ι Q₂).bilin (e x) (e z)
        simpa only [e.map_app] using (CliffordAlgebra.even.ι Q₂).contract_mid (e x) (e y) (e z) }

lemma evenMapOfIsometry_comp_symm {K M₁ M₂ : Type} [CommRing K]
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    {Q₁ : QuadraticForm K M₁} {Q₂ : QuadraticForm K M₂} (e : Q₁.IsometryEquiv Q₂) :
    (evenMapOfIsometry e.symm).comp (evenMapOfIsometry e) = AlgHom.id K _ := by
  apply CliffordAlgebra.even.algHom_ext; apply CliffordAlgebra.EvenHom.ext
  apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
  change evenMapOfIsometry e.symm (evenMapOfIsometry e ((CliffordAlgebra.even.ι Q₁).bilin x y)) = _
  simp [evenMapOfIsometry]

noncomputable def evenEquivOfIsometry {K M₁ M₂ : Type} [CommRing K]
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    {Q₁ : QuadraticForm K M₁} {Q₂ : QuadraticForm K M₂} (e : Q₁.IsometryEquiv Q₂) :
    CliffordAlgebra.even Q₁ ≃ₐ[K] CliffordAlgebra.even Q₂ :=
  AlgEquiv.ofAlgHom (evenMapOfIsometry e) (evenMapOfIsometry e.symm)
    (evenMapOfIsometry_comp_symm e.symm) (evenMapOfIsometry_comp_symm e)

noncomputable def snocIsometry {K : Type} [CommRing K] {m : ℕ} (t : Fin m → K) :
    (CliffordAlgebra.EquivEven.Q' (QuadraticMap.weightedSumSquares K t)).IsometryEquiv
      (QuadraticMap.weightedSumSquares K (Fin.snoc (α := fun _ => K) t (-1))) :=
  { toFun := fun p => Fin.snoc (α := fun _ => K) p.1 p.2
    invFun := fun w => (Fin.init w, w (Fin.last m))
    left_inv := fun ⟨v, r⟩ => by ext i <;> simp [Fin.init, Fin.snoc_castSucc, Fin.snoc_last]
    right_inv := fun w => by
      ext i; refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc, Fin.init]
    map_add' := fun p q => by
      ext i; refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
    map_smul' := fun c p => by
      ext i; refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
    map_app' := fun ⟨v, r⟩ => by
      change QuadraticMap.weightedSumSquares K (Fin.snoc (α := fun _ => K) t (-1))
          (Fin.snoc (α := fun _ => K) v r) =
        CliffordAlgebra.EquivEven.Q' (QuadraticMap.weightedSumSquares K t) (v, r)
      rw [CliffordAlgebra.EquivEven.Q'_apply]
      simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul,
        Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      ring }

noncomputable def evenEquivScale {K : Type} [CommRing K] {n : ℕ} (a : Fin n → K)
    (s s_inv : K) (hs : s * s_inv = 1) :
    CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
      CliffordAlgebra.even (QuadraticMap.weightedSumSquares K (fun i => s * a i)) := by
  let Q₁ := QuadraticMap.weightedSumSquares K a
  let Q₂ := QuadraticMap.weightedSumSquares K (fun i => s * a i)
  have hQ : ∀ x, Q₂ x = s * Q₁ x := fun x => by
    simp only [Q₁, Q₂, QuadraticMap.weightedSumSquares_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  let fwd : CliffordAlgebra.even Q₁ →ₐ[K] CliffordAlgebra.even Q₂ :=
    CliffordAlgebra.even.lift Q₁
      { bilin := s_inv • (CliffordAlgebra.even.ι Q₂).bilin
        contract := fun x => by
          change s_inv • (CliffordAlgebra.even.ι Q₂).bilin x x = algebraMap K _ (Q₁ x)
          rw [(CliffordAlgebra.even.ι Q₂).contract, hQ x, Algebra.smul_def, ← map_mul]
          congr 1; calc s_inv * (s * Q₁ x) = (s * s_inv) * Q₁ x := by ring
            _ = Q₁ x := by rw [hs, one_mul]
        contract_mid := fun x y z => by
          change (s_inv • (CliffordAlgebra.even.ι Q₂).bilin x y) *
              (s_inv • (CliffordAlgebra.even.ι Q₂).bilin y z) =
            Q₁ y • (s_inv • (CliffordAlgebra.even.ι Q₂).bilin x z)
          rw [smul_mul_smul_comm, (CliffordAlgebra.even.ι Q₂).contract_mid, hQ y, smul_smul, smul_smul]
          congr 1; calc s_inv * s_inv * (s * Q₁ y) = (s * s_inv) * (Q₁ y * s_inv) := by ring
            _ = Q₁ y * s_inv := by rw [hs, one_mul] }
  let bwd : CliffordAlgebra.even Q₂ →ₐ[K] CliffordAlgebra.even Q₁ :=
    CliffordAlgebra.even.lift Q₂
      { bilin := s • (CliffordAlgebra.even.ι Q₁).bilin
        contract := fun x => by
          change s • (CliffordAlgebra.even.ι Q₁).bilin x x = algebraMap K _ (Q₂ x)
          rw [(CliffordAlgebra.even.ι Q₁).contract, hQ x, Algebra.smul_def, ← map_mul]
        contract_mid := fun x y z => by
          change (s • (CliffordAlgebra.even.ι Q₁).bilin x y) *
              (s • (CliffordAlgebra.even.ι Q₁).bilin y z) =
            Q₂ y • (s • (CliffordAlgebra.even.ι Q₁).bilin x z)
          rw [smul_mul_smul_comm, (CliffordAlgebra.even.ι Q₁).contract_mid, hQ y, smul_smul, smul_smul]
          congr 1; ring }
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply CliffordAlgebra.even.algHom_ext; apply CliffordAlgebra.EvenHom.ext
    apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
    change fwd (bwd ((CliffordAlgebra.even.ι Q₂).bilin x y)) = (CliffordAlgebra.even.ι Q₂).bilin x y
    simp only [bwd, CliffordAlgebra.even.lift_ι, LinearMap.smul_apply, map_smul, fwd, smul_smul,
      hs, one_smul]
  · apply CliffordAlgebra.even.algHom_ext; apply CliffordAlgebra.EvenHom.ext
    apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
    change bwd (fwd ((CliffordAlgebra.even.ι Q₁).bilin x y)) = (CliffordAlgebra.even.ι Q₁).bilin x y
    simp only [fwd, CliffordAlgebra.even.lift_ι, LinearMap.smul_apply, map_smul, bwd, smul_smul]
    rw [mul_comm s_inv s, hs, one_smul]

noncomputable def evenEquivExplicitRing {K : Type} [CommRing K] {m : ℕ} (a : Fin (m + 1) → K)
    (invLast : K) (hinv : a (Fin.last m) * invLast = 1) :
    CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
      CliffordAlg K m (fun i => -invLast * a i.castSucc) := by
  let s : K := -invLast
  let s_inv : K := -a (Fin.last m)
  have hs : s * s_inv = 1 := by
    dsimp only [s, s_inv]; rw [neg_mul_neg, mul_comm, hinv]
  let t : Fin m → K := fun i => s * a i.castSucc
  have hsnoc : (fun i : Fin (m + 1) => s * a i) = Fin.snoc (α := fun _ => K) t (-1) := by
    funext i; refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [s, Fin.snoc_last, neg_mul, mul_comm invLast (a (Fin.last m)), hinv]
    · simp [t, Fin.snoc_castSucc]
  let e1 := evenEquivScale a s s_inv hs
  let e2 : CliffordAlgebra.even (QuadraticMap.weightedSumSquares K (fun i => s * a i)) ≃ₐ[K]
      CliffordAlgebra.even (QuadraticMap.weightedSumSquares K (Fin.snoc (α := fun _ => K) t (-1))) :=
    hsnoc ▸ AlgEquiv.refl
  exact e1.trans (e2.trans ((evenEquivOfIsometry (snocIsometry t)).symm.trans
    ((CliffordAlgebra.equivEven (QuadraticMap.weightedSumSquares K t)).symm.trans
      (cliffordEquivExplicit t))))

noncomputable def evenEquivExplicit {K : Type} [Field K] {m : ℕ} (a : Fin (m + 1) → K)
    (ha_last : a (Fin.last m) ≠ 0) :
    CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
      CliffordAlg K m (fun i => -(a (Fin.last m))⁻¹ * a i.castSucc) :=
  evenEquivExplicitRing a (a (Fin.last m))⁻¹ (mul_inv_cancel₀ ha_last)

-- Section 3: `IsSimpleRing (CliffordAlg F (2 * d) c)` when `NeZero (2 : F)` and `∀ i, c i ≠ 0`

lemma even_erasure_parity_injective {I : Type*} [Fintype I] [DecidableEq I]
    (ev : Fintype.card I % 2 = 0) :
    Function.Injective (fun S : Finset I => fun k => (S.erase k).card % 2) := by
  intro S T eq
  have relation (k : I) := congrFun eq k
  have info (U : Finset I) (k : I) :
      (U.erase k).card + (if k ∈ U then 1 else 0) = U.card := by
    split_ifs with h
    · exact Finset.card_erase_add_one h
    · simp [Finset.erase_eq_of_notMem h]
  by_cases par : S.card % 2 = T.card % 2
  · ext k
    have a := info S k; have b := info T k
    have h : (S.erase k).card % 2 = (T.erase k).card % 2 := relation k
    by_cases s : k ∈ S <;> by_cases t : k ∈ T <;> simp_all <;> omega
  · have comp : S = Tᶜ := by
      ext k
      have a := info S k; have b := info T k
      have h : (S.erase k).card % 2 = (T.erase k).card % 2 := relation k
      by_cases s : k ∈ S <;> by_cases t : k ∈ T <;> simp_all
      all_goals omega
    have sum : S.card + T.card = Fintype.card I := by rw [comp, Finset.card_compl_add_card]
    omega

lemma cliffordAlg_isSimpleRing {F : Type} [Field F] [NeZero (2 : F)] {d : ℕ}
    (c : Fin (2 * d) → F) (hc : ∀ i, c i ≠ 0) :
    IsSimpleRing (CliffordAlg F (2 * d) c) := by
  classical
  rw [isSimpleRing_iff_isTwoSided_imp]
  refine ⟨nontrivial_of_ne (0 : CliffordAlg F (2 * d) c) 1 (fun h01 => (one_ne_zero (α := F)) (by simpa using congrArg (fun z : CliffordAlg F (2 * d) c => z.val ∅) h01.symm)), ?_⟩
  intro I hI
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ x ∈ I, x ≠ 0 := by
      by_contra h
      push_neg at h
      apply hbot
      ext x; simp only [Submodule.mem_bot]
      exact ⟨fun hx => h x hx, fun hx => hx ▸ I.zero_mem⟩
    let supp (x : CliffordAlg F (2 * d) c) : Finset (Finset (Fin (2 * d))) :=
      Finset.univ.filter (fun S => x.val S ≠ 0)
    have hsupp_pos : ∀ x : CliffordAlg F (2 * d) c, x ≠ 0 → 0 < (supp x).card := by
      intro x hx
      by_contra h0
      have hemp : supp x = ∅ := Finset.card_eq_zero.mp (by omega)
      apply hx; apply CliffordAlg.ext; intro U
      by_contra hU
      have : U ∈ supp x := Finset.mem_filter.mpr ⟨Finset.mem_univ U, hU⟩
      rw [hemp] at this; exact Finset.notMem_empty U this
    have hex_single : ∀ n : ℕ, (∃ x ∈ I, x ≠ 0 ∧ (supp x).card = n) →
        ∃ (S : Finset (Fin (2 * d))) (α : F), α ≠ 0 ∧ α • (CliffordAlg.basis S : CliffordAlg F (2 * d) c) ∈ I := by
      intro n
      refine Nat.strongRecOn n ?_
      intro n ih ⟨x, hxI, hx0, hcard⟩
      have hn_pos : 0 < n := hcard ▸ hsupp_pos x hx0
      by_cases hn1 : n = 1
      · obtain ⟨S, hS⟩ := Finset.card_eq_one.mp (hcard.trans hn1)
        have hSmem : S ∈ supp x := hS ▸ Finset.mem_singleton_self S
        have hxS : x.val S ≠ 0 := (Finset.mem_filter.mp hSmem).2
        have hx_eq : x = x.val S • (CliffordAlg.basis S : CliffordAlg F (2 * d) c) := by
          apply CliffordAlg.ext; intro U
          by_cases hU : U = S
          · subst hU; simp [CliffordAlg.basis]
          · have hnot : U ∉ supp x := by rw [hS]; simp [hU]
            have h0 : x.val U = 0 := by
              by_contra hnz; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ U, hnz⟩)
            simp [CliffordAlg.basis, hU, h0]
        exact ⟨S, x.val S, hxS, hx_eq ▸ hxI⟩
      · have hge2 : 1 < (supp x).card := by omega
        obtain ⟨S, hS, T, hT, hST⟩ := Finset.one_lt_card.mp hge2
        have hsep : ∃ i : Fin (2 * d), (S.erase i).card % 2 ≠ (T.erase i).card % 2 := by
          by_contra hsame
          push_neg at hsame
          exact hST (even_erasure_parity_injective (by simp) (funext hsame))
        obtain ⟨i, hi⟩ := hsep
        let sS : F := ((-1 : ℤ) ^ (S.erase i).card : ℤ)
        let sT : F := ((-1 : ℤ) ^ (T.erase i).card : ℤ)
        have hsS_sq : sS * sS = 1 := by
          dsimp only [sS]; rw [← Int.cast_mul, ← pow_add, ← two_mul, pow_mul]; norm_num
        have hsST : sS * sT = -1 := by
          have hodd : ((S.erase i).card + (T.erase i).card) % 2 = 1 := by omega
          dsimp only [sS, sT]
          rw [← Int.cast_mul, ← pow_add, ← Nat.div_add_mod ((S.erase i).card + (T.erase i).card) 2,
            hodd, pow_add, pow_mul]
          norm_num
        let y : CliffordAlg F (2 * d) c :=
          x + (sS * (c i)⁻¹) • ((CliffordAlg.gen i : CliffordAlg F (2 * d) c) * x * CliffordAlg.gen i)
        have hyI : y ∈ I := by
          have h1 : CliffordAlg.gen i * x ∈ I := I.mul_mem_left _ hxI
          have h2 : CliffordAlg.gen i * x * CliffordAlg.gen i ∈ I := hI.mul_mem_of_left _ h1
          have h3 : (sS * (c i)⁻¹) • (CliffordAlg.gen i * x * CliffordAlg.gen i) ∈ I := by
            rw [Algebra.smul_def]; exact I.mul_mem_left _ h2
          exact I.add_mem hxI h3
        have hy_val : ∀ U : Finset (Fin (2 * d)),
            y.val U = (1 + sS * (((-1 : ℤ) ^ (U.erase i).card : ℤ) : F)) * x.val U := by
          intro U
          simp only [y, CliffordAlg.add_val, CliffordAlg.smul_val, CliffordAlg.gen_mul_mul_gen_val]
          have hci : (c i)⁻¹ * c i = 1 := inv_mul_cancel₀ (hc i)
          calc x.val U + sS * (c i)⁻¹ * ((((-1 : ℤ) ^ (U.erase i).card : ℤ) : F) * c i * x.val U)
              = x.val U + sS * (((-1 : ℤ) ^ (U.erase i).card : ℤ) : F) * ((c i)⁻¹ * c i) * x.val U := by ring
            _ = (1 + sS * (((-1 : ℤ) ^ (U.erase i).card : ℤ) : F)) * x.val U := by rw [hci]; ring
        have hyS : y.val S ≠ 0 := by
          rw [hy_val S]
          change (1 + sS * sS) * x.val S ≠ 0
          rw [hsS_sq]
          have h2 : (1 + 1 : F) ≠ 0 := by simpa [one_add_one_eq_two] using NeZero.ne (2 : F)
          exact mul_ne_zero h2 (Finset.mem_filter.mp hS).2
        have hy0 : y ≠ 0 := fun h => hyS (by rw [h]; rfl)
        have hyT : y.val T = 0 := by
          rw [hy_val T]
          change (1 + sS * sT) * x.val T = 0
          rw [hsST]; ring
        have hss : supp y ⊂ supp x := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun U hU => ?_, fun heq => ?_⟩
          · have hyU := (Finset.mem_filter.mp hU).2
            rw [hy_val U] at hyU
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ U, fun hxU => hyU (by rw [hxU, mul_zero])⟩
          · have hTy : T ∈ supp y := heq ▸ hT
            exact (Finset.mem_filter.mp hTy).2 hyT
        exact ih (supp y).card (hcard ▸ Finset.card_lt_card hss) ⟨y, hyI, hy0, rfl⟩
    obtain ⟨x, hxI, hx0⟩ := hex
    obtain ⟨S, α, hα, hSmem⟩ := hex_single (supp x).card ⟨x, hxI, hx0, rfl⟩
    have hcw_ne : cliffWeight c S S ≠ 0 := by
      unfold cliffWeight cliffSign
      have hsign_ne : (((-1 : ℤ) ^ invCount S S : ℤ) : F) ≠ 0 := by
        rw [Int.cast_pow, Int.cast_neg, Int.cast_one]
        exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      have hprod_ne : (∏ i ∈ S ∩ S, c i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hc i
      exact mul_ne_zero hsign_ne hprod_ne
    have h1I : (1 : CliffordAlg F (2 * d) c) ∈ I := by
      have hmul : ((α * cliffWeight c S S)⁻¹ • (CliffordAlg.basis S : CliffordAlg F (2 * d) c)) *
          (α • CliffordAlg.basis S) ∈ I := I.mul_mem_left _ hSmem
      have heq1 : ((α * cliffWeight c S S)⁻¹ • (CliffordAlg.basis S : CliffordAlg F (2 * d) c)) *
          (α • CliffordAlg.basis S) = 1 := by
        rw [smul_mul_smul_comm, CliffordAlg.basis_mul_basis, symmDiff_self, smul_smul]
        have hcoef : (α * cliffWeight c S S)⁻¹ * α * cliffWeight c S S = 1 := by
          field_simp [hα, hcw_ne]
        rw [hcoef, one_smul]
        apply CliffordAlg.ext; intro U; simp [CliffordAlg.basis]
      rwa [heq1] at hmul
    exact (Ideal.eq_top_iff_one I).mpr h1I

-- Section 4: Matrix tensor base change & no-three-idempotents criteria

noncomputable def matrixTensorEquiv (K S D : Type) [CommRing K] [CommRing S] [Algebra K S]
    [Ring D] [Algebra K D] (n : ℕ) :
    S ⊗[K] Matrix (Fin n) (Fin n) D ≃ₐ[S] Matrix (Fin n) (Fin n) (S ⊗[K] D) := by
  let emb : Matrix (Fin n) (Fin n) D →ₐ[K] Matrix (Fin n) (Fin n) (S ⊗[K] D) :=
    { toFun := fun M i j => (1 : S) ⊗ₜ[K] M i j
      map_one' := by
        ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h, Algebra.TensorProduct.one_def]
      map_mul' := fun M N => by
        ext i j; simp only [Matrix.mul_apply, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      map_zero' := by ext i j; simp [Matrix.zero_apply]
      map_add' := fun M N => by
        ext i j
        change (1 : S) ⊗ₜ[K] (M i j + N i j) = (1 : S) ⊗ₜ[K] M i j + (1 : S) ⊗ₜ[K] N i j
        exact TensorProduct.tmul_add _ _ _
      commutes' := fun r => by
        ext i j; by_cases h : i = j
        · subst h
          simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, TensorProduct.smul_tmul,
            Algebra.TensorProduct.one_def]
        · simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, h] }
  let fwd : S ⊗[K] Matrix (Fin n) (Fin n) D →ₐ[S] Matrix (Fin n) (Fin n) (S ⊗[K] D) :=
    Algebra.TensorProduct.lift (Algebra.ofId S _) emb (fun s M => by
      ext i j
      simp only [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_apply])
  have hfwd_tmul : ∀ (s : S) (M : Matrix (Fin n) (Fin n) D), fwd (s ⊗ₜ[K] M) = s • emb M :=
    fun s M => by
      change Algebra.ofId S (Matrix (Fin n) (Fin n) (S ⊗[K] D)) s * emb M = s • emb M
      rw [Algebra.ofId_apply, ← Algebra.smul_def]
  let bwd : Matrix (Fin n) (Fin n) (S ⊗[K] D) →ₗ[S] S ⊗[K] Matrix (Fin n) (Fin n) D :=
    { toFun := fun M => ∑ i : Fin n, ∑ j : Fin n,
        (TensorProduct.map (LinearMap.id (R := K) (M := S))
          { toFun := fun d => Matrix.single i j d
            map_add' := fun d₁ d₂ => Matrix.single_add i j d₁ d₂
            map_smul' := fun r d => by
              ext u v; simp only [Matrix.smul_apply, Matrix.single_apply, RingHom.id_apply]
              split_ifs <;> simp }) (M i j)
      map_add' := fun M N => by
        simp only [Matrix.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun s M => by
        simp only [Matrix.smul_apply, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        induction M i j using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
        | tmul t d => simp [TensorProduct.smul_tmul', smul_eq_mul] }
  have hfg : ∀ M : Matrix (Fin n) (Fin n) (S ⊗[K] D), fwd (bwd M) = M := by
    intro M
    ext i j
    have hentry : ∀ (a b : Fin n) (x : S ⊗[K] D),
        (fwd ((TensorProduct.map (LinearMap.id (R := K) (M := S))
          { toFun := fun d => Matrix.single a b d
            map_add' := fun d₁ d₂ => Matrix.single_add a b d₁ d₂
            map_smul' := fun r d => by
              ext u v; simp only [Matrix.smul_apply, Matrix.single_apply, RingHom.id_apply]
              split_ifs <;> simp }) x)) i j =
          if a = i ∧ b = j then x else 0 := by
      intro a b x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv =>
        rw [map_add, map_add, Matrix.add_apply, hu, hv]
        split_ifs <;> simp
      | tmul s d =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hfwd_tmul]
        change s • ((1 : S) ⊗ₜ[K] Matrix.single a b d i j) = _
        rw [Matrix.single_apply]
        split_ifs <;> simp [TensorProduct.smul_tmul']
    dsimp only [bwd, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum, Matrix.sum_apply, Finset.sum_eq_single i]
    · rw [map_sum, Matrix.sum_apply, Finset.sum_eq_single j]
      · rw [hentry i j (M i j)]; simp
      · intro b _ hb; rw [hentry i b (M i b)]; simp [hb]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro a _ ha
      rw [map_sum, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [hentry a b (M a b)]; simp [ha]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hgf : ∀ z : S ⊗[K] Matrix (Fin n) (Fin n) D, bwd (fwd z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul s M =>
      have h1 : fwd (s ⊗ₜ[K] M) = Matrix.of (fun i j => s ⊗ₜ[K] M i j) := by
        rw [hfwd_tmul]
        ext i j
        change s • ((1 : S) ⊗ₜ[K] M i j) = s ⊗ₜ[K] M i j
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h1]
      dsimp only [bwd, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [Matrix.of_apply, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk]
      have hM : ∑ i : Fin n, ∑ j : Fin n, Matrix.single i j (M i j) = M := by
        ext i j
        rw [Matrix.sum_apply, Finset.sum_eq_single i]
        · rw [Matrix.sum_apply, Finset.sum_eq_single j]
          · simp [Matrix.single_apply]
          · intro b _ hb; simp [Matrix.single_apply, hb]
          · intro h; exact absurd (Finset.mem_univ j) h
        · intro a _ ha
          rw [Matrix.sum_apply]
          refine Finset.sum_eq_zero fun b _ => by simp [Matrix.single_apply, ha]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hinner : ∀ i : Fin n,
          ∑ j : Fin n, s ⊗ₜ[K] Matrix.single i j (M i j) = s ⊗ₜ[K] ∑ j : Fin n, Matrix.single i j (M i j) :=
        fun i => by rw [TensorProduct.tmul_sum]
      simp_rw [hinner]
      rw [← TensorProduct.tmul_sum, hM]
  exact AlgEquiv.ofLinearEquiv (LinearEquiv.ofLinear fwd.toLinearMap bwd
    (LinearMap.ext hfg) (LinearMap.ext hgf)) (map_one fwd) (map_mul fwd)

lemma matrix_rank_lt_three_of_no_three_idem {D : Type*} [DivisionRing D] {n : ℕ}
    (h : ∀ e : Fin 3 → Matrix (Fin n) (Fin n) D,
      (∀ i, e i * e i = e i) → (∀ i j, i ≠ j → e i * e j = 0) → ∃ i, e i = 0) :
    n < 3 := by
  by_contra hge
  push_neg at hge
  let e : Fin 3 → Matrix (Fin n) (Fin n) D := fun i =>
    Matrix.single ⟨i.val, by omega⟩ ⟨i.val, by omega⟩ 1
  obtain ⟨i, hi⟩ := h e
    (fun i => by
      ext r c
      simp only [e, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
      · by_cases hr : ⟨i.val, by omega⟩ = r <;> by_cases hc : ⟨i.val, by omega⟩ = c <;> simp [hr, hc]
      · intro k _ hk; simp [hk.symm]
      · intro h; exact absurd (Finset.mem_univ _) h)
    (fun i j hij => by
      ext r c
      simp only [e, Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with h1 h2
      · exfalso; apply hij; apply Fin.ext
        have := congrArg Fin.val (h1.2.trans h2.1.symm); exact this
      · simp
      · simp
      · simp)
  have h1 := congrFun (congrFun hi ⟨i.val, by omega⟩) ⟨i.val, by omega⟩
  simp [e, Matrix.single_apply] at h1

lemma no_three_idem_matrix_two {D : Type*} [DivisionRing D] :
    ∀ e : Fin 3 → Matrix (Fin 2) (Fin 2) D,
      (∀ i, e i * e i = e i) → (∀ i j, i ≠ j → e i * e j = 0) → ∃ i, e i = 0 := by
  intro e hidem horth
  by_contra hall
  push_neg at hall
  -- Right multiplication `v ↦ v ᵥ* M` is left `D`-linear on `Fin 2 → D`.
  let rowMul (M : Matrix (Fin 2) (Fin 2) D) : (Fin 2 → D) →ₗ[D] (Fin 2 → D) :=
    { toFun := fun v j => ∑ k : Fin 2, v k * M k j
      map_add' := fun u v => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => mul_assoc c (v k) (M k j) }
  have hcomp : ∀ (M N : Matrix (Fin 2) (Fin 2) D) (v : Fin 2 → D),
      rowMul N (rowMul M v) = rowMul (M * N) v := by
    intro M N v; ext j
    simp only [rowMul, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_assoc _ _ _
  have hv_ex : ∀ i : Fin 3, ∃ v : Fin 2 → D, v ≠ 0 ∧ rowMul (e i) v = v := by
    intro i
    have hne : ∃ r c : Fin 2, e i r c ≠ 0 := by
      by_contra h0; push_neg at h0
      exact hall i (Matrix.ext fun r c => h0 r c)
    obtain ⟨r, c, hrc⟩ := hne
    let v : Fin 2 → D := rowMul (e i) (Pi.single r 1)
    refine ⟨v, fun hv0 => hrc (by
      have := congrFun hv0 c
      fin_cases r <;> simpa [v, rowMul, Pi.single_apply] using this), ?_⟩
    rw [hcomp, hidem i]
  choose v hv_ne hv_fix using hv_ex
  have hlin : LinearIndependent D v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have happ := congrArg (rowMul (e i)) hg
    rw [map_sum, map_zero] at happ
    have hterm : ∀ j : Fin 3, rowMul (e i) (g j • v j) = if j = i then g i • v i else 0 := by
      intro j
      rw [map_smul]
      by_cases hij : j = i
      · subst hij; rw [if_pos rfl, hv_fix j]
      · rw [if_neg hij, ← hv_fix j, hcomp, horth j i hij]
        have h0 : rowMul (0 : Matrix (Fin 2) (Fin 2) D) (v j) = 0 := by ext k; simp [rowMul]
        rw [h0, smul_zero]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at happ
    exact (smul_eq_zero.mp happ).resolve_right (hv_ne i)
  have hcard := hlin.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin] at hcard
  omega

lemma no_three_idem_quadratic_tensor {L D : Type*} [Field L] [DivisionRing D] [Algebra L D]
    (δ : L) :
    ∀ e : Fin 3 → QuadraticAlgebra L δ 0 ⊗[L] D,
      (∀ i, e i * e i = e i) → (∀ i j, i ≠ j → e i * e j = 0) → ∃ i, e i = 0 := by
  intro e hidem horth
  by_contra hall
  push_neg at hall
  let B := QuadraticAlgebra L δ 0 ⊗[L] D
  -- Left `D`-module structure on `B` via `d • (q ⊗ x) = q ⊗ (d * x)`
  let embD : D →+* B := (Algebra.TensorProduct.includeRight (R := L) (A := QuadraticAlgebra L δ 0) (B := D)).toRingHom
  letI : Module D B := Module.compHom B embD
  have hsmul_mul : ∀ (d : D) (x y : B), (d • x) * y = d • (x * y) := fun d x y => mul_assoc _ x y
  let rightMul (a : B) : B →ₗ[D] B :=
    { toFun := fun x => x * a
      map_add' := fun x y => add_mul x y a
      map_smul' := fun d x => hsmul_mul d x a }
  have hlin : LinearIndependent D e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have happ := congrArg (rightMul (e i)) hg
    rw [map_sum, map_zero] at happ
    have hterm : ∀ j : Fin 3, rightMul (e i) (g j • e j) = if j = i then g i • e i else 0 := by
      intro j
      rw [map_smul]
      by_cases hij : j = i
      · subst hij; rw [if_pos rfl]; change g j • (e j * e j) = _; rw [hidem j]
      · rw [if_neg hij]; change g j • (e j * e i) = 0; rw [horth j i hij, smul_zero]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at happ
    exact (smul_eq_zero.mp happ).resolve_right (hall i)
  -- `B ≃ₗ[D] Fin 2 → D` via `(q ⊗ x) ↦ ![q.re • x, q.im • x]`
  let w : QuadraticAlgebra L δ 0 := QuadraticAlgebra.omega
  let toFun2 : B →ₗ[D] (Fin 2 → D) :=
    let reL : B →ₗ[L] D :=
      (TensorProduct.lid L D).toLinearMap.comp ((QuadraticAlgebra.reₗ δ 0).rTensor D)
    let imL : B →ₗ[L] D :=
      (TensorProduct.lid L D).toLinearMap.comp ((QuadraticAlgebra.imₗ δ 0).rTensor D)
    have hre_tmul : ∀ (q : QuadraticAlgebra L δ 0) (y : D), reL (q ⊗ₜ[L] y) = q.re • y := by
      intro q y
      change (TensorProduct.lid L D) ((QuadraticAlgebra.reₗ δ 0).rTensor D (q ⊗ₜ[L] y)) = q.re • y
      rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
      rfl
    have him_tmul : ∀ (q : QuadraticAlgebra L δ 0) (y : D), imL (q ⊗ₜ[L] y) = q.im • y := by
      intro q y
      change (TensorProduct.lid L D) ((QuadraticAlgebra.imₗ δ 0).rTensor D (q ⊗ₜ[L] y)) = q.im • y
      rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
      rfl
    { toFun := fun x i => if i = 0 then reL x else imL x
      map_add' := fun x y => by ext i; by_cases hi : i = 0 <;> simp [hi, map_add]
      map_smul' := fun d x => by
        ext i
        change (if i = 0 then reL (embD d * x) else imL (embD d * x)) =
          d * (if i = 0 then reL x else imL x)
        have hre : ∀ z : B, reL (embD d * z) = d * reL z := by
          intro z
          induction z using TensorProduct.induction_on with
          | zero => simp
          | add u v hu hv => rw [mul_add, map_add, map_add, mul_add, hu, hv]
          | tmul q y =>
            change reL (((1 : QuadraticAlgebra L δ 0) ⊗ₜ[L] d) * (q ⊗ₜ[L] y)) = d * reL (q ⊗ₜ[L] y)
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hre_tmul, hre_tmul, Algebra.mul_smul_comm]
        have him : ∀ z : B, imL (embD d * z) = d * imL z := by
          intro z
          induction z using TensorProduct.induction_on with
          | zero => simp
          | add u v hu hv => rw [mul_add, map_add, map_add, mul_add, hu, hv]
          | tmul q y =>
            change imL (((1 : QuadraticAlgebra L δ 0) ⊗ₜ[L] d) * (q ⊗ₜ[L] y)) = d * imL (q ⊗ₜ[L] y)
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, him_tmul, him_tmul, Algebra.mul_smul_comm]
        split_ifs <;> [exact hre x; exact him x] }
  have htoFun2_inj : Function.Injective toFun2 := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hre0 : ((TensorProduct.lid L D).toLinearMap.comp ((QuadraticAlgebra.reₗ δ 0).rTensor D)) x = 0 := by
      simpa [toFun2] using congrFun hx 0
    have him0 : ((TensorProduct.lid L D).toLinearMap.comp ((QuadraticAlgebra.imₗ δ 0).rTensor D)) x = 0 := by
      simpa [toFun2] using congrFun hx 1
    have hdecomp : ∀ z : B, ∃ a b : D, z = (1 : QuadraticAlgebra L δ 0) ⊗ₜ[L] a + w ⊗ₜ[L] b := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨0, 0, by simp⟩
      | tmul q y =>
        obtain ⟨r, s⟩ := q
        refine ⟨r • y, s • y, ?_⟩
        rw [QuadraticAlgebra.mk_eq_add_smul_omega, TensorProduct.add_tmul]
        simp [w, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
      | add u v hu hv =>
        obtain ⟨a, b, rfl⟩ := hu; obtain ⟨c, d, rfl⟩ := hv
        exact ⟨a + c, b + d, by simp only [TensorProduct.tmul_add]; abel⟩
    obtain ⟨a, b, rfl⟩ := hdecomp x
    have hre1 : (1 : QuadraticAlgebra L δ 0).re = 1 := rfl
    have him1 : (1 : QuadraticAlgebra L δ 0).im = 0 := rfl
    have ha : a = 0 := by simpa [w, hre1] using hre0
    have hb : b = 0 := by simpa [w, him1] using him0
    simp [ha, hb]
  have hlin2 : LinearIndependent D (toFun2 ∘ e) := hlin.map' toFun2 (LinearMap.ker_eq_bot.mpr htoFun2_inj)
  have hcard := hlin2.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin] at hcard
  omega

-- Section 5: Merkurjev's polynomial lattice straightening (adapted from even.lean)

noncomputable def polynomialImage (K A : Type*) [Field K] [Ring A] [Algebra K A] :
    A[X] →ₐ[K] RatFunc K ⊗[K] A :=
  let s := IsScalarTower.toAlgHom K K[X] (RatFunc K)
  let f := Algebra.TensorProduct.map s (AlgHom.id K A)
  let e := (polyEquivTensor K A).trans (Algebra.TensorProduct.comm K A K[X])
  f.comp e.toAlgHom

lemma polynomialImage_injective (K A : Type*) [Field K] [Ring A] [Algebra K A] :
    Function.Injective (polynomialImage K A) := by
  let s := IsScalarTower.toAlgHom K K[X] (RatFunc K)
  let f := Algebra.TensorProduct.map s (AlgHom.id K A)
  let e := (polyEquivTensor K A).trans (Algebra.TensorProduct.comm K A K[X])
  have hf : Function.Injective f :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := A) s.toLinearMap (RatFunc.algebraMap_injective K)
  exact hf.comp e.injective

lemma polynomialImage_C (K A : Type*) [Field K] [Ring A] [Algebra K A] (a : A) :
    polynomialImage K A (C a) = (1 : RatFunc K) ⊗ₜ[K] a := by
  simp [polynomialImage, Algebra.TensorProduct.includeLeft_apply]

lemma polynomialImage_map (K A : Type*) [Field K] [Ring A] [Algebra K A] (p : K[X]) :
    polynomialImage K A (p.map (algebraMap K A)) = (algebraMap K[X] (RatFunc K) p) ⊗ₜ[K] (1 : A) := by
  have h : polyEquivTensor K A (p.map (algebraMap K A)) = (1 : A) ⊗ₜ[K] p := by
    apply (polyEquivTensor K A).symm.injective
    rw [AlgEquiv.symm_apply_apply, polyEquivTensor_symm_apply_tmul_eq_smul, one_smul]
  simp [polynomialImage, h]

lemma polynomialImage_clear (K A : Type*) [Field K] [Ring A] [Algebra K A]
    (xs : List (RatFunc K ⊗[K] A)) :
    ∃ p : K[X], p ≠ 0 ∧ ∀ x ∈ xs, ∃ q : A[X], polynomialImage K A q =
      algebraMap (RatFunc K) _ (algebraMap K[X] (RatFunc K) p) * x := by
  let s := IsScalarTower.toAlgHom K K[X] (RatFunc K)
  let j := polynomialImage K A
  have mult (p : K[X]) (u : A[X]) : j (p.map (algebraMap K A) * u) = s p • j u := by
    rw [map_mul, Algebra.smul_def]
    exact congrArg (· * j u) (polynomialImage_map K A p)
  have clear (a : RatFunc K ⊗[K] A) : ∃ (p : K[X]) (b : A[X]), p ≠ 0 ∧ j b = s p • a := by
    induction a using TensorProduct.induction_on with
    | zero => exact ⟨1, 0, one_ne_zero, by simp⟩
    | tmul r d =>
      refine ⟨r.denom, r.num.map (algebraMap K A) * C d, r.denom_ne_zero, ?_⟩
      have den : s r.denom * r = s r.num := by
        have nz : s r.denom ≠ 0 := RatFunc.algebraMap_ne_zero r.denom_ne_zero
        exact (mul_comm _ _).trans ((eq_div_iff nz).mp (RatFunc.num_div_denom r).symm)
      rw [mult, show j (C d) = _ from polynomialImage_C K A d, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one, den]
    | add a b ha hb =>
      obtain ⟨p, u, hp, hu⟩ := ha; obtain ⟨q, v, hq, hv⟩ := hb
      refine ⟨p * q, q.map (algebraMap K A) * u + p.map (algebraMap K A) * v, mul_ne_zero hp hq, ?_⟩
      rw [map_add, mult, mult, hu, hv, smul_smul, smul_smul, mul_comm (s q), map_mul, smul_add]
  suffices ∃ p : K[X], p ≠ 0 ∧ ∀ x ∈ xs, ∃ q : A[X], j q = s p • x by
    obtain ⟨p, hp, h⟩ := this
    refine ⟨p, hp, fun x hx => ?_⟩
    obtain ⟨q, hq⟩ := h x hx
    exact ⟨q, by rw [show polynomialImage K A q = s p • x from hq, Algebra.smul_def]; rfl⟩
  induction xs with
  | nil => exact ⟨1, one_ne_zero, by simp⟩
  | cons x xs ih =>
    obtain ⟨p, u, hp, hu⟩ := clear x; obtain ⟨q, hq, htail⟩ := ih
    refine ⟨p * q, mul_ne_zero hp hq, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨q.map (algebraMap K A) * u, by rw [mult, hu, smul_smul, mul_comm (s q), map_mul]⟩
    · obtain ⟨v, hv⟩ := htail y hy
      exact ⟨p.map (algebraMap K A) * v, by rw [mult, hv, smul_smul, map_mul]⟩

lemma polynomialImage_clear_central (K A : Type*) [Field K] [Ring A] [Algebra K A] [Nontrivial A]
    (xs : List (RatFunc K ⊗[K] A)) :
    ∃ z : RatFunc K ⊗[K] A, z ≠ 0 ∧ (∀ x, Commute z x) ∧
      (∀ x ∈ xs, ∃ q : A[X], polynomialImage K A q = z * x) ∧
      ∃ p : K[X], polynomialImage K A (p.map (algebraMap K A)) = z := by
  obtain ⟨p, hp, h⟩ := polynomialImage_clear K A xs
  let z := algebraMap (RatFunc K) (RatFunc K ⊗[K] A) (algebraMap K[X] (RatFunc K) p)
  have eq : polynomialImage K A (p.map (algebraMap K A)) = z := polynomialImage_map K A p
  have nz : z ≠ 0 := fun hz => hp (Polynomial.map_injective (algebraMap K A) (algebraMap K A).injective
    ((polynomialImage_injective K A (eq.trans (hz.trans (map_zero _).symm))).trans (Polynomial.map_zero _).symm))
  exact ⟨z, nz, Algebra.commutes _, h, p, eq⟩

lemma ratFunc_noZeroDivisors (K A : Type*) [Field K] [Ring A] [Algebra K A] [NoZeroDivisors A] :
    NoZeroDivisors (RatFunc K ⊗[K] A) := by
  classical
  let j : K[X] →ₐ[K] RatFunc K := IsScalarTower.toAlgHom K K[X] (RatFunc K)
  let f : K[X] ⊗[K] A →ₐ[K] RatFunc K ⊗[K] A := Algebra.TensorProduct.map j (AlgHom.id K A)
  have hf : Function.Injective f :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := A) j.toLinearMap (RatFunc.algebraMap_injective K)
  let eqv := (Algebra.TensorProduct.comm K K[X] A).trans (polyEquivTensor K A).symm
  letI : NoZeroDivisors (K[X] ⊗[K] A) :=
    Function.Injective.noZeroDivisors eqv eqv.injective (map_zero _) (map_mul _)
  have scal (p : K[X]) (a : K[X] ⊗[K] A) : f (p • a) = j p • f a := by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul q d =>
      simp only [TensorProduct.smul_tmul', smul_eq_mul, f, Algebra.TensorProduct.map_tmul, map_mul, AlgHom.id_apply]
    | add _ _ ih ih' => rw [smul_add, map_add, ih, ih', map_add, smul_add]
  have clear (a : RatFunc K ⊗[K] A) : ∃ (p : K[X]) (b : K[X] ⊗[K] A), p ≠ 0 ∧ f b = j p • a := by
    induction a using TensorProduct.induction_on with
    | zero => exact ⟨1, 0, one_ne_zero, by simp⟩
    | tmul r d =>
      refine ⟨r.denom, r.num ⊗ₜ[K] d, r.denom_ne_zero, ?_⟩
      have den : j r.denom * r = j r.num := by
        have nz : j r.denom ≠ 0 := RatFunc.algebraMap_ne_zero r.denom_ne_zero
        exact (mul_comm _ _).trans ((eq_div_iff nz).mp (RatFunc.num_div_denom r).symm)
      rw [TensorProduct.smul_tmul', smul_eq_mul, den]; rfl
    | add a b ha hb =>
      obtain ⟨p, u, hp, hu⟩ := ha; obtain ⟨q, v, hq, hv⟩ := hb
      refine ⟨p * q, q • u + p • v, mul_ne_zero hp hq, ?_⟩
      rw [map_add, scal, scal, hu, hv, smul_smul, smul_smul, mul_comm (j q), map_mul, smul_add]
  constructor
  intro x y xy
  obtain ⟨p, u, hp, hu⟩ := clear x; obtain ⟨q, v, hq, hv⟩ := clear y
  have uv : u * v = 0 := hf (by
    rw [map_mul, hu, hv, map_zero, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, xy, smul_zero, smul_zero])
  rcases eq_zero_or_eq_zero_of_mul_eq_zero uv with h | h
  · exact Or.inl ((smul_eq_zero.mp (hu.symm.trans (h ▸ map_zero f))).resolve_left (RatFunc.algebraMap_ne_zero hp))
  · exact Or.inr ((smul_eq_zero.mp (hv.symm.trans (h ▸ map_zero f))).resolve_left (RatFunc.algebraMap_ne_zero hq))

lemma polynomial_right_principal {D : Type*} [DivisionRing D] (I : AddSubgroup D[X])
    (nonzero : ∃ p ∈ I, p ≠ 0) (right : ∀ p ∈ I, ∀ q : D[X], p * q ∈ I) :
    ∃ u ∈ I, u.Monic ∧ ∀ p ∈ I, ∃ q, p = u * q := by
  classical
  let property (n : ℕ) := ∃ p ∈ I, p ≠ 0 ∧ p.natDegree = n
  have inhabited : ∃ n, property n := by obtain ⟨p, hp, nz⟩ := nonzero; exact ⟨p.natDegree, p, hp, nz, rfl⟩
  obtain ⟨p, hp, np, degr⟩ := Nat.find_spec inhabited
  let u := p * C p.leadingCoeff⁻¹
  have mon : u.Monic := monic_mul_leadingCoeff_inv np
  have inI : u ∈ I := right p hp _
  have du : u.natDegree = Nat.find inhabited := by
    dsimp [u]; rw [natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr np)), degr]
  refine ⟨u, inI, mon, fun v hv => ?_⟩
  have sum := modByMonic_add_div v u
  have inside : v %ₘ u ∈ I := by rw [eq_sub_of_add_eq sum]; exact I.sub_mem hv (right u inI (v /ₘ u))
  have zero : v %ₘ u = 0 := by
    by_contra ne
    have low := natDegree_lt_natDegree ne (degree_modByMonic_lt v mon)
    have high : Nat.find inhabited ≤ (v %ₘ u).natDegree := Nat.find_min' inhabited ⟨v %ₘ u, inside, ne, rfl⟩
    omega
  exact ⟨v /ₘ u, by simpa [zero] using sum.symm⟩

lemma principal_fractional_lattice {D E : Type*} [DivisionRing D] [DivisionRing E]
    (j : D[X] →+* E) (inj : Function.Injective j) (L : AddSubgroup E)
    (nonzero : ∃ x ∈ L, x ≠ 0) (right : ∀ x ∈ L, ∀ p : D[X], x * j p ∈ L)
    (clear : ∃ c : E, c ≠ 0 ∧ ∀ x ∈ L, ∃ p, j p = c * x) :
    ∃ u ∈ L, u ≠ 0 ∧ ∀ x ∈ L, ∃ p : D[X], x = u * j p := by
  classical
  obtain ⟨c, hc, denom⟩ := clear
  let I : AddSubgroup D[X] :=
    { carrier := {p | c⁻¹ * j p ∈ L}
      zero_mem' := by simp
      add_mem' := fun hx hy => by change c⁻¹ * j (_ + _) ∈ L; simpa only [map_add, mul_add] using L.add_mem hx hy
      neg_mem' := fun hx => by change c⁻¹ * j (-_) ∈ L; simpa only [map_neg, mul_neg] using L.neg_mem hx }
  have stable (p : D[X]) (hp : p ∈ I) (q : D[X]) : p * q ∈ I := by
    change c⁻¹ * j (p * q) ∈ L; rw [map_mul, ← mul_assoc]; exact right _ hp _
  have inhabited : ∃ p ∈ I, p ≠ 0 := by
    obtain ⟨x, hx, xne⟩ := nonzero; obtain ⟨a, ha⟩ := denom _ hx
    refine ⟨a, by change c⁻¹ * j a ∈ L; rwa [ha, inv_mul_cancel_left₀ hc], fun az => ?_⟩
    rw [az, map_zero] at ha; exact (mul_ne_zero hc xne) ha.symm
  obtain ⟨p, hp, mon, gen⟩ := polynomial_right_principal I inhabited stable
  have nonzeroP : j p ≠ 0 := fun h => mon.ne_zero (inj ((map_zero j).symm ▸ h))
  refine ⟨c⁻¹ * j p, hp, mul_ne_zero (inv_ne_zero hc) nonzeroP, fun x hx => ?_⟩
  obtain ⟨v, hv⟩ := denom x hx
  have eq : c⁻¹ * j v = x := by rw [hv, inv_mul_cancel_left₀ hc]
  obtain ⟨q, hq⟩ := gen v (by change c⁻¹ * j v ∈ L; rwa [eq])
  exact ⟨q, by rw [← eq, hq, map_mul, mul_assoc]⟩

lemma simultaneous_polynomial {D E : Type*} [DivisionRing D] [DivisionRing E]
    (j : D[X] →+* E) (inj : Function.Injective j) (L : AddSubgroup E)
    (nonzero : ∃ x ∈ L, x ≠ 0) (right : ∀ x ∈ L, ∀ p : D[X], x * j p ∈ L)
    (clear : ∃ c : E, c ≠ 0 ∧ ∀ x ∈ L, ∃ p, j p = c * x)
    (Y : Set E) (stable : ∀ y ∈ Y, ∀ x ∈ L, y * x ∈ L) :
    ∃ u : E, u ≠ 0 ∧ ∀ y ∈ Y, ∃ p : D[X], j p = u⁻¹ * y * u := by
  obtain ⟨u, hu, une, gen⟩ := principal_fractional_lattice j inj L nonzero right clear
  refine ⟨u, une, fun y hy => ?_⟩
  obtain ⟨p, eq⟩ := gen (y * u) (stable y hy u hu)
  exact ⟨p, by rw [mul_assoc, eq, inv_mul_cancel_left₀ une]⟩

lemma stable_words {R E : Type*} [CommRing R] [Ring E] [Algebra R E]
    (ys : List E) (anti : ys.Pairwise fun a b => b * a = -(a * b))
    (square : ∀ y ∈ ys, ∃ c : R, y * y = algebraMap R E c) :
    ∃ words : List E, 1 ∈ words ∧ ∀ y ∈ ys, ∀ u ∈ words,
      ∃ v ∈ words, ∃ c : R, y * u = v * algebraMap R E c := by
  induction ys with
  | nil => exact ⟨[1], by simp, by simp⟩
  | cons a ys ih =>
    obtain ⟨comm, rest⟩ := List.pairwise_cons.mp anti
    obtain ⟨tail, one, stable⟩ := ih rest (fun _ h => square _ (List.mem_cons_of_mem _ h))
    let all := tail ++ tail.map (fun v => a * v)
    have old {v : E} (h : v ∈ tail) : v ∈ all := List.mem_append_left _ h
    have new {v : E} (h : v ∈ tail) : a * v ∈ all := List.mem_append_right _ (List.mem_map.mpr ⟨v, h, rfl⟩)
    refine ⟨all, old one, fun y hy u hu => ?_⟩
    have hu' := List.mem_append.mp hu
    rcases List.mem_cons.mp hy with rfl | hy
    · rcases hu' with h | h
      · exact ⟨y * u, new h, 1, by simp⟩
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
        obtain ⟨c, hc⟩ := square y List.mem_cons_self
        exact ⟨v, old hv, c, by rw [← mul_assoc, hc, Algebra.commutes]⟩
    · rcases hu' with h | h
      · obtain ⟨v, hv, c, hc⟩ := stable y hy u h; exact ⟨v, old hv, c, hc⟩
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
        obtain ⟨w, hw, c, hc⟩ := stable y hy v hv
        exact ⟨a * w, new hw, -c, by rw [← mul_assoc, comm y hy, neg_mul, mul_assoc, hc, ← mul_assoc, map_neg, mul_neg]⟩

lemma stable_lattice {D E R : Type*} [DivisionRing D] [DivisionRing E] [CommRing R] [Algebra R E]
    (j : Polynomial D →+* E) (as_poly : ∀ r : R, ∃ p, j p = algebraMap R E r)
    (clear : ∀ w : List E, ∃ c : E, c ≠ 0 ∧ ∀ v ∈ w, ∃ p, j p = c * v)
    (ys : List E) (anti : ys.Pairwise fun a b => b * a = -(a * b))
    (square : ∀ y ∈ ys, ∃ c : R, y * y = algebraMap R E c) :
    ∃ L : AddSubgroup E, (1 : E) ∈ L ∧
      (∀ x ∈ L, ∀ p : Polynomial D, x * j p ∈ L) ∧
      (∃ c : E, c ≠ 0 ∧ ∀ x ∈ L, ∃ p, j p = c * x) ∧
      ∀ y ∈ ys, ∀ x ∈ L, y * x ∈ L := by
  classical
  obtain ⟨words, one, stable⟩ := stable_words ys anti square
  let L := AddSubgroup.closure {x : E | ∃ v ∈ words, ∃ p : Polynomial D, x = v * j p}
  have term (v : E) (hv : v ∈ words) (p : Polynomial D) : v * j p ∈ L :=
    AddSubgroup.subset_closure ⟨v, hv, p, rfl⟩
  obtain ⟨c, nz, clears⟩ := clear words
  refine ⟨L, by simpa using term 1 one 1, ?_, ⟨c, nz, ?_⟩, ?_⟩
  · intro x hx p
    induction hx using AddSubgroup.closure_induction with
    | mem x hx => obtain ⟨v, hv, q, rfl⟩ := hx; simpa [map_mul, mul_assoc] using term v hv (q * p)
    | zero => simp
    | add _ _ _ _ hx hy => rw [add_mul]; exact L.add_mem hx hy
    | neg _ _ hx => rw [neg_mul]; exact L.neg_mem hx
  · intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx => obtain ⟨v, hv, q, rfl⟩ := hx; obtain ⟨p, hp⟩ := clears v hv; exact ⟨p * q, by rw [map_mul, hp, mul_assoc]⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ hx hy => obtain ⟨p, hp⟩ := hx; obtain ⟨q, hq⟩ := hy; exact ⟨p + q, by rw [map_add, hp, hq, mul_add]⟩
    | neg _ _ hx => obtain ⟨p, hp⟩ := hx; exact ⟨-p, by rw [map_neg, hp, mul_neg]⟩
  · intro y hy x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨v, hv, q, rfl⟩ := hx; obtain ⟨w, hw, b, hb⟩ := stable y hy v hv; obtain ⟨p, hp⟩ := as_poly b
      rw [← mul_assoc, hb, ← hp, mul_assoc, ← map_mul]; exact term w hw _
    | zero => simp
    | add _ _ _ _ hx hz => rw [mul_add]; exact L.add_mem hx hz
    | neg _ _ hx => rw [mul_neg]; exact L.neg_mem hx

lemma constant_of_square {D : Type*} [DivisionRing D] (q : D[X]) (a : D) (h : q * q = C a) :
    q = C (q.coeff 0) := by
  by_cases q0 : q = 0
  · simp [q0]
  have deg := natDegree_mul q0 q0
  rw [h, natDegree_C] at deg
  exact eq_C_of_natDegree_eq_zero (by omega)

set_option maxHeartbeats 700000 in
lemma components_of_square {D : Type*} [DivisionRing D] (p : D[X]) (u v : D)
    (h : p * p = C u * X ^ 2 + C v) :
    p.coeff 1 * p.coeff 1 = u ∧ p.coeff 0 * p.coeff 0 = v ∧
      p.coeff 1 * p.coeff 0 = -(p.coeff 0 * p.coeff 1) := by
  have le : p.natDegree ≤ 1 := by
    by_cases p0 : p = 0
    · simp [p0]
    have hd := natDegree_mul p0 p0
    have bound : (C u * X ^ 2 + C v).natDegree ≤ 2 := (natDegree_add_le _ _).trans (max_le
      (natDegree_C_mul_X_pow_le u 2) (by rw [natDegree_C]; omega))
    rw [← h, hd] at bound; omega
  have hi : p.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have first := congrArg (fun z : D[X] => z.coeff 0) h
  have second := congrArg (fun z : D[X] => z.coeff 1) h
  have third := congrArg (fun z : D[X] => z.coeff 2) h
  simp only [coeff_add, C_mul_X_pow_eq_monomial] at first second third
  simp [coeff_mul, Finset.Nat.antidiagonal_eq_map, Finset.sum_range_succ] at third
  change p.coeff 0 * p.coeff 2 + p.coeff 1 * p.coeff 1 + p.coeff 2 * p.coeff 0 = u at third
  simp [hi] at third
  simp [mul_coeff_one, coeff_monomial] at second
  simp [coeff_monomial] at first
  exact ⟨third, first, eq_neg_of_add_eq_zero_left (by rwa [add_comm])⟩

lemma straight_step {D E R : Type*} [DivisionRing D] [DivisionRing E] [CommRing R] [Algebra R E]
    (j : D[X] →+* E) (inj : Function.Injective j)
    (as_poly : ∀ r : R, ∃ p, j p = algebraMap R E r)
    (clear : ∀ w : List E, ∃ c : E, c ≠ 0 ∧ ∀ v ∈ w, ∃ p, j p = c * v)
    {m : ℕ} (a : Fin m → D) (u v : D) (old : Fin m → E) (y : E)
    (scalar : ∀ i, ∃ c : R, j (C (a i)) = algebraMap R E c)
    (curScalar : ∃ c : R, j (C u * X ^ 2 + C v) = algebraMap R E c)
    (osq : ∀ i, old i * old i = j (C (a i))) (ysq : y * y = j (C u * X ^ 2 + C v))
    (anti : ∀ i k, i ≠ k → old i * old k = -(old k * old i)) (cross : ∀ i, old i * y = -(y * old i)) :
    ∃ g : Fin m → D, ∃ b c : D, (∀ i, g i * g i = a i) ∧ b * b = u ∧ c * c = v ∧ b * c = -(c * b) ∧
      (∀ i k, i ≠ k → g i * g k = -(g k * g i)) ∧ (∀ i, g i * b = -(b * g i)) ∧ (∀ i, g i * c = -(c * g i)) := by
  classical
  let ys := y :: List.ofFn old
  have hanti : ys.Pairwise fun a b => b * a = -(a * b) := List.pairwise_cons.mpr ⟨by
    intro w hw; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw; exact cross i,
    List.pairwise_ofFn.mpr fun {_ _} h => anti _ _ h.ne'⟩
  have hsquare (w : E) (hw : w ∈ ys) : ∃ r : R, w * w = algebraMap R E r := by
    rcases List.mem_cons.mp hw with rfl | ht
    · rwa [ysq]
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht; rw [osq]; exact scalar i
  obtain ⟨L, one, closed, den, stable⟩ := stable_lattice j as_poly clear ys hanti hsquare
  obtain ⟨k, k0, hk⟩ := simultaneous_polynomial j inj L ⟨1, one, one_ne_zero⟩ closed den {z | z ∈ ys} stable
  let conj (z : E) := k⁻¹ * z * k
  have mul (x z : E) : conj x * conj z = conj (x * z) := by simp [conj, mul_assoc, k0]
  have neg (x : E) : conj (-x) = -conj x := by simp [conj]
  have center (p : D[X]) (hp : ∃ c : R, j p = algebraMap R E c) : conj (j p) = j p := by
    obtain ⟨c, hc⟩ := hp; rw [hc]
    change k⁻¹ * algebraMap R E c * k = _
    rw [mul_assoc, Algebra.commutes, ← mul_assoc, inv_mul_cancel₀ k0, one_mul]
  obtain ⟨Y, hY⟩ := hk y List.mem_cons_self
  choose Q hQ using fun i => hk (old i) (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  have Qsq (i : Fin m) : Q i * Q i = C (a i) := by
    apply inj; rw [map_mul, hQ]
    exact (mul _ _).trans ((congrArg conj (osq i)).trans (center _ (scalar i)))
  have Ysq : Y * Y = C u * X ^ 2 + C v := by
    apply inj; rw [map_mul, hY]
    exact (mul _ _).trans ((congrArg conj ysq).trans (center _ curScalar))
  let g (i : Fin m) := (Q i).coeff 0
  have Qc (i : Fin m) : Q i = C (g i) := constant_of_square _ _ (Qsq i)
  have lifted {p q : D[X]} {x z : E} (hp : j p = conj x) (hq : j q = conj z) (xz : x * z = -(z * x)) :
      p * q = -(q * p) := by
    apply inj; rw [map_neg, map_mul, map_mul, hp, hq, mul, mul, xz, neg]
  obtain ⟨b2, c2, bc⟩ := components_of_square Y u v Ysq
  refine ⟨g, Y.coeff 1, Y.coeff 0, fun i => ?_, b2, c2, bc, ?_, ?_, ?_⟩
  · simpa [g] using congrArg (fun p : D[X] => p.coeff 0) (Qsq i)
  · intro i l hil
    simpa [g] using congrArg (fun p : D[X] => p.coeff 0) (lifted (hQ i) (hQ l) (anti i l hil))
  · intro i
    have eqn := lifted (hQ i) hY (cross i); rw [Qc] at eqn
    simpa using congrArg (fun p : D[X] => p.coeff 1) eqn
  · intro i
    simpa [g] using congrArg (fun p : D[X] => p.coeff 0) (lifted (hQ i) hY (cross i))

lemma ratFunc_step {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]
    [FiniteDimensional K D] {m : ℕ} (c : Fin m → K) (b a : K)
    (old : Fin m → RatFunc K ⊗[K] D) (y : RatFunc K ⊗[K] D)
    (osq : ∀ i, old i * old i = algebraMap (RatFunc K) _ (RatFunc.C (c i)))
    (ysq : y * y = algebraMap (RatFunc K) _ (RatFunc.C b * RatFunc.X ^ 2 + RatFunc.C a))
    (anti : ∀ i k, i ≠ k → old i * old k = -(old k * old i))
    (cross : ∀ i, old i * y = -(y * old i)) :
    ∃ g : Fin m → D, ∃ v w : D,
      (∀ i, g i * g i = algebraMap K D (c i)) ∧ v * v = algebraMap K D b ∧ w * w = algebraMap K D a ∧
      v * w = -(w * v) ∧ (∀ i k, i ≠ k → g i * g k = -(g k * g i)) ∧
      (∀ i, g i * v = -(v * g i)) ∧ (∀ i, g i * w = -(w * g i)) := by
  let E := RatFunc K ⊗[K] D
  let j := (polynomialImage K D).toRingHom
  let f := (algebraMap (RatFunc K) E).comp (algebraMap K[X] (RatFunc K))
  letI : Algebra K[X] E := f.toAlgebra' (fun p z => Algebra.commutes _ _)
  have central (p : K[X]) : j (p.map (algebraMap K D)) = algebraMap K[X] E p := polynomialImage_map K D p
  have i1 (k : K) : j (C (algebraMap K D k)) = algebraMap (RatFunc K) E (RatFunc.C k) := by
    have h := central (C k); simpa [f, RingHom.algebraMap_toAlgebra', RatFunc.algebraMap_C] using h
  have i2 : j (C (algebraMap K D b) * X ^ 2 + C (algebraMap K D a)) =
      algebraMap (RatFunc K) E (RatFunc.C b * RatFunc.X ^ 2 + RatFunc.C a) := by
    have h := central (C b * X ^ 2 + C a)
    simpa [f, RingHom.algebraMap_toAlgebra', RatFunc.algebraMap_C, RatFunc.algebraMap_X] using h
  have one_ne : (1 : E) ≠ 0 := fun h => one_ne_zero
    (polynomialImage_injective K D (((map_one j).trans h).trans (map_zero j).symm))
  letI : Nontrivial E := nontrivial_of_ne 1 0 one_ne
  letI : NoZeroDivisors E := ratFunc_noZeroDivisors K D
  letI : IsDomain E := NoZeroDivisors.to_isDomain E
  letI : DivisionRing E := divisionRingOfFiniteDimensional (RatFunc K) E
  apply straight_step (R := K[X]) j (polynomialImage_injective K D)
    (fun p => ⟨_, central p⟩) ?_ (fun i => algebraMap K D (c i))
    (algebraMap K D b) (algebraMap K D a) old y ?_ ?_ ?_ ?_ anti cross
  · intro words; obtain ⟨z, nz, _, mem, _, _⟩ := polynomialImage_clear_central K D words; exact ⟨z, nz, mem⟩
  · intro i; exact ⟨C (c i), by simpa using central (C (c i))⟩
  · refine ⟨C b * X ^ 2 + C a, ?_⟩
    rw [i2]; change _ = algebraMap (RatFunc K) E (algebraMap K[X] (RatFunc K) _)
    simp [RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  · intro i; exact (osq i).trans (i1 _).symm
  · exact ysq.trans i2.symm

abbrev Frame {K A : Type} [Field K] [Ring A] [Algebra K A] {n : ℕ} (c : Fin n → K) :=
  ∃ g : Fin n → A, (∀ i, g i * g i = algebraMap K A (c i)) ∧
    ∀ i j, i ≠ j → g i * g j = -(g j * g i)

lemma anticommuting_cons {A : Type*} [Ring A] {n : ℕ} (a : A) (v : Fin n → A)
    (old : ∀ i j, i ≠ j → v i * v j = -(v j * v i))
    (cross : ∀ i, v i * a = -(a * v i)) :
    let g : Fin (n + 1) → A := Fin.cons a v
    ∀ i j, i ≠ j → g i * g j = -(g j * g i) := by
  intro g i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · intro h; exact False.elim (h rfl)
  · intro _; exact (neg_neg _).symm.trans (congrArg Neg.neg (cross j)).symm
  · intro _; exact cross i
  · intro h; exact old i j fun eq => h (congrArg Fin.succ eq)

lemma frame_step (K A : Type) [Field K] [Ring A] [Nontrivial A] [Algebra K A]
    [FiniteDimensional K A] [NoZeroDivisors A] {n : ℕ} (a b : K) (c : Fin n → K) :
    Frame (A := RatFunc K ⊗[K] A)
      (Fin.cons (algebraMap K (RatFunc K) b * RatFunc.X ^ 2 + algebraMap K (RatFunc K) a)
        (fun i => algebraMap K (RatFunc K) (c i))) →
    Frame (A := A) (Fin.cons a (Fin.cons b c)) := by
  rintro ⟨g, sqs, anti⟩
  letI := NoZeroDivisors.to_isDomain A
  letI := divisionRingOfFiniteDimensional K A
  obtain ⟨h, v, u, hh, hv, hu, pair, ha, hy, hz⟩ := ratFunc_step
    c b a (fun i => g i.succ) (g 0)
    (fun i => sqs i.succ) (sqs 0)
    (fun i j ne => anti i.succ j.succ (fun h => ne (Fin.succ_injective n h)))
    (fun i => anti i.succ 0 i.succ_ne_zero)
  let h' : Fin (n + 1) → A := Fin.cons v h
  refine ⟨Fin.cons u h', Fin.cases hu (Fin.cases hv hh),
    anticommuting_cons u h' (anticommuting_cons v h ha hy) (Fin.cases pair hz)⟩

lemma noncomm_basechange (K S T A : Type) [CommRing K] [CommRing S] [CommRing T]
    [Ring A] [Algebra K A] [Algebra K S] [Algebra K T] [Algebra S T] [IsScalarTower K S T] :
    Nonempty ((T ⊗[K] A) ≃ₐ[T] T ⊗[S] (S ⊗[K] A)) :=
  ⟨AlgEquiv.ofLinearEquiv
    (_root_.TensorProduct.AlgebraTensorModule.cancelBaseChange K S T T A).symm
    (by simp [Algebra.TensorProduct.one_def])
    (LinearMap.map_mul_of_map_mul_tmul fun _ _ _ _ => by simp)⟩

-- Bridge `MvPolynomial (Fin (n+1)) K` with `MvPolynomial (Fin n) K[X]` to build
-- `FractionRing (MvPolynomial (Fin n) K) ≃ₐ[K] T` alongside `pencil_induction`.
lemma mvPoly_fin_succ_equiv_poly (K : Type) [Field K] (n : ℕ) :
    ∃ e : MvPolynomial (Fin (n + 1)) K ≃ₐ[K] MvPolynomial (Fin n) K[X],
      e (MvPolynomial.X 0) = MvPolynomial.C Polynomial.X ∧
      ∀ i : Fin n, e (MvPolynomial.X i.succ) = MvPolynomial.X i := by
  let fwd : MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin n) K[X] :=
    MvPolynomial.aeval (Fin.cons (MvPolynomial.C Polynomial.X) (fun i : Fin n => MvPolynomial.X i))
  let bwdPoly : K[X] →ₐ[K] MvPolynomial (Fin (n + 1)) K :=
    Polynomial.aeval (MvPolynomial.X (0 : Fin (n + 1)))
  let bwd : MvPolynomial (Fin n) K[X] →ₐ[K] MvPolynomial (Fin (n + 1)) K :=
    { MvPolynomial.eval₂Hom bwdPoly.toRingHom (fun i : Fin n => MvPolynomial.X i.succ) with
      commutes' := fun r => by
        rw [IsScalarTower.algebraMap_apply K K[X] (MvPolynomial (Fin n) K[X])]
        change MvPolynomial.eval₂Hom bwdPoly.toRingHom (fun i : Fin n => MvPolynomial.X i.succ)
          (MvPolynomial.C (Polynomial.C r)) = MvPolynomial.C r
        simp [bwdPoly, MvPolynomial.eval₂Hom_C] }
  have h1 : bwd.comp fwd = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext; intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change bwd (fwd (MvPolynomial.X 0)) = MvPolynomial.X 0
      simp [fwd, bwd, bwdPoly, MvPolynomial.eval₂Hom_C]
    · change bwd (fwd (MvPolynomial.X j.succ)) = MvPolynomial.X j.succ
      simp [fwd, bwd, MvPolynomial.eval₂Hom_X']
  have h2 : fwd.comp bwd = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext'
    · apply Polynomial.algHom_ext
      change fwd (bwd (MvPolynomial.C Polynomial.X)) = MvPolynomial.C Polynomial.X
      simp [fwd, bwd, bwdPoly, MvPolynomial.eval₂Hom_C]
    · intro j
      change fwd (bwd (MvPolynomial.X j)) = MvPolynomial.X j
      simp [fwd, bwd, MvPolynomial.eval₂Hom_X']
  exact ⟨AlgEquiv.ofAlgHom fwd bwd h2 h1, by simp [fwd], fun i => by simp [fwd]⟩

lemma pencil_induction_with_equiv (n : ℕ) (K A : Type)
    [Field K] [Ring A] [Nontrivial A] [Algebra K A] [FiniteDimensional K A] [NoZeroDivisors A]
    (a : K) (c : Fin n → K) :
    ∃ (T : Type) (_ : Field T) (_ : Algebra K T) (t : Fin n → T) (δ : T)
      (eL : FractionRing (MvPolynomial (Fin n) K) ≃ₐ[K] T),
      (∀ i : Fin n, eL (algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.X i)) = t i) ∧
      NoZeroDivisors (T ⊗[K] A) ∧
      δ = algebraMap K T a + ∑ i, algebraMap K T (c i) * t i ^ 2 ∧
      (∀ x : T ⊗[K] A, x * x = algebraMap T _ δ → Frame (A := A) (Fin.cons a c)) := by
  induction n generalizing K A with
  | zero =>
    let e := Algebra.TensorProduct.lid K A
    let eR : MvPolynomial (Fin 0) K ≃ₐ[K] K := MvPolynomial.isEmptyAlgEquiv K (Fin 0)
    let fL : FractionRing (MvPolynomial (Fin 0) K) →ₐ[K] K :=
      IsFractionRing.liftAlgHom (g := eR.toAlgHom) eR.injective
    let eL : FractionRing (MvPolynomial (Fin 0) K) ≃ₐ[K] K :=
      AlgEquiv.ofBijective fL
        ⟨fun x y h => fL.toRingHom.injective h,
         fun x => ⟨algebraMap (MvPolynomial (Fin 0) K) _ (eR.symm x), by
           simp [fL, IsFractionRing.liftAlgHom]⟩⟩
    refine ⟨K, inferInstance, inferInstance, Fin.elim0, a, eL, fun i => Fin.elim0 i,
      Function.Injective.noZeroDivisors e e.injective (map_zero _) (map_mul _), by simp, ?_⟩
    intro x hx
    refine ⟨fun _ => e x, fun i => ?_, fun i j ne => (ne (Fin.ext (by omega))).elim⟩
    have hi : i = 0 := Fin.ext (by omega); subst i
    change e x * e x = algebraMap K A a
    rw [← map_mul, hx, e.commutes]
  | succ n ih =>
    let S := RatFunc K
    let B := S ⊗[K] A
    let k := algebraMap K S
    let a' : S := k (c 0) * RatFunc.X ^ 2 + k a
    let c' (i : Fin n) := k (c i.succ)
    letI : NoZeroDivisors B := ratFunc_noZeroDivisors K A
    letI : Nontrivial B := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_right
      K S A k.injective
    obtain ⟨T, fT, algS, ts, δ, eLS, heLS, hd, value, lift⟩ := ih S B a' c'
    letI : Field T := fT
    letI : Algebra S T := algS
    let j := algebraMap S T
    letI : Algebra K T := (j.comp k).toAlgebra
    letI : IsScalarTower K S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
    obtain ⟨e⟩ := noncomm_basechange K S T A
    let tAll : Fin (n + 1) → T := Fin.cons (j RatFunc.X) ts
    -- Prove `aeval tAll : MvPolynomial (Fin (n + 1)) K →ₐ[K] T` is injective and generates `T`
    let evAll : MvPolynomial (Fin (n + 1)) K →ₐ[K] T := MvPolynomial.aeval tAll
    obtain ⟨ePoly, hePoly0, hePolyS⟩ := mvPoly_fin_succ_equiv_poly K n
    have hcomp_ev : ∀ P : MvPolynomial (Fin (n + 1)) K,
        evAll P = eLS (algebraMap (MvPolynomial (Fin n) S) _
          (MvPolynomial.map (algebraMap K[X] S) (ePoly P))) := by
      let lhs := evAll
      let rhs : MvPolynomial (Fin (n + 1)) K →ₐ[K] T :=
        (eLS.toAlgHom.restrictScalars K).comp
          (((IsScalarTower.toAlgHom S (MvPolynomial (Fin n) S)
              (FractionRing (MvPolynomial (Fin n) S))).restrictScalars K).comp
            ((MvPolynomial.mapAlgHom (IsScalarTower.toAlgHom K K[X] S)).comp ePoly.toAlgHom))
      have heq : lhs = rhs := by
        apply MvPolynomial.algHom_ext; intro i
        refine Fin.cases ?_ (fun r => ?_) i
        · simp only [lhs, rhs, evAll, tAll, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
            AlgEquiv.coe_toAlgHom, MvPolynomial.aeval_X, Fin.cons_zero, MvPolynomial.mapAlgHom_apply,
            IsScalarTower.coe_toAlgHom', hePoly0, MvPolynomial.map_C]
          have hRX : ((IsScalarTower.toAlgHom K K[X] S : K[X] →+* S)) Polynomial.X = RatFunc.X :=
            RatFunc.algebraMap_X
          rw [hRX]
          change j RatFunc.X = eLS (algebraMap S _ RatFunc.X)
          rw [eLS.commutes]
        · simp only [lhs, rhs, evAll, tAll, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
            AlgEquiv.coe_toAlgHom, MvPolynomial.aeval_X, Fin.cons_succ, MvPolynomial.mapAlgHom_apply,
            IsScalarTower.coe_toAlgHom', hePolyS r, MvPolynomial.map_X, heLS r]
      intro P; exact AlgHom.congr_fun heq P
    have hev_inj : Function.Injective evAll := by
      intro P₁ P₂ h
      rw [hcomp_ev P₁, hcomp_ev P₂] at h
      have h1 := eLS.injective h
      have h2 := IsFractionRing.injective (MvPolynomial (Fin n) S) _ h1
      have h3 := MvPolynomial.map_injective (algebraMap K[X] S) (RatFunc.algebraMap_injective K) h2
      exact ePoly.injective h3
    let embL : FractionRing (MvPolynomial (Fin (n + 1)) K) →ₐ[K] T :=
      IsFractionRing.liftAlgHom (g := evAll) hev_inj
    have hembL_surj : Function.Surjective embL := by
      intro z
      obtain ⟨⟨pS, qS⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin n) S))
        (eLS.symm z)
      -- Clear denominators of `pS` and `qS` from `S = RatFunc K` to `K[X]`
      have clear_mv : ∀ P : MvPolynomial (Fin n) S,
          ∃ (d : K[X]) (P₀ : MvPolynomial (Fin n) K[X]), d ≠ 0 ∧
            MvPolynomial.map (algebraMap K[X] S) P₀ = MvPolynomial.C (algebraMap K[X] S d) * P := by
        intro P
        classical
        induction P using MvPolynomial.induction_on with
        | C r =>
          refine ⟨r.denom, MvPolynomial.C r.num, r.denom_ne_zero, ?_⟩
          have hden : algebraMap K[X] S r.denom * r = algebraMap K[X] S r.num := by
            have nz : algebraMap K[X] S r.denom ≠ 0 := RatFunc.algebraMap_ne_zero r.denom_ne_zero
            exact (mul_comm _ _).trans ((eq_div_iff nz).mp (RatFunc.num_div_denom r).symm)
          rw [MvPolynomial.map_C, ← map_mul, hden]
        | add P₁ P₂ h₁ h₂ =>
          obtain ⟨d₁, Q₁, hd₁, hQ₁⟩ := h₁; obtain ⟨d₂, Q₂, hd₂, hQ₂⟩ := h₂
          refine ⟨d₁ * d₂, MvPolynomial.C d₂ * Q₁ + MvPolynomial.C d₁ * Q₂, mul_ne_zero hd₁ hd₂, ?_⟩
          simp only [map_add, map_mul, MvPolynomial.map_C, hQ₁, hQ₂]
          ring
        | mul_X P i hP =>
          obtain ⟨d, Q, hd, hQ⟩ := hP
          refine ⟨d, Q * MvPolynomial.X i, hd, ?_⟩
          simp only [map_mul, MvPolynomial.map_X, hQ]; ring
      obtain ⟨d₁, P₀, hd₁, hP₀⟩ := clear_mv pS
      obtain ⟨d₂, Q₀, hd₂, hQ₀⟩ := clear_mv (qS : MvPolynomial (Fin n) S)
      let P₁ : MvPolynomial (Fin (n + 1)) K := ePoly.symm (MvPolynomial.C d₂ * P₀)
      let Q₁ : MvPolynomial (Fin (n + 1)) K := ePoly.symm (MvPolynomial.C d₁ * Q₀)
      have hQ₁_ne : Q₁ ≠ 0 := by
        intro h0
        have hQ0 : MvPolynomial.C d₁ * Q₀ = 0 := by
          have := congrArg ePoly h0; simpa [Q₁] using this
        have hmap0 := congrArg (MvPolynomial.map (algebraMap K[X] S)) hQ0
        rw [map_mul, MvPolynomial.map_C, map_zero, hQ₀] at hmap0
        have hd1S : MvPolynomial.C (algebraMap K[X] S d₁) ≠ (0 : MvPolynomial (Fin n) S) := by
          intro h
          exact hd₁ (RatFunc.algebraMap_injective K ((MvPolynomial.C_eq_zero.mp h).trans (map_zero _).symm))
        have hd2S : MvPolynomial.C (algebraMap K[X] S d₂) ≠ (0 : MvPolynomial (Fin n) S) := by
          intro h
          exact hd₂ (RatFunc.algebraMap_injective K ((MvPolynomial.C_eq_zero.mp h).trans (map_zero _).symm))
        have hq0 : (qS : MvPolynomial (Fin n) S) = 0 := by
          rcases mul_eq_zero.mp hmap0 with h | h
          · exact absurd h hd1S
          · exact (mul_eq_zero.mp h).resolve_left hd2S
        exact nonZeroDivisors.ne_zero qS.2 hq0
      let Q₁_nzd : nonZeroDivisors (MvPolynomial (Fin (n + 1)) K) :=
        ⟨Q₁, mem_nonZeroDivisors_of_ne_zero hQ₁_ne⟩
      refine ⟨IsLocalization.mk' _ P₁ Q₁_nzd, ?_⟩
      have hspec := IsLocalization.mk'_spec' (FractionRing (MvPolynomial (Fin (n + 1)) K)) P₁ Q₁_nzd
      have hevQ_ne : evAll Q₁ ≠ 0 := fun h0 => hQ₁_ne (hev_inj (h0.trans (map_zero evAll).symm))
      apply mul_left_cancel₀ hevQ_ne
      have hL : evAll Q₁ * embL (IsLocalization.mk' _ P₁ Q₁_nzd) = evAll P₁ := by
        have hm := congrArg embL hspec
        rw [map_mul] at hm
        simpa [embL, IsFractionRing.liftAlgHom] using hm
      rw [hL, hcomp_ev P₁, hcomp_ev Q₁]
      simp only [P₁, Q₁, AlgEquiv.apply_symm_apply, map_mul, MvPolynomial.map_C, hP₀, hQ₀]
      have hz' : eLS (algebraMap (MvPolynomial (Fin n) S) _ (qS : MvPolynomial (Fin n) S)) * z =
          eLS (algebraMap (MvPolynomial (Fin n) S) _ pS) := by
        have hm := congrArg eLS hz
        rw [map_mul, eLS.apply_symm_apply, mul_comm] at hm
        exact hm
      set c1 := eLS (algebraMap (MvPolynomial (Fin n) S) _ (MvPolynomial.C (algebraMap K[X] S d₁)))
      set c2 := eLS (algebraMap (MvPolynomial (Fin n) S) _ (MvPolynomial.C (algebraMap K[X] S d₂)))
      set vp := eLS (algebraMap (MvPolynomial (Fin n) S) _ pS)
      set vq := eLS (algebraMap (MvPolynomial (Fin n) S) _ (qS : MvPolynomial (Fin n) S))
      calc c2 * (c1 * vp) = c2 * (c1 * (vq * z)) := by rw [← hz']
        _ = c1 * (c2 * vq) * z := by ring
    let eLAll : FractionRing (MvPolynomial (Fin (n + 1)) K) ≃ₐ[K] T :=
      AlgEquiv.ofBijective embL ⟨embL.injective, hembL_surj⟩
    refine ⟨T, fT, inferInstance, tAll, δ, eLAll, ?_,
      Function.Injective.noZeroDivisors e e.injective (map_zero _) (map_mul _), ?_, ?_⟩
    · intro i
      change embL (algebraMap (MvPolynomial (Fin (n + 1)) K) _ (MvPolynomial.X i)) = tAll i
      simp [embL, IsFractionRing.liftAlgHom, evAll]
    · rw [value, Fin.sum_univ_succ]
      simp only [a', c', tAll, map_add, map_mul, map_pow, Fin.cons_zero, Fin.cons_succ]
      change j (k (c 0)) * j RatFunc.X ^ 2 + j (k a) + _ = j (k a) + (j (k (c 0)) * j RatFunc.X ^ 2 + _)
      ac_rfl
    · intro x hx
      have found := lift (e x) (by rw [← map_mul, hx, e.commutes])
      have descent := frame_step K A a (c 0) (fun i => c i.succ) found
      have tu : Fin.cons (c 0) (fun i => c i.succ) = c := Fin.cons_self_tail c
      rwa [tu] at descent

-- Section 6: Dimension bound from anticommuting frame & quadratic tensor criterion

lemma independent_of_profiles {K A I J : Type*} [Field K] [AddCommGroup A] [Module K A]
    (v : I → A) (nz : ∀ i, v i ≠ 0) (T : J → A →ₗ[K] A) (χ : I → J → K)
    (eig : ∀ i j, T j (v i) = χ i j • v i)
    (sep : ∀ {i i'}, i ≠ i' → ∃ j, χ i j ≠ χ i' j) : LinearIndependent K v := by
  classical
  rw [linearIndependent_iff']
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro c zero i hi
    by_cases possible : ∃ b ∈ S, b ≠ i
    · obtain ⟨b, hb, ne⟩ := possible
      obtain ⟨j, dist⟩ := sep ne.symm
      let U : A →ₗ[K] A := T j - χ b j • LinearMap.id
      have action (a : I) : U (v a) = (χ a j - χ b j) • v a := by simp [U, eig, sub_smul]
      have rel := congrArg U zero
      simp only [map_sum, map_smul, action, smul_smul, map_zero] at rel
      have erased : ∑ a ∈ S.erase b, (c a * (χ a j - χ b j)) • v a = 0 := by
        rwa [← Finset.sum_erase_add _ _ hb, sub_self, mul_zero, zero_smul, add_zero] at rel
      exact (mul_eq_zero.mp (ih (S.erase b) (Finset.erase_ssubset hb) _ erased i
        (Finset.mem_erase.mpr ⟨ne.symm, hi⟩))).resolve_right (sub_ne_zero.mpr dist)
    · have single : S = {i} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hi, fun b hb => by by_contra bad; exact possible ⟨b, hb, bad⟩⟩
      rw [single, Finset.sum_singleton] at zero
      exact (smul_eq_zero.mp zero).resolve_right (nz i)

lemma pow_card_le_finrank_of_anticommuting {K A I : Type*} [Field K] [NeZero (2 : K)]
    [Ring A] [Nontrivial A] [Algebra K A] [FiniteDimensional K A] [Fintype I]
    (ev : Fintype.card I % 2 = 0) (g : I → Aˣ)
    (anti : ∀ i j, i ≠ j → (g i : A) * g j = -(g j * (g i : A) : A)) :
    2 ^ Fintype.card I ≤ Module.finrank K A := by
  classical
  let flip (k : I) (l : List I) := l.foldr (fun j b => if j = k then b else !b) false
  let letters (m : Finset I) := m.toList
  let word (l : List I) := (l.map g).prod
  have move (k : I) (l : List I) :
      (g k : A) * (word l : A) = if flip k l then -((word l : A) * (g k : A))
        else (word l : A) * (g k : A) := by
    induction l with
    | nil => simp [flip, word]
    | cons j l ih =>
      change (g k : A) * ((g j : A) * (word l : A)) = _
      have split : flip k (j :: l) = if j = k then flip k l else !flip k l := rfl
      rw [split]
      change (g k : A) * ((g j : A) * (word l : A)) = if _ then
        -((g j : A) * (word l : A) * (g k : A)) else (g j : A) * (word l : A) * (g k : A)
      by_cases eq : j = k
      · subst j
        calc _ = (g k : A) * (if flip k l then -((word l : A) * (g k : A))
                  else (word l : A) * (g k : A)) := congrArg (fun z : A => (g k : A) * z) ih
          _ = _ := by cases flip k l <;> simp [mul_assoc]
      · rw [← mul_assoc, anti k j (Ne.symm eq), neg_mul, mul_assoc, ih]
        cases flip k l <;> simp [eq, mul_assoc]
  let v (m : Finset I) : A := word (letters m)
  let T (k : I) : A →ₗ[K] A :=
    { toFun := fun x => (g k : A) * x * ((g k)⁻¹ : Aˣ)
      map_add' := fun _ _ => by simp [mul_add, add_mul]
      map_smul' := fun r x => by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
  let χ (m : Finset I) (k : I) : K := if flip k (letters m) then -1 else 1
  have eig (m : Finset I) (k : I) : T k (v m) = χ m k • v m := by
    change ((g k : A) * (word _ : A)) * ((g k)⁻¹ : Aˣ) = _
    rw [move]; cases h : flip k (letters m) <;> simp [χ, v, h, mul_assoc, neg_mul]
  have count (k : I) (l : List I) :
      (if flip k l then 1 else 0 : ℕ) = l.countP (fun j => decide (j ≠ k)) % 2 := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      change (if (if j = k then flip k l else !flip k l) then 1 else 0) = _
      by_cases e : j = k
      · simp [e, ih]
      · cases h : flip k l <;> simp [e, h] at ih ⊢ <;> omega
  have erase (k : I) (m : Finset I) : (if flip k (letters m) then 1 else 0 : ℕ) =
      (m.erase k).card % 2 := by
    rw [count]
    have c := m.nodup_toList.card_eq_countP (P := fun j => j ≠ k)
    rw [Finset.toList_toFinset, Finset.filter_ne'] at c
    exact congrArg (· % 2) c.symm
  have sep {a b : Finset I} (ne : a ≠ b) : ∃ k, χ a k ≠ χ b k := by
    by_contra! same
    have flags : (fun k => flip k (letters a)) = (fun k => flip k (letters b)) := by
      funext k
      have eq := same k
      have diff : (-1 : K) ≠ 1 := fun bad => NeZero.ne (2 : K) (by linear_combination -bad)
      cases ha : flip k (letters a) <;> cases hb : flip k (letters b)
      · rfl
      · exact False.elim (diff (by simpa [χ, ha, hb] using eq.symm))
      · exact False.elim (diff (by simpa [χ, ha, hb] using eq))
      · rfl
    apply ne (even_erasure_parity_injective ev ?_)
    funext k
    change (a.erase k).card % 2 = (b.erase k).card % 2
    rw [← erase k a, ← erase k b]
    exact congrArg (fun t : Bool => if t then 1 else 0) (congrFun flags k)
  have indep := independent_of_profiles v (fun m => (word (letters m)).ne_zero) T χ eig sep
  simpa using indep.fintype_card_le_finrank

lemma no_frame_below_pow {K A I : Type*} [Field K] [NeZero (2 : K)] [Ring A]
    [Nontrivial A] [Algebra K A] [FiniteDimensional K A] [Fintype I]
    (ev : Fintype.card I % 2 = 0) (bound : Module.finrank K A < 2 ^ Fintype.card I)
    (w : I → K) (nz : ∀ i, w i ≠ 0) :
    ¬ ∃ x : I → A, (∀ i, x i * x i = algebraMap K A (w i)) ∧
        ∀ i j, i ≠ j → x i * x j = -(x j * x i) := by
  rintro ⟨x, sq, anti⟩
  have unit (i : I) : IsUnit (x i) := by
    apply (isUnit_pow_iff (n := 2) (by decide)).mp
    rw [pow_two, sq]
    exact (isUnit_iff_ne_zero.mpr (nz i)).map (algebraMap K A)
  exact (not_le_of_gt bound) (pow_card_le_finrank_of_anticommuting (K := K) ev
    (fun i => (unit i).unit) (fun i j ne => by simpa using anti i j ne))

lemma quadratic_pair_criterion {D : Type*} [DivisionRing D] (δ : D) :
    (∀ a b c d : D, a * c + b * δ * d = 0 → a * d + b * c = 0 →
      (a = 0 ∧ b = 0) ∨ (c = 0 ∧ d = 0)) ↔ (∀ u : D, u * u ≠ δ) := by
  constructor
  · intro nozero u square
    have first : -u * u + 1 * δ * 1 = 0 := by simp [square]
    have second : -u * 1 + 1 * u = 0 := by simp
    rcases nozero (-u) 1 u 1 first second with zero | zero <;> exact one_ne_zero zero.2
  · intro nosquare a b c d hre him
    by_cases hb : b = 0
    · subst b
      by_cases ha : a = 0
      · exact Or.inl ⟨ha, rfl⟩
      · right; exact ⟨(mul_eq_zero.mp (by simpa using hre)).resolve_left ha,
          (mul_eq_zero.mp (by simpa using him)).resolve_left ha⟩
    let u := b⁻¹ * a
    have bu : b * u = a := by simp [u, hb]
    have real : u * c + δ * d = 0 :=
      (mul_eq_zero.mp (show b * (u * c + δ * d) = 0 by simpa only [mul_add, ← mul_assoc, bu] using hre)).resolve_left hb
    have imag : u * d + c = 0 :=
      (mul_eq_zero.mp (show b * (u * d + c) = 0 by simpa only [mul_add, ← mul_assoc, bu] using him)).resolve_left hb
    have ceq : c = -(u * d) := eq_neg_of_add_eq_zero_left (by simpa [add_comm] using imag)
    have cancel : (δ - u * u) * d = 0 := by
      rw [ceq, mul_neg, ← mul_assoc] at real; rw [sub_mul, sub_eq_neg_add]; exact real
    have dz : d = 0 := (mul_eq_zero.mp cancel).resolve_left (sub_ne_zero.mpr (nosquare u).symm)
    exact Or.inr ⟨by simpa [dz] using ceq, dz⟩

lemma nosquare_iff_quadratic_tensor {K D : Type*} [Field K] [DivisionRing D] [Algebra K D] (δ : K) :
    NoZeroDivisors (QuadraticAlgebra K δ 0 ⊗[K] D) ↔ ∀ u : D, u * u ≠ algebraMap K D δ := by
  let Q := QuadraticAlgebra K δ 0
  let w : Q := QuadraticAlgebra.omega
  let pair (a b : D) : Q ⊗[K] D := (1 : Q) ⊗ₜ[K] a + w ⊗ₜ[K] b
  let re : Q ⊗[K] D →ₗ[K] D := (TensorProduct.lid K D).toLinearMap.comp ((QuadraticAlgebra.reₗ δ 0).rTensor D)
  let im : Q ⊗[K] D →ₗ[K] D := (TensorProduct.lid K D).toLinearMap.comp ((QuadraticAlgebra.imₗ δ 0).rTensor D)
  have parts (a b : D) : re (pair a b) = a ∧ im (pair a b) = b := by
    have re1 : (1 : Q).re = 1 := rfl; have im1 : (1 : Q).im = 0 := rfl
    simp [pair, re, im, w, re1, im1]
  have zero (a b : D) : pair a b = 0 ↔ a = 0 ∧ b = 0 :=
    ⟨fun h => ⟨(parts a b).1.symm.trans ((congrArg re h).trans (map_zero re)),
               (parts a b).2.symm.trans ((congrArg im h).trans (map_zero im))⟩,
     fun ⟨ha, hb⟩ => by simp [pair, ha, hb]⟩
  have decompose (x : Q ⊗[K] D) : ∃ a b, x = pair a b := by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, ((zero 0 0).2 ⟨rfl, rfl⟩).symm⟩
    | tmul v d =>
      obtain ⟨r, s⟩ := v; refine ⟨r • d, s • d, ?_⟩
      rw [QuadraticAlgebra.mk_eq_add_smul_omega, TensorProduct.add_tmul]
      simp [pair, w, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    | add x y hx hy =>
      obtain ⟨a, b, rfl⟩ := hx; obtain ⟨c, d, rfl⟩ := hy
      exact ⟨a + c, b + d, by simp only [pair, TensorProduct.tmul_add]; abel⟩
  have product (a b c d : D) : pair a b * pair c d = pair (a * c + b * algebraMap K D δ * d) (a * d + b * c) := by
    have ww : w * w = δ • (1 : Q) := by simp [w, Q, QuadraticAlgebra.omega_mul_omega_eq_add]
    have scalar : b * algebraMap K D δ * d = δ • (b * d) := by
      rw [← Algebra.commutes δ b, ← Algebra.smul_def, smul_mul_assoc]
    simp only [pair, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      ww, scalar, TensorProduct.tmul_add, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    abel
  rw [← quadratic_pair_criterion]
  constructor
  · intro domain a b c d hre him
    have z : pair a b * pair c d = 0 := (product a b c d).trans ((zero _ _).2 ⟨hre, him⟩)
    exact (domain.eq_zero_or_eq_zero_of_mul_eq_zero z).imp (zero a b).mp (zero c d).mp
  · intro criterion
    constructor; intro x y h
    obtain ⟨a, b, rfl⟩ := decompose x; obtain ⟨c, d, rfl⟩ := decompose y
    obtain ⟨hre, him⟩ := (zero _ _).mp ((product a b c d).symm.trans h)
    exact (criterion a b c d hre him).imp (zero a b).mpr (zero c d).mpr

-- Section 7: Main proof of `H1`

lemma no_three_idem_of_ringEquiv {R₁ R₂ : Type*} [Ring R₁] [Ring R₂] (e : R₁ ≃+* R₂)
    (h : ∀ x : Fin 3 → R₂, (∀ i, x i * x i = x i) → (∀ i j, i ≠ j → x i * x j = 0) → ∃ i, x i = 0) :
    ∀ x : Fin 3 → R₁, (∀ i, x i * x i = x i) → (∀ i j, i ≠ j → x i * x j = 0) → ∃ i, x i = 0 := by
  intro x hidem horth
  obtain ⟨i, hi⟩ := h (fun k => e (x k))
    (fun k => by rw [← map_mul, hidem k])
    (fun i j hij => by rw [← map_mul, horth i j hij, map_zero])
  exact ⟨i, e.injective (by simpa using hi)⟩

lemma main_for_matrix_factor (F L Δ : Type) [Field F] [Field L] [Algebra F L]
    [DivisionRing Δ] [Algebra F Δ] [Module.Finite F Δ]
    (δ : L) (n : ℕ) (hn_cases : n = 1 ∨ n = 2)
    (hLΔ : NoZeroDivisors (L ⊗[F] Δ))
    (h2 : n = 2 → ∀ u : L ⊗[F] Δ, u * u ≠ algebraMap L (L ⊗[F] Δ) δ) :
    ∀ e : Fin 3 → Matrix (Fin n) (Fin n) (QuadraticAlgebra L δ 0 ⊗[F] Δ),
      (∀ i, e i * e i = e i) → (∀ i j, i ≠ j → e i * e j = 0) → ∃ i, e i = 0 := by
  have _ : Nontrivial (L ⊗[F] Δ) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_right F L Δ (algebraMap F L).injective
  let _ : IsDomain (L ⊗[F] Δ) := NoZeroDivisors.to_isDomain (L ⊗[F] Δ)
  have _ : FiniteDimensional L (L ⊗[F] Δ) := inferInstance
  let _ : DivisionRing (L ⊗[F] Δ) := divisionRingOfFiniteDimensional L (L ⊗[F] Δ)
  obtain ⟨eQΔ⟩ := noncomm_basechange F L (QuadraticAlgebra L δ 0) Δ
  rcases hn_cases with rfl | rfl
  · let e1 : Matrix (Fin 1) (Fin 1) (QuadraticAlgebra L δ 0 ⊗[F] Δ) ≃+*
        QuadraticAlgebra L δ 0 ⊗[L] (L ⊗[F] Δ) :=
      (RingEquiv.mk
        ⟨fun M => M 0 0, fun x => Matrix.of (fun _ _ => x),
         fun M => by ext i j; fin_cases i; fin_cases j; rfl, fun _ => rfl⟩
        (fun M N => by simp [Matrix.mul_apply]) (fun _ _ => rfl)).trans eQΔ.toRingEquiv
    exact no_three_idem_of_ringEquiv e1 (no_three_idem_quadratic_tensor δ)
  · have hnosq := h2 rfl
    have _ : NoZeroDivisors (QuadraticAlgebra L δ 0 ⊗[L] (L ⊗[F] Δ)) :=
      (nosquare_iff_quadratic_tensor δ).mpr hnosq
    have _ : Nontrivial (QuadraticAlgebra L δ 0 ⊗[L] (L ⊗[F] Δ)) :=
      Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_right L
        (QuadraticAlgebra L δ 0) (L ⊗[F] Δ) (QuadraticAlgebra.algebraMap_injective)
    let _ : IsDomain (QuadraticAlgebra L δ 0 ⊗[L] (L ⊗[F] Δ)) :=
      NoZeroDivisors.to_isDomain (QuadraticAlgebra L δ 0 ⊗[L] (L ⊗[F] Δ))
    have _ : FiniteDimensional L (QuadraticAlgebra L δ 0 ⊗[L] (L ⊗[F] Δ)) := inferInstance
    let _ : DivisionRing (QuadraticAlgebra L δ 0 ⊗[L] (L ⊗[F] Δ)) :=
      divisionRingOfFiniteDimensional L (QuadraticAlgebra L δ 0 ⊗[L] (L ⊗[F] Δ))
    exact no_three_idem_of_ringEquiv eQΔ.toRingEquiv.mapMatrix no_three_idem_matrix_two

lemma even_basechange_equiv (d : ℕ) (F Q : Type) [Field F] [CommRing Q] [Algebra F Q]
    (a : Fin (2 * d + 1) → F) (ha_last : a (Fin.last (2 * d)) ≠ 0) :
    let t : Fin (2 * d) → F := fun i => -(a (Fin.last (2 * d)))⁻¹ * a i.castSucc
    Nonempty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares Q (fun j => algebraMap F Q (a j))) ≃+*
      Q ⊗[F] CliffordAlg F (2 * d) t) := by
  intro t
  have hinvQ : algebraMap F Q (a (Fin.last (2 * d))) * algebraMap F Q (a (Fin.last (2 * d)))⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ha_last, map_one]
  let eAQ1 := evenEquivExplicitRing (fun j => algebraMap F Q (a j))
    (algebraMap F Q (a (Fin.last (2 * d)))⁻¹) hinvQ
  have htQ : (fun i : Fin (2 * d) => -algebraMap F Q (a (Fin.last (2 * d)))⁻¹ *
      algebraMap F Q (a i.castSucc)) = (fun i => algebraMap F Q (t i)) := by
    funext i; simp [t, map_mul, map_neg]
  let eAQ2 : CliffordAlg Q (2 * d) (fun i => -algebraMap F Q (a (Fin.last (2 * d)))⁻¹ *
      algebraMap F Q (a i.castSucc)) ≃+* CliffordAlg Q (2 * d) (fun i => algebraMap F Q (t i)) :=
    htQ ▸ RingEquiv.refl _
  exact ⟨eAQ1.toRingEquiv.trans (eAQ2.trans (cliffordAlgBaseChange F Q t).symm.toRingEquiv)⟩

lemma delta_extract_step (d : ℕ) (F Δ : Type) [Field F] [DivisionRing Δ] [Algebra F Δ]
    [Module.Finite F Δ]
    (b : Fin (2 * d + 2) → F) :
    let R := MvPolynomial (Fin (2 * d)) F
    let L := FractionRing R
    let δ : L := -(algebraMap F L (b (Fin.castSucc (Fin.last (2 * d)))))⁻¹ *
      (algebraMap F L (b (Fin.last (2 * d + 1))) +
        ∑ k : Fin (2 * d), algebraMap F L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    let a₀ : F := -(b (Fin.castSucc (Fin.last (2 * d))))⁻¹ * b (Fin.last (2 * d + 1))
    let c_vec : Fin (2 * d) → F := fun k => -(b (Fin.castSucc (Fin.last (2 * d))))⁻¹ * b k.castSucc.castSucc
    NoZeroDivisors (L ⊗[F] Δ) ∧
      (∀ u : L ⊗[F] Δ, u * u = algebraMap L (L ⊗[F] Δ) δ → Frame (A := Δ) (Fin.cons a₀ c_vec)) := by
  intro R L δ a₀ c_vec
  obtain ⟨T, hFT, hAlgT, ts, δT, eLT, heLT, hDomT, hδT_eq, hExtract⟩ :=
    pencil_induction_with_equiv (2 * d) F Δ a₀ c_vec
  let _ : Field T := hFT
  let _ : Algebra F T := hAlgT
  have heLT_δ : eLT δ = δT := by
    rw [hδT_eq]
    have hmap : eLT δ = algebraMap F T (-(b (Fin.castSucc (Fin.last (2 * d))))⁻¹) *
        (algebraMap F T (b (Fin.last (2 * d + 1))) +
          ∑ k : Fin (2 * d), algebraMap F T (b k.castSucc.castSucc) * ts k ^ 2) := by
      dsimp only [δ, L, R]
      simp only [map_mul, map_neg, map_inv₀, map_add, map_sum, map_pow, eLT.commutes, heLT]
    rw [hmap, mul_add, Finset.mul_sum]
    congr 1
    · simp [a₀, map_mul, map_neg, map_inv₀]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [c_vec, map_mul, map_neg, map_inv₀, mul_assoc]
  let eLΔ : L ⊗[F] Δ ≃+* T ⊗[F] Δ :=
    (Algebra.TensorProduct.congr eLT (AlgEquiv.refl (R := F) (A₁ := Δ))).toRingEquiv
  have hLΔ : NoZeroDivisors (L ⊗[F] Δ) :=
    Function.Injective.noZeroDivisors eLΔ eLΔ.injective (map_zero _) (map_mul _)
  refine ⟨hLΔ, fun u hu => ?_⟩
  have hTu : eLΔ u * eLΔ u = algebraMap T (T ⊗[F] Δ) δT := by
    rw [← map_mul, hu, ← heLT_δ]
    change (Algebra.TensorProduct.congr eLT (AlgEquiv.refl (R := F) (A₁ := Δ)))
      (δ ⊗ₜ[F] (1 : Δ)) = (eLT δ) ⊗ₜ[F] (1 : Δ)
    rfl
  exact hExtract (eLΔ u) hTu

lemma main_proof_core (d : ℕ) (hd4 : 4 ≤ d) (F L A : Type) [Field F] [NeZero (2 : F)] [Field L] [Algebra F L]
    [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSimpleRing A] [IsArtinianRing A]
    (hfinA : Module.finrank F A = 2 ^ (2 * d))
    (haeA : ∀ e : Fin 3 → A, (∀ i, e i * e i = e i) → (∀ i j, i ≠ j → e i * e j = 0) → ∃ i, e i = 0)
    (δ : L) (a₀ : F) (c_vec : Fin (2 * d) → F) (hc_ne : ∀ k, c_vec k ≠ 0)
    (hStep : ∀ (Δ : Type) [DivisionRing Δ] [Algebra F Δ] [Module.Finite F Δ],
      NoZeroDivisors (L ⊗[F] Δ) ∧
        (∀ u : L ⊗[F] Δ, u * u = algebraMap L (L ⊗[F] Δ) δ → Frame (A := Δ) (Fin.cons a₀ c_vec))) :
    ∀ e : Fin 3 → QuadraticAlgebra L δ 0 ⊗[F] A,
      (∀ i, e i * e i = e i) → (∀ i j, i ≠ j → e i * e j = 0) → ∃ i, e i = 0 := by
  obtain ⟨n, hn, Δ, hDivΔ, hAlgΔ, hFinΔ, ⟨eW⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite (R₀ := F) (R := A)
  let _ : DivisionRing Δ := hDivΔ
  let _ : Algebra F Δ := hAlgΔ
  have _ : Module.Finite F Δ := hFinΔ
  have hn_lt : n < 3 := matrix_rank_lt_three_of_no_three_idem
    (no_three_idem_of_ringEquiv eW.symm.toRingEquiv haeA)
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn.out
  have hn_cases : n = 1 ∨ n = 2 := by omega
  obtain ⟨hLΔ, hExtract_L⟩ := hStep Δ
  let eQMat : QuadraticAlgebra L δ 0 ⊗[F] A ≃+*
      Matrix (Fin n) (Fin n) (QuadraticAlgebra L δ 0 ⊗[F] Δ) :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := F) (A₁ := QuadraticAlgebra L δ 0)) eW).toRingEquiv.trans
      (matrixTensorEquiv F (QuadraticAlgebra L δ 0) Δ n).toRingEquiv
  refine no_three_idem_of_ringEquiv eQMat
    (main_for_matrix_factor F L Δ δ n hn_cases hLΔ ?_)
  intro hn2 u hu
  subst hn2
  have hfinMat : Module.finrank F (Matrix (Fin 2) (Fin 2) Δ) = 4 * Module.finrank F Δ := by
    have eM : Matrix (Fin 2) (Fin 2) Δ ≃ₗ[F] (Fin 2 × Fin 2 → Δ) :=
      { toFun := fun M p => M p.1 p.2
        invFun := fun f i j => f (i, j)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [eM.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
    simp [smul_eq_mul]
  have hfinΔ : Module.finrank F Δ < 2 ^ (2 * d) := by
    have heq : 2 ^ (2 * d) = 4 * Module.finrank F Δ := by
      rw [← hfinA, eW.toLinearEquiv.finrank_eq, hfinMat]
    have hpos : 0 < 2 ^ (2 * d) := pow_pos (by decide) _
    omega
  obtain ⟨g, hgsq, hganti⟩ := hExtract_L u hu
  apply no_frame_below_pow (K := F) (A := Δ) (I := Fin (2 * d))
    (by rw [Fintype.card_fin]; omega) (by simpa using hfinΔ) c_vec hc_ne
  exact ⟨fun i => g i.succ, fun i => hgsq i.succ,
    fun i j hij => hganti i.succ j.succ (fun h => hij (Fin.succ_injective _ h))⟩

theorem main_proof :
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H2_R1.H1 := by
  intro d hd4 F _ _ a ha hae b hb_an R L δ Q
  have hb_nz : ∀ j, b j ≠ 0 := anisotropic_coeff_ne_zero b hb_an
  let t : Fin (2 * d) → F := fun i => -(a (Fin.last (2 * d)))⁻¹ * a i.castSucc
  have ht_nz : ∀ i, t i ≠ 0 := fun i =>
    mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (ha (Fin.last (2 * d))))) (ha i.castSucc)
  let eA := evenEquivExplicit a (ha (Fin.last (2 * d)))
  let A := CliffordAlg F (2 * d) t
  have _ : FiniteDimensional F A := CliffordAlg.finiteDimensional t
  have _ : IsSimpleRing A := cliffordAlg_isSimpleRing t ht_nz
  have _ : IsArtinianRing A := isArtinian_of_tower F (inferInstance : IsArtinian F A)
  have hfinA : Module.finrank F A = 2 ^ (2 * d) := CliffordAlg.finrank_eq t
  have haeA : ∀ e : Fin 3 → A, (∀ i, e i * e i = e i) → (∀ i j, i ≠ j → e i * e j = 0) → ∃ i, e i = 0 :=
    no_three_idem_of_ringEquiv eA.symm.toRingEquiv hae
  obtain ⟨eAQ⟩ := even_basechange_equiv d F Q a (ha (Fin.last (2 * d)))
  let a₀ : F := -(b (Fin.castSucc (Fin.last (2 * d))))⁻¹ * b (Fin.last (2 * d + 1))
  let c_vec : Fin (2 * d) → F := fun k => -(b (Fin.castSucc (Fin.last (2 * d))))⁻¹ * b k.castSucc.castSucc
  have hc_ne : ∀ k, c_vec k ≠ 0 := fun k =>
    mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hb_nz (Fin.castSucc (Fin.last (2 * d)))))) (hb_nz k.castSucc.castSucc)
  exact no_three_idem_of_ringEquiv eAQ
    (main_proof_core d hd4 F L A hfinA haeA δ a₀ c_vec hc_ne (fun Δ _ _ _ => delta_extract_step d F Δ b))

end OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H2_R1_H1

theorem OMA.solution :
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H2_R1.H1 :=
  OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H2_R1_H1.main_proof
