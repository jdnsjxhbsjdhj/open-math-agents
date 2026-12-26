import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Proof of `R1.H2.R2.H2.R1.H2`: an essential 9-form is not a 4-fold Pfister neighbor

Suppose a nondegenerate diagonal 9-form `a` over a field `F` of characteristic not `2` has
`NoZeroDivisors (CliffordAlgebra.even (weightedSumSquares F a))`, and suppose for contradiction
that `c * Q_a` embeds isometrically into the 4-fold Pfister form `P_4 = <<u_0, u_1, u_2, u_3>>`
(on `Fin 4 → Bool`, indexed by `Fin 16`).

1. Using `CliffordAlgebra.even.lift`, the scaled isometry induces an `F`-algebra homomorphism
   `ψ : D →ₐ[F] CliffordAlg F 16 w'` from `D = CliffordAlgebra.even Q_a` into the even part
   of the explicit Clifford algebra of `P_4`.
2. Since `D ≃ₐ[F] CliffordAlg F 8 t` has `Module.finrank F D = 256` and `NoZeroDivisors D`,
   `D` is a finite-dimensional division algebra over `F` of dimension `256`.
3. In the even subalgebra of `CliffordAlg F 16 w'`, the eight size-4 subsets from two disjoint
   copies of the extended `[8, 4, 4]` Hamming code define eight pairwise commuting involutions
   `g_0, ..., g_7` (`g_k ^ 2 = 1`) with disjoint pivot coordinates `{3, 5, 6, 7, 11, 13, 14, 15}`.
4. Their product idempotent `e = ∏ (2⁻¹ • (1 + g_k))` is nonzero (its empty-set coordinate is
   `(2 ^ 8)⁻¹`), and the left ideal `V = EvenSubalg · e` is spanned by the `128` even subsets
   of the eight non-pivot coordinates `{0, 1, 2, 4, 8, 9, 10, 12}`.
5. Since `D` is a division ring, `x ↦ ψ x * e` is an injective `F`-linear map `D ↪ V`, forcing
   `256 = finrank F D ≤ finrank F V ≤ 128`, contradiction.
-/

namespace OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H2_R1_H2

open scoped BigOperators

-- Section 1: Explicit Clifford algebra on `Finset (Fin m) → K`

def invCount {m : ℕ} (S T : Finset (Fin m)) : ℕ :=
  ∑ i ∈ S, (T.filter (· < i)).card

def cliffSign {m : ℕ} (S T : Finset (Fin m)) : ℤ :=
  (-1) ^ invCount S T

def cliffWeight {K : Type} [CommRing K] {m : ℕ} (c : Fin m → K) (S T : Finset (Fin m)) : K :=
  (cliffSign S T : K) * ∏ i ∈ S ∩ T, c i

lemma invCount_empty_left {m : ℕ} (T : Finset (Fin m)) : invCount ∅ T = 0 := by
  simp [invCount]

lemma invCount_empty_right {m : ℕ} (S : Finset (Fin m)) : invCount S ∅ = 0 := by
  simp [invCount]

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
    have hTf : Finset.univ.filter (fun j => j ∈ T ∧ j < i) = T.filter (· < i) := by
      ext j; simp
    rw [← hTf, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => by simp [hi]
  · rw [if_neg hi]
    symm
    exact Finset.sum_eq_zero fun j _ => by simp [hi]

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
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;>
    simp [Finset.mem_symmDiff, hA, hB]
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
    have hZ : (-1 : ℤ) ^ (invCount S T + invCount (symmDiff S T) U) =
        (-1 : ℤ) ^ (invCount T U + invCount S (symmDiff T U)) :=
      neg_one_pow_eq_of_zmod2 (invCount_cocycle_zmod2 S T U)
    have hK : (((-1 : ℤ) ^ (invCount S T + invCount (symmDiff S T) U) : ℤ) : K) =
        (((-1 : ℤ) ^ (invCount T U + invCount S (symmDiff T U)) : ℤ) : K) :=
      congrArg Int.cast hZ
    simpa [pow_add] using hK
  have hprod : (∏ i ∈ S ∩ T, c i) * (∏ i ∈ symmDiff S T ∩ U, c i) =
      (∏ i ∈ T ∩ U, c i) * (∏ i ∈ S ∩ symmDiff T U, c i) := by
    have hfilt : ∀ A : Finset (Fin m), ∏ i ∈ A, c i = ∏ i : Fin m, if i ∈ A then c i else 1 := by
      intro A
      rw [← Finset.prod_filter]
      congr 1; ext i; simp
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
  ext i
  by_cases hS : i ∈ S <;> by_cases hU : i ∈ U <;> simp [hU]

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
      have hne : symmDiff S U ≠ ∅ := by
        intro h
        apply hSU
        have := congrArg (symmDiff S) h
        simpa [symmDiff_cancel_left, symmDiff_empty_right] using this.symm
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
        intro A
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun S _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      refine Finset.sum_bij (fun A _ => symmDiff S A)
        (fun _ _ => Finset.mem_univ _)
        (fun A₁ _ A₂ _ h => by
          have := congrArg (symmDiff S) h
          simpa [symmDiff_cancel_left] using this)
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
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => by ring
    rw [hL, hR]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
    have hU : symmDiff (symmDiff S T) W = symmDiff T (symmDiff S W) := by
      ext i
      by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> by_cases hW : i ∈ W <;>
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
      map_add' := fun a b => ext fun U => by
        by_cases hU : U = ∅ <;> simp [hU] }
  smul_def' a x := ext fun U => by
    rw [mul_val, Finset.sum_eq_single ∅]
    · simp [cliffWeight_empty_left, symmDiff_empty_left]
    · intro S _ hS; simp [hS]
    · intro h; exact absurd (Finset.mem_univ _) h
  commutes' a x := ext fun U => by
    rw [mul_val, mul_val, Finset.sum_eq_single ∅, Finset.sum_eq_single U]
    · simp [cliffWeight_empty_left, cliffWeight_empty_right, symmDiff_empty_left,
        symmDiff_self, mul_comm]
    · intro S _ hSU
      have hne : symmDiff S U ≠ ∅ := by
        intro h
        apply hSU
        have := congrArg (symmDiff S) h
        simpa [symmDiff_cancel_left, symmDiff_empty_right] using this.symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro S _ hS; simp [hS]
    · intro h; exact absurd (Finset.mem_univ _) h

def basis (S : Finset (Fin m)) : CliffordAlg K m c :=
  ⟨fun U => if U = S then 1 else 0⟩

def gen (i : Fin m) : CliffordAlg K m c := basis {i}

lemma basis_mul_basis (S T : Finset (Fin m)) :
    (basis S : CliffordAlg K m c) * basis T = cliffWeight c S T • basis (symmDiff S T) := by
  apply ext
  intro U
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
  unfold gen
  rw [basis_mul_basis, symmDiff_self]
  apply ext
  intro U
  have hinv : invCount ({i} : Finset (Fin m)) {i} = 0 := by simp [invCount]
  simp [cliffWeight, cliffSign, hinv, basis, Algebra.algebraMap_eq_smul_one]

lemma gen_mul_gen_anticomm {i j : Fin m} (hij : i ≠ j) :
    (gen i : CliffordAlg K m c) * gen j = -((gen j : CliffordAlg K m c) * gen i) := by
  unfold gen
  rw [basis_mul_basis, basis_mul_basis, symmDiff_comm ({j} : Finset (Fin m)) {i}]
  have hinter : ({i} : Finset (Fin m)) ∩ {j} = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton.mpr hij)
  have hinter' : ({j} : Finset (Fin m)) ∩ {i} = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton.mpr hij.symm)
  apply ext
  intro U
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
  unfold gen
  rw [basis_mul_basis]
  have hiS : i ∉ S := fun h => lt_irrefl i (hS i h)
  have hinter : ({i} : Finset (Fin m)) ∩ S = ∅ := by
    ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl; exact hiS
  have hsd : symmDiff ({i} : Finset (Fin m)) S = insert i S := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
    by_cases hx : x = i
    · subst hx; simp [hiS]
    · simp [hx]
  have hinv : invCount ({i} : Finset (Fin m)) S = 0 := by
    simp only [invCount, Finset.sum_singleton, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj
    exact not_lt.mpr (le_of_lt (hS j hj))
  rw [hsd]
  simp [cliffWeight, cliffSign, hinter, hinv]

lemma sum_val_smul_basis (x : CliffordAlg K m c) :
    ∑ S : Finset (Fin m), x.val S • (basis S : CliffordAlg K m c) = x := by
  apply ext
  intro U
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

end CliffordAlg

-- Section 2: Isomorphism `CliffordAlgebra.even (weightedSumSquares F a) ≃ₐ[F] CliffordAlg F m t`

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
    rw [hcross]
    abel

noncomputable def cliffordToExplicit {K : Type} [Field K] {m : ℕ} (t : Fin m → K) :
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

noncomputable def embList {K : Type} [Field K] {m : ℕ} (t : Fin m → K) :
    List (Fin m) → CliffordAlgebra (QuadraticMap.weightedSumSquares K t)
  | [] => 1
  | i :: l => CliffordAlgebra.ι (QuadraticMap.weightedSumSquares K t) (Pi.single i 1) * embList t l

noncomputable def embBasis {K : Type} [Field K] {m : ℕ} (t : Fin m → K) (S : Finset (Fin m)) :
    CliffordAlgebra (QuadraticMap.weightedSumSquares K t) :=
  embList t (S.sort (· ≤ ·))

lemma cliffordToExplicit_ι_single {K : Type} [Field K] {m : ℕ} (t : Fin m → K) (i : Fin m) :
    cliffordToExplicit t (CliffordAlgebra.ι (QuadraticMap.weightedSumSquares K t) (Pi.single i 1)) =
      CliffordAlg.gen i := by
  unfold cliffordToExplicit
  rw [CliffordAlgebra.lift_ι_apply]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma embList_to_explicit {K : Type} [Field K] {m : ℕ} (t : Fin m → K) :
    ∀ (l : List (Fin m)), l.Pairwise (· < ·) →
      cliffordToExplicit t (embList t l) = CliffordAlg.basis l.toFinset
  | [], _ => by
    simp only [embList, map_one, List.toFinset_nil]
    apply CliffordAlg.ext
    intro U; simp [CliffordAlg.basis]
  | i :: l, hl => by
    obtain ⟨hi, hl'⟩ := List.pairwise_cons.mp hl
    simp only [embList, map_mul, cliffordToExplicit_ι_single, embList_to_explicit t l hl',
      List.toFinset_cons]
    exact CliffordAlg.gen_mul_basis_lt i l.toFinset (fun j hj => hi j (List.mem_toFinset.mp hj))

lemma sort_pairwise_lt {m : ℕ} (S : Finset (Fin m)) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
  exact (hle.imp_of_mem fun _ _ hne => lt_of_le_of_ne hne) |> fun _ => by
    rw [List.pairwise_iff_getElem] at hle ⊢
    intro i j hi hj hij
    have hle_ij := hle i j hi hj hij
    have hne_ij : (S.sort (· ≤ ·))[i] ≠ (S.sort (· ≤ ·))[j] :=
      fun h => (Nat.ne_of_lt hij) (hnd.getElem_inj_iff.mp h)
    exact lt_of_le_of_ne hle_ij hne_ij

lemma embBasis_to_explicit {K : Type} [Field K] {m : ℕ} (t : Fin m → K) (S : Finset (Fin m)) :
    cliffordToExplicit t (embBasis t S) = CliffordAlg.basis S := by
  unfold embBasis
  rw [embList_to_explicit t (S.sort (· ≤ ·)) (sort_pairwise_lt S)]
  congr 1
  ext x
  simp

lemma cliffordToExplicit_surjective {K : Type} [Field K] {m : ℕ} (t : Fin m → K) :
    Function.Surjective (cliffordToExplicit t) := by
  intro x
  refine ⟨∑ S : Finset (Fin m), x.val S • embBasis t S, ?_⟩
  rw [map_sum]
  simp only [map_smul, embBasis_to_explicit]
  exact CliffordAlg.sum_val_smul_basis x

lemma ι_single_sq {K : Type} [Field K] {m : ℕ} (t : Fin m → K) (i : Fin m) :
    CliffordAlgebra.ι (QuadraticMap.weightedSumSquares K t) (Pi.single i 1) *
      CliffordAlgebra.ι (QuadraticMap.weightedSumSquares K t) (Pi.single i 1) =
      algebraMap K _ (t i) := by
  rw [CliffordAlgebra.ι_sq_scalar]
  congr 1
  rw [QuadraticMap.weightedSumSquares_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma ι_single_anticomm {K : Type} [Field K] {m : ℕ} (t : Fin m → K) {i j : Fin m} (hij : i ≠ j) :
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

lemma iota_single_mul_embList {K : Type} [Field K] {m : ℕ} (t : Fin m → K) :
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
      have hj_lt : ∀ k ∈ l', j < k := by
        intro k hk
        rcases hl'_mem k hk with rfl | hk
        · exact hgt
        · exact hj k hk
      refine ⟨-c, j :: l', List.pairwise_cons.mpr ⟨hj_lt, hl'_pair⟩, fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr List.mem_cons_self
        · rcases hl'_mem x hx with rfl | hx
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ hx)
      · simp only [embList, ← mul_assoc]
        rw [ι_single_anticomm t (ne_of_gt hgt), neg_mul, mul_assoc, heq, mul_smul_comm, neg_smul]

lemma embList_mem_span {K : Type} [Field K] {m : ℕ} (t : Fin m → K)
    (l : List (Fin m)) (hl : l.Pairwise (· < ·)) :
    embList t l ∈ Submodule.span K (Set.range (embBasis t)) := by
  have hsort : l.toFinset.sort (· ≤ ·) = l := by
    have hle : l.Pairwise (· ≤ ·) := hl.imp le_of_lt
    have hnd : l.Nodup := hl.imp ne_of_lt
    have h1 : (l.toFinset.sort (· ≤ ·)).Perm l := by
      rw [List.perm_ext_iff_of_nodup (l.toFinset.sort_nodup (· ≤ ·)) hnd]
      intro x; simp [Finset.mem_sort]
    exact h1.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (l.toFinset.pairwise_sort (· ≤ ·)) hle
  have heq : embBasis t l.toFinset = embList t l := by
    unfold embBasis; rw [hsort]
  rw [← heq]
  exact Submodule.subset_span (Set.mem_range_self l.toFinset)

lemma span_embBasis_eq_top {K : Type} [Field K] {m : ℕ} (t : Fin m → K) :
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
      change CliffordAlgebra.ι Q (Pi.single i 1) * embList t (S.sort (· ≤ ·)) ∈
        Submodule.span K (Set.range (embBasis t))
      rw [hl'_eq]
      exact Submodule.smul_mem _ c (embList_mem_span t l' hl'_pair)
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
    rw [map_smul, smul_mul_assoc]
    exact Submodule.smul_mem _ (v i) (hmul_single i x hx)
  have hmul_all : ∀ (y : CliffordAlgebra Q), ∀ x ∈ Submodule.span K (Set.range (embBasis t)),
      y * x ∈ Submodule.span K (Set.range (embBasis t)) := by
    intro y
    induction y using CliffordAlgebra.induction with
    | algebraMap r =>
      intro x hx; rw [← Algebra.smul_def]; exact Submodule.smul_mem _ r hx
    | ι v => exact hmul_vec v
    | mul a b ha hb => intro x hx; rw [mul_assoc]; exact ha _ (hb x hx)
    | add a b ha hb => intro x hx; rw [add_mul]; exact Submodule.add_mem _ (ha x hx) (hb x hx)
  rw [eq_top_iff]
  intro y _
  have h1 : (1 : CliffordAlgebra Q) ∈ Submodule.span K (Set.range (embBasis t)) := by
    have hmem : embBasis t ∅ ∈ Submodule.span K (Set.range (embBasis t)) :=
      Submodule.subset_span (Set.mem_range_self ∅)
    simpa [embBasis, embList] using hmem
  simpa using hmul_all y 1 h1

lemma cliffordToExplicit_injective {K : Type} [Field K] {m : ℕ} (t : Fin m → K) :
    Function.Injective (cliffordToExplicit t) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hmem : x ∈ Submodule.span K (Set.range (embBasis t)) := by
    rw [span_embBasis_eq_top t]; trivial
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

noncomputable def cliffordEquivExplicit {K : Type} [Field K] {m : ℕ} (t : Fin m → K) :
    CliffordAlgebra (QuadraticMap.weightedSumSquares K t) ≃ₐ[K] CliffordAlg K m t :=
  AlgEquiv.ofBijective (cliffordToExplicit t)
    ⟨cliffordToExplicit_injective t, cliffordToExplicit_surjective t⟩

noncomputable def evenMapOfIsometry {K M₁ M₂ : Type} [CommRing K]
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    {Q₁ : QuadraticForm K M₁} {Q₂ : QuadraticForm K M₂}
    (e : Q₁.IsometryEquiv Q₂) :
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
    {Q₁ : QuadraticForm K M₁} {Q₂ : QuadraticForm K M₂}
    (e : Q₁.IsometryEquiv Q₂) :
    (evenMapOfIsometry e.symm).comp (evenMapOfIsometry e) = AlgHom.id K _ := by
  apply CliffordAlgebra.even.algHom_ext
  apply CliffordAlgebra.EvenHom.ext
  apply LinearMap.ext; intro x
  apply LinearMap.ext; intro y
  change evenMapOfIsometry e.symm (evenMapOfIsometry e ((CliffordAlgebra.even.ι Q₁).bilin x y)) =
    (CliffordAlgebra.even.ι Q₁).bilin x y
  simp [evenMapOfIsometry]

noncomputable def evenEquivOfIsometry {K M₁ M₂ : Type} [CommRing K]
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    {Q₁ : QuadraticForm K M₁} {Q₂ : QuadraticForm K M₂}
    (e : Q₁.IsometryEquiv Q₂) :
    CliffordAlgebra.even Q₁ ≃ₐ[K] CliffordAlgebra.even Q₂ :=
  AlgEquiv.ofAlgHom (evenMapOfIsometry e) (evenMapOfIsometry e.symm)
    (evenMapOfIsometry_comp_symm e.symm) (evenMapOfIsometry_comp_symm e)

noncomputable def snocIsometry {K : Type} [Field K] {m : ℕ} (t : Fin m → K) :
    (CliffordAlgebra.EquivEven.Q' (QuadraticMap.weightedSumSquares K t)).IsometryEquiv
      (QuadraticMap.weightedSumSquares K (Fin.snoc (α := fun _ => K) t (-1))) :=
  { toFun := fun p => Fin.snoc (α := fun _ => K) p.1 p.2
    invFun := fun w => (Fin.init w, w (Fin.last m))
    left_inv := fun ⟨v, r⟩ => by
      ext i
      · simp [Fin.init, Fin.snoc_castSucc]
      · simp [Fin.snoc_last]
    right_inv := fun w => by
      ext i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simp [Fin.snoc_last]
      · simp [Fin.snoc_castSucc, Fin.init]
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

noncomputable def evenEquivScale {K : Type} [Field K] {n : ℕ} (a : Fin n → K) (s : K) (hs : s ≠ 0) :
    CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
      CliffordAlgebra.even (QuadraticMap.weightedSumSquares K (fun i => s * a i)) := by
  let Q₁ := QuadraticMap.weightedSumSquares K a
  let Q₂ := QuadraticMap.weightedSumSquares K (fun i => s * a i)
  have hQ : ∀ x, Q₂ x = s * Q₁ x := by
    intro x
    simp only [Q₁, Q₂, QuadraticMap.weightedSumSquares_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  let fwd : CliffordAlgebra.even Q₁ →ₐ[K] CliffordAlgebra.even Q₂ :=
    CliffordAlgebra.even.lift Q₁
      { bilin := s⁻¹ • (CliffordAlgebra.even.ι Q₂).bilin
        contract := fun x => by
          change s⁻¹ • (CliffordAlgebra.even.ι Q₂).bilin x x = algebraMap K _ (Q₁ x)
          rw [(CliffordAlgebra.even.ι Q₂).contract, hQ x, Algebra.smul_def, ← map_mul,
            inv_mul_cancel_left₀ hs]
        contract_mid := fun x y z => by
          change (s⁻¹ • (CliffordAlgebra.even.ι Q₂).bilin x y) *
              (s⁻¹ • (CliffordAlgebra.even.ι Q₂).bilin y z) =
            Q₁ y • (s⁻¹ • (CliffordAlgebra.even.ι Q₂).bilin x z)
          rw [smul_mul_smul_comm, (CliffordAlgebra.even.ι Q₂).contract_mid, hQ y, smul_smul,
            smul_smul]
          congr 1
          field_simp [hs] }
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
          rw [smul_mul_smul_comm, (CliffordAlgebra.even.ι Q₁).contract_mid, hQ y, smul_smul,
            smul_smul]
          congr 1
          ring }
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply CliffordAlgebra.even.algHom_ext
    apply CliffordAlgebra.EvenHom.ext
    apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
    change fwd (bwd ((CliffordAlgebra.even.ι Q₂).bilin x y)) = (CliffordAlgebra.even.ι Q₂).bilin x y
    simp only [bwd, CliffordAlgebra.even.lift_ι, LinearMap.smul_apply, map_smul, fwd, smul_smul,
      mul_inv_cancel₀ hs, one_smul]
  · apply CliffordAlgebra.even.algHom_ext
    apply CliffordAlgebra.EvenHom.ext
    apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
    change bwd (fwd ((CliffordAlgebra.even.ι Q₁).bilin x y)) = (CliffordAlgebra.even.ι Q₁).bilin x y
    simp only [fwd, CliffordAlgebra.even.lift_ι, LinearMap.smul_apply, map_smul, bwd, smul_smul,
      inv_mul_cancel₀ hs, one_smul]

noncomputable def evenEquivExplicit {K : Type} [Field K] {m : ℕ} (a : Fin (m + 1) → K)
    (ha_last : a (Fin.last m) ≠ 0) :
    CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
      CliffordAlg K m (fun i => -(a (Fin.last m))⁻¹ * a i.castSucc) := by
  let s : K := -(a (Fin.last m))⁻¹
  have hs : s ≠ 0 := neg_ne_zero.mpr (inv_ne_zero ha_last)
  let t : Fin m → K := fun i => s * a i.castSucc
  have hsnoc : (fun i : Fin (m + 1) => s * a i) = Fin.snoc (α := fun _ => K) t (-1) := by
    funext i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [s, Fin.snoc_last, inv_mul_cancel₀ ha_last]
    · simp [t, Fin.snoc_castSucc]
  let e1 := evenEquivScale a s hs
  let e2 : CliffordAlgebra.even (QuadraticMap.weightedSumSquares K (fun i => s * a i)) ≃ₐ[K]
      CliffordAlgebra.even (QuadraticMap.weightedSumSquares K (Fin.snoc (α := fun _ => K) t (-1))) :=
    hsnoc ▸ AlgEquiv.refl
  let e3 := (evenEquivOfIsometry (snocIsometry t)).symm
  let e4 := (CliffordAlgebra.equivEven (QuadraticMap.weightedSumSquares K t)).symm
  let e5 := cliffordEquivExplicit t
  exact e1.trans (e2.trans (e3.trans (e4.trans e5)))

-- Section 3: Explicit even-part homomorphism from a scaled isometric embedding into a 4-fold Pfister form

def fin16EquivBits : Fin 16 ≃ (Fin 4 → Bool) where
  toFun := fun k j => Nat.testBit k.val j.val
  invFun := fun f =>
    ⟨(if f 0 then 1 else 0) + (if f 1 then 2 else 0) +
      (if f 2 then 4 else 0) + (if f 3 then 8 else 0), by
      cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> decide⟩
  left_inv := fun k => by fin_cases k <;> decide
  right_inv := fun f => by
    funext j
    have h0 : f 0 = true ∨ f 0 = false := Bool.eq_false_or_eq_true (f 0)
    have h1 : f 1 = true ∨ f 1 = false := Bool.eq_false_or_eq_true (f 1)
    have h2 : f 2 = true ∨ f 2 = false := Bool.eq_false_or_eq_true (f 2)
    have h3 : f 3 = true ∨ f 3 = false := Bool.eq_false_or_eq_true (f 3)
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
      rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
      fin_cases j <;> simp [h0, h1, h2, h3] <;> decide

def pfisterWeight {F : Type} [Field F] (u : Fin 4 → F) (k : Fin 16) : F :=
  ∏ j : Fin 4, if fin16EquivBits k j then u j else 1

def isEvenElem {F : Type} [CommRing F] {m : ℕ} {w : Fin m → F} (x : CliffordAlg F m w) : Prop :=
  ∀ U : Finset (Fin m), U.card % 2 = 1 → x.val U = 0

lemma card_symmDiff_mod_two {m : ℕ} (S T : Finset (Fin m)) :
    (symmDiff S T).card % 2 = (S.card + T.card) % 2 := by
  have h1 : (symmDiff S T).card + 2 * (S ∩ T).card = S.card + T.card := by
    have hs : (S \ T).card + (S ∩ T).card = S.card := Finset.card_sdiff_add_card_inter S T
    have ht : (T \ S).card + (S ∩ T).card = T.card := by
      rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter T S
    have hdisj : Disjoint (S \ T) (T \ S) :=
      Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
    have hunion : (symmDiff S T).card = (S \ T).card + (T \ S).card :=
      Finset.card_union_of_disjoint hdisj
    omega
  omega

lemma isEvenElem_zero {F : Type} [CommRing F] {m : ℕ} {w : Fin m → F} :
    isEvenElem (0 : CliffordAlg F m w) := fun _ _ => rfl

lemma isEvenElem_one {F : Type} [CommRing F] {m : ℕ} {w : Fin m → F} :
    isEvenElem (1 : CliffordAlg F m w) := by
  intro U hU
  have hne : U ≠ ∅ := by intro h; subst h; simp at hU
  simp [hne]

lemma isEvenElem_add {F : Type} [CommRing F] {m : ℕ} {w : Fin m → F}
    {x y : CliffordAlg F m w} (hx : isEvenElem x) (hy : isEvenElem y) :
    isEvenElem (x + y) := by
  intro U hU; simp [hx U hU, hy U hU]

lemma isEvenElem_smul {F : Type} [CommRing F] {m : ℕ} {w : Fin m → F}
    (r : F) {x : CliffordAlg F m w} (hx : isEvenElem x) :
    isEvenElem (r • x) := by
  intro U hU; simp [hx U hU]

lemma isEvenElem_mul {F : Type} [CommRing F] {m : ℕ} {w : Fin m → F}
    {x y : CliffordAlg F m w} (hx : isEvenElem x) (hy : isEvenElem y) :
    isEvenElem (x * y) := by
  intro U hU
  rw [CliffordAlg.mul_val]
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases hS : S.card % 2 = 1
  · simp [hx S hS]
  · have hT : (symmDiff S U).card % 2 = 1 := by
      rw [card_symmDiff_mod_two]; omega
    simp [hy (symmDiff S U) hT]

lemma isEvenElem_gen_mul_gen {F : Type} [CommRing F] {m : ℕ} {w : Fin m → F} (i j : Fin m) :
    isEvenElem ((CliffordAlg.gen i : CliffordAlg F m w) * CliffordAlg.gen j) := by
  unfold CliffordAlg.gen
  rw [CliffordAlg.basis_mul_basis]
  intro U hU
  simp only [CliffordAlg.smul_val, CliffordAlg.basis]
  have hne : U ≠ symmDiff ({i} : Finset (Fin m)) {j} := by
    intro h
    have hc := card_symmDiff_mod_two ({i} : Finset (Fin m)) {j}
    rw [← h] at hc
    simp at hc
    omega
  simp [hne]

noncomputable def embedToPfisterExplicit {F : Type} [Field F]
    (a : Fin 9 → F) (c : F) (hc : c ≠ 0) (u : Fin 4 → F)
    (T : (Fin 9 → F) →ₗ[F] ((Fin 4 → Bool) → F))
    (hT : ∀ x : Fin 9 → F,
      (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
        c * ∑ i : Fin 9, a i * x i ^ 2) :
    CliffordAlgebra.even (QuadraticMap.weightedSumSquares F a) →ₐ[F]
      CliffordAlg F 16 (pfisterWeight u) := by
  let w := pfisterWeight u
  let Q := QuadraticMap.weightedSumSquares F a
  let vmap : (Fin 9 → F) →ₗ[F] CliffordAlg F 16 w :=
    { toFun := fun x => ∑ k : Fin 16, T x (fin16EquivBits k) • CliffordAlg.gen k
      map_add' := fun x y => by
        simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
          RingHom.id_apply] }
  have hvmap_sq : ∀ x : Fin 9 → F, vmap x * vmap x = algebraMap F _ (c * Q x) := by
    intro x
    change (∑ k : Fin 16, T x (fin16EquivBits k) • (CliffordAlg.gen k : CliffordAlg F 16 w)) *
        (∑ k : Fin 16, T x (fin16EquivBits k) • CliffordAlg.gen k) = _
    rw [sum_sq_of_anticomm (fun k => T x (fin16EquivBits k) • (CliffordAlg.gen k : CliffordAlg F 16 w))]
    · have hsum_w : (∑ k : Fin 16, w k * (T x (fin16EquivBits k)) ^ 2) = c * Q x := by
        have hrew : (∑ k : Fin 16, w k * (T x (fin16EquivBits k)) ^ 2) =
            ∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2 := by
          exact Equiv.sum_comp fin16EquivBits
            (fun s => (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2)
        rw [hrew, hT x]
        simp [Q, QuadraticMap.weightedSumSquares_apply, smul_eq_mul, pow_two]
      rw [← hsum_w, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_mul_smul_comm, CliffordAlg.gen_mul_gen_self, Algebra.smul_def, ← map_mul]
      congr 1; ring
    · intro i j hij
      rw [smul_mul_smul_comm, smul_mul_smul_comm, CliffordAlg.gen_mul_gen_anticomm hij,
        smul_neg, mul_comm (T x (fin16EquivBits i))]
  let bilin : (Fin 9 → F) →ₗ[F] (Fin 9 → F) →ₗ[F] CliffordAlg F 16 w :=
    { toFun := fun x =>
        { toFun := fun y => c⁻¹ • (vmap x * vmap y)
          map_add' := fun y₁ y₂ => by rw [map_add, mul_add, smul_add]
          map_smul' := fun r y => by
            change c⁻¹ • (vmap x * vmap (r • y)) = r • (c⁻¹ • (vmap x * vmap y))
            rw [map_smul, mul_smul_comm, smul_comm] }
      map_add' := fun x₁ x₂ => by
        apply LinearMap.ext; intro y
        change c⁻¹ • (vmap (x₁ + x₂) * vmap y) = c⁻¹ • (vmap x₁ * vmap y) + c⁻¹ • (vmap x₂ * vmap y)
        rw [map_add, add_mul, smul_add]
      map_smul' := fun r x => by
        apply LinearMap.ext; intro y
        change c⁻¹ • (vmap (r • x) * vmap y) = r • (c⁻¹ • (vmap x * vmap y))
        rw [map_smul, smul_mul_assoc, smul_comm] }
  exact CliffordAlgebra.even.lift Q
    { bilin := bilin
      contract := fun x => by
        change c⁻¹ • (vmap x * vmap x) = algebraMap F _ (Q x)
        rw [hvmap_sq x, Algebra.smul_def, ← map_mul, inv_mul_cancel_left₀ hc]
      contract_mid := fun x y z => by
        change (c⁻¹ • (vmap x * vmap y)) * (c⁻¹ • (vmap y * vmap z)) =
          Q y • (c⁻¹ • (vmap x * vmap z))
        rw [smul_mul_smul_comm, mul_assoc (vmap x), ← mul_assoc (vmap y), hvmap_sq y,
          ← Algebra.smul_def, mul_smul_comm, smul_smul, smul_smul]
        congr 1
        field_simp [hc] }

lemma embedToPfisterExplicit_isEven {F : Type} [Field F]
    (a : Fin 9 → F) (c : F) (hc : c ≠ 0) (u : Fin 4 → F)
    (T : (Fin 9 → F) →ₗ[F] ((Fin 4 → Bool) → F))
    (hT : ∀ x : Fin 9 → F,
      (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
        c * ∑ i : Fin 9, a i * x i ^ 2)
    (z : CliffordAlgebra.even (QuadraticMap.weightedSumSquares F a)) :
    isEvenElem (embedToPfisterExplicit a c hc u T hT z) := by
  let w := pfisterWeight u
  let ESub : Subalgebra F (CliffordAlg F 16 w) :=
    { carrier := {x | isEvenElem x}
      mul_mem' := fun hx hy => isEvenElem_mul hx hy
      one_mem' := isEvenElem_one
      add_mem' := fun hx hy => isEvenElem_add hx hy
      zero_mem' := isEvenElem_zero
      algebraMap_mem' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact isEvenElem_smul r isEvenElem_one }
  let Q := QuadraticMap.weightedSumSquares F a
  have hbilin : ∀ x y : Fin 9 → F,
      embedToPfisterExplicit a c hc u T hT ((CliffordAlgebra.even.ι Q).bilin x y) ∈ ESub := by
    intro x y
    change isEvenElem (embedToPfisterExplicit a c hc u T hT ((CliffordAlgebra.even.ι Q).bilin x y))
    unfold embedToPfisterExplicit
    rw [CliffordAlgebra.even.lift_ι]
    change isEvenElem (c⁻¹ • ((∑ k : Fin 16, T x (fin16EquivBits k) • (CliffordAlg.gen k : CliffordAlg F 16 w)) *
      (∑ l : Fin 16, T y (fin16EquivBits l) • CliffordAlg.gen l)))
    refine isEvenElem_smul c⁻¹ ?_
    rw [Finset.sum_mul]
    have hsum_even : ∀ (I : Finset (Fin 16)) (g : Fin 16 → CliffordAlg F 16 w),
        (∀ i ∈ I, isEvenElem (g i)) → isEvenElem (∑ i ∈ I, g i) := by
      intro I g hg
      induction I using Finset.induction_on with
      | empty => exact isEvenElem_zero
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact isEvenElem_add (hg i (Finset.mem_insert_self i s))
          (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))
    refine hsum_even Finset.univ _ fun k _ => ?_
    rw [Finset.mul_sum]
    refine hsum_even Finset.univ _ fun l _ => ?_
    rw [smul_mul_smul_comm]
    exact isEvenElem_smul _ (isEvenElem_gen_mul_gen k l)
  -- Use `CliffordAlgebra.even.algHom_ext` via inclusion into `CliffordAlg F 16 w`
  let φ : CliffordAlgebra.even Q →ₐ[F] ESub :=
    CliffordAlgebra.even.lift Q
      { bilin :=
          { toFun := fun x =>
              { toFun := fun y => ⟨embedToPfisterExplicit a c hc u T hT ((CliffordAlgebra.even.ι Q).bilin x y),
                  hbilin x y⟩
                map_add' := fun y₁ y₂ => Subtype.ext (by simp [map_add])
                map_smul' := fun r y => Subtype.ext (by simp [map_smul]) }
            map_add' := fun x₁ x₂ => by
              apply LinearMap.ext; intro y; apply Subtype.ext; simp [map_add]
            map_smul' := fun r x => by
              apply LinearMap.ext; intro y; apply Subtype.ext; simp [map_smul] }
        contract := fun x => Subtype.ext (by
          change embedToPfisterExplicit a c hc u T hT ((CliffordAlgebra.even.ι Q).bilin x x) =
            algebraMap F _ (Q x)
          rw [(CliffordAlgebra.even.ι Q).contract, AlgHom.commutes])
        contract_mid := fun x y z => Subtype.ext (by
          change embedToPfisterExplicit a c hc u T hT ((CliffordAlgebra.even.ι Q).bilin x y) *
              embedToPfisterExplicit a c hc u T hT ((CliffordAlgebra.even.ι Q).bilin y z) =
            Q y • embedToPfisterExplicit a c hc u T hT ((CliffordAlgebra.even.ι Q).bilin x z)
          rw [← map_mul, (CliffordAlgebra.even.ι Q).contract_mid, map_smul]) }
  have heq : ESub.val.comp φ = embedToPfisterExplicit a c hc u T hT := by
    apply CliffordAlgebra.even.algHom_ext
    apply CliffordAlgebra.EvenHom.ext
    apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
    change (φ ((CliffordAlgebra.even.ι Q).bilin x y)).val = _
    simp [φ]
  have hmem : embedToPfisterExplicit a c hc u T hT z = (φ z).val :=
    (AlgHom.congr_fun heq z).symm
  rw [hmem]
  exact (φ z).2

-- Section 4: Eight commuting involutions from doubled extended [8,4,4] Hamming code

def hammingSet : Fin 8 → Finset (Fin 16)
  | 0 => {0, 1, 2, 3}
  | 1 => {0, 1, 4, 5}
  | 2 => {0, 2, 4, 6}
  | 3 => {1, 2, 4, 7}
  | 4 => {8, 9, 10, 11}
  | 5 => {8, 9, 12, 13}
  | 6 => {8, 10, 12, 14}
  | 7 => {9, 10, 12, 15}

def hammingPivot : Fin 8 → Fin 16
  | 0 => 3
  | 1 => 5
  | 2 => 6
  | 3 => 7
  | 4 => 11
  | 5 => 13
  | 6 => 14
  | 7 => 15

def nonPivotVal : Fin 8 → Fin 16
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 8
  | 5 => 9
  | 6 => 10
  | 7 => 12

def hammingRoot {F : Type} [Field F] (u : Fin 4 → F) : Fin 8 → F
  | 0 => u 0 * u 1
  | 1 => u 0 * u 2
  | 2 => u 1 * u 2
  | 3 => u 0 * u 1 * u 2
  | 4 => u 0 * u 1 * u 3 ^ 2
  | 5 => u 0 * u 2 * u 3 ^ 2
  | 6 => u 1 * u 2 * u 3 ^ 2
  | 7 => u 0 * u 1 * u 2 * u 3 ^ 2

lemma hammingRoot_ne_zero {F : Type} [Field F] (u : Fin 4 → F) (hu : ∀ j, u j ≠ 0) (k : Fin 8) :
    hammingRoot u k ≠ 0 := by
  fin_cases k <;> simp [hammingRoot, hu 0, hu 1, hu 2, hu 3]

lemma hammingSet_card (k : Fin 8) : (hammingSet k).card = 4 := by
  revert k; decide

lemma hammingSet_invCount_self (k : Fin 8) : invCount (hammingSet k) (hammingSet k) = 6 := by
  revert k; decide

lemma hammingSet_comm_inv_nat (k l : Fin 8) :
    invCount (hammingSet k) (hammingSet l) % 2 = invCount (hammingSet l) (hammingSet k) % 2 := by
  revert k l; decide

lemma hammingSet_comm_inv (k l : Fin 8) :
    (invCount (hammingSet k) (hammingSet l) : ZMod 2) =
      (invCount (hammingSet l) (hammingSet k) : ZMod 2) := by
  rw [← ZMod.natCast_mod, ← ZMod.natCast_mod (invCount (hammingSet l) (hammingSet k)),
    hammingSet_comm_inv_nat k l]

lemma hammingPivot_mem_iff (k l : Fin 8) : hammingPivot k ∈ hammingSet l ↔ k = l := by
  revert k l; decide

lemma nonPivot_injective : Function.Injective nonPivotVal := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp [nonPivotVal] at h ⊢

lemma mem_nonPivot_of_not_pivot (x : Fin 16) (hx : ∀ k : Fin 8, x ≠ hammingPivot k) :
    ∃ i : Fin 8, nonPivotVal i = x := by
  fin_cases x
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact absurd rfl (hx 0)
  · exact ⟨3, rfl⟩
  · exact absurd rfl (hx 1)
  · exact absurd rfl (hx 2)
  · exact absurd rfl (hx 3)
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩
  · exact absurd rfl (hx 4)
  · exact ⟨7, rfl⟩
  · exact absurd rfl (hx 5)
  · exact absurd rfl (hx 6)
  · exact absurd rfl (hx 7)

lemma hammingSet_prod_weight {F : Type} [Field F] (u : Fin 4 → F) (k : Fin 8) :
    ∏ i ∈ hammingSet k, pfisterWeight u i = (hammingRoot u k) ^ 2 := by
  have hw : ∀ (m : Fin 16) (b0 b1 b2 b3 : Bool),
      Nat.testBit m.val 0 = b0 → Nat.testBit m.val 1 = b1 →
      Nat.testBit m.val 2 = b2 → Nat.testBit m.val 3 = b3 →
      pfisterWeight u m = (if b0 then u 0 else 1) * (if b1 then u 1 else 1) *
        (if b2 then u 2 else 1) * (if b3 then u 3 else 1) := by
    intro m b0 b1 b2 b3 h0 h1 h2 h3
    have h3v : (3 : Fin 4).val = 3 := rfl
    simp only [pfisterWeight, fin16EquivBits, Equiv.coe_fn_mk, Fin.prod_univ_four,
      Fin.val_zero, Fin.val_one, Fin.val_two, h3v, h0, h1, h2, h3]
  have w0 : pfisterWeight u 0 = 1 := by simpa using hw 0 false false false false rfl rfl rfl rfl
  have w1 : pfisterWeight u 1 = u 0 := by simpa using hw 1 true false false false rfl rfl rfl rfl
  have w2 : pfisterWeight u 2 = u 1 := by simpa using hw 2 false true false false rfl rfl rfl rfl
  have w3 : pfisterWeight u 3 = u 0 * u 1 := by simpa using hw 3 true true false false rfl rfl rfl rfl
  have w4 : pfisterWeight u 4 = u 2 := by simpa using hw 4 false false true false rfl rfl rfl rfl
  have w5 : pfisterWeight u 5 = u 0 * u 2 := by simpa using hw 5 true false true false rfl rfl rfl rfl
  have w6 : pfisterWeight u 6 = u 1 * u 2 := by simpa using hw 6 false true true false rfl rfl rfl rfl
  have w7 : pfisterWeight u 7 = u 0 * u 1 * u 2 := by simpa using hw 7 true true true false rfl rfl rfl rfl
  have w8 : pfisterWeight u 8 = u 3 := by simpa using hw 8 false false false true rfl rfl rfl rfl
  have w9 : pfisterWeight u 9 = u 0 * u 3 := by simpa using hw 9 true false false true rfl rfl rfl rfl
  have w10 : pfisterWeight u 10 = u 1 * u 3 := by simpa using hw 10 false true false true rfl rfl rfl rfl
  have w11 : pfisterWeight u 11 = u 0 * u 1 * u 3 := by simpa using hw 11 true true false true rfl rfl rfl rfl
  have w12 : pfisterWeight u 12 = u 2 * u 3 := by simpa using hw 12 false false true true rfl rfl rfl rfl
  have w13 : pfisterWeight u 13 = u 0 * u 2 * u 3 := by simpa using hw 13 true false true true rfl rfl rfl rfl
  have w14 : pfisterWeight u 14 = u 1 * u 2 * u 3 := by simpa using hw 14 false true true true rfl rfl rfl rfl
  have w15 : pfisterWeight u 15 = u 0 * u 1 * u 2 * u 3 := by simpa using hw 15 true true true true rfl rfl rfl rfl
  fin_cases k <;>
    simp only [hammingSet, hammingRoot, Finset.prod_insert, Finset.prod_singleton,
      Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
      w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15] <;>
    ring

noncomputable def hammingInv {F : Type} [Field F] (u : Fin 4 → F) (k : Fin 8) :
    CliffordAlg F 16 (pfisterWeight u) :=
  (hammingRoot u k)⁻¹ • CliffordAlg.basis (hammingSet k)

lemma hammingInv_sq {F : Type} [Field F] (u : Fin 4 → F) (hu : ∀ j, u j ≠ 0) (k : Fin 8) :
    hammingInv u k * hammingInv u k = 1 := by
  unfold hammingInv
  rw [smul_mul_smul_comm, CliffordAlg.basis_mul_basis, symmDiff_self, smul_smul]
  have hr : hammingRoot u k ≠ 0 := hammingRoot_ne_zero u hu k
  have hcw : cliffWeight (pfisterWeight u) (hammingSet k) (hammingSet k) = (hammingRoot u k) ^ 2 := by
    unfold cliffWeight cliffSign
    rw [hammingSet_invCount_self k, Finset.inter_self, hammingSet_prod_weight u k]
    norm_num
  rw [hcw]
  have h1 : (hammingRoot u k)⁻¹ * (hammingRoot u k)⁻¹ * (hammingRoot u k) ^ 2 = 1 := by
    field_simp [hr]
  rw [h1, one_smul]
  apply CliffordAlg.ext; intro U; simp [CliffordAlg.basis]

lemma hammingInv_comm {F : Type} [Field F] (u : Fin 4 → F) (k l : Fin 8) :
    hammingInv u k * hammingInv u l = hammingInv u l * hammingInv u k := by
  unfold hammingInv
  rw [smul_mul_smul_comm, smul_mul_smul_comm, CliffordAlg.basis_mul_basis,
    CliffordAlg.basis_mul_basis, smul_smul, smul_smul, symmDiff_comm (hammingSet k)]
  congr 1
  have hsign : (cliffSign (hammingSet k) (hammingSet l) : F) =
      (cliffSign (hammingSet l) (hammingSet k) : F) := by
    unfold cliffSign
    exact congrArg Int.cast (neg_one_pow_eq_of_zmod2 (hammingSet_comm_inv k l))
  unfold cliffWeight
  rw [hsign, Finset.inter_comm]
  ring

noncomputable def hammingIdem {F : Type} [Field F] (u : Fin 4 → F) (k : Fin 8) :
    CliffordAlg F 16 (pfisterWeight u) :=
  (2 : F)⁻¹ • (1 + hammingInv u k)

lemma hammingIdem_comm {F : Type} [Field F] (u : Fin 4 → F) (k l : Fin 8) :
    hammingIdem u k * hammingIdem u l = hammingIdem u l * hammingIdem u k := by
  unfold hammingIdem
  rw [smul_mul_smul_comm, smul_mul_smul_comm, add_mul, mul_add, mul_add, add_mul, mul_add, mul_add]
  simp only [one_mul, mul_one, hammingInv_comm u k l]
  congr 1; abel

lemma hammingInv_mul_hammingIdem {F : Type} [Field F] (u : Fin 4 → F) (hu : ∀ j, u j ≠ 0) (k : Fin 8) :
    hammingInv u k * hammingIdem u k = hammingIdem u k := by
  unfold hammingIdem
  rw [mul_smul_comm, mul_add, mul_one, hammingInv_sq u hu k, add_comm]

noncomputable def prodIdem {F : Type} [Field F] (u : Fin 4 → F) (n : ℕ) :
    CliffordAlg F 16 (pfisterWeight u) :=
  match n with
  | 0 => 1
  | n + 1 =>
    if h : n < 8 then hammingIdem u ⟨n, h⟩ * prodIdem u n else prodIdem u n

lemma hammingInv_comm_prodIdem {F : Type} [Field F] (u : Fin 4 → F) (k : Fin 8) (n : ℕ) :
    hammingInv u k * prodIdem u n = prodIdem u n * hammingInv u k := by
  induction n with
  | zero => simp [prodIdem]
  | succ n ih =>
    unfold prodIdem
    split_ifs with h
    · have hc : hammingInv u k * hammingIdem u ⟨n, h⟩ = hammingIdem u ⟨n, h⟩ * hammingInv u k := by
        unfold hammingIdem
        rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, hammingInv_comm]
      rw [← mul_assoc, hc, mul_assoc, ih, ← mul_assoc]
    · exact ih

lemma hammingInv_mul_prodIdem {F : Type} [Field F] (u : Fin 4 → F) (hu : ∀ j, u j ≠ 0)
    (k : Fin 8) (n : ℕ) (hkn : k.val < n) :
    hammingInv u k * prodIdem u n = prodIdem u n := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold prodIdem
    split_ifs with h
    · by_cases heq : k.val = n
      · have hk : k = ⟨n, h⟩ := Fin.ext heq
        subst hk
        rw [← mul_assoc, hammingInv_mul_hammingIdem u hu]
      · have hlt : k.val < n := by omega
        have hc : hammingInv u k * hammingIdem u ⟨n, h⟩ = hammingIdem u ⟨n, h⟩ * hammingInv u k := by
          unfold hammingIdem
          rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, hammingInv_comm]
        rw [← mul_assoc, hc, mul_assoc, ih hlt]
    · exact ih (by omega)

lemma prodIdem_support_bound {F : Type} [Field F] (u : Fin 4 → F) (n : ℕ) (hn : n ≤ 8) :
    (∀ U : Finset (Fin 16), (prodIdem u n).val U ≠ 0 →
      ∀ k : Fin 8, n ≤ k.val → hammingPivot k ∉ U) ∧
    (prodIdem u n).val ∅ = ((2 : F)⁻¹) ^ n := by
  induction n with
  | zero =>
    refine ⟨fun U hU k _ => ?_, by simp [prodIdem]⟩
    have hU0 : U = ∅ := by
      by_contra hne
      apply hU; simp [prodIdem, hne]
    subst hU0; simp
  | succ n ih =>
    have hn_lt : n < 8 := by omega
    obtain ⟨ih_supp, ih_empty⟩ := ih (by omega)
    have hdef : prodIdem u (n + 1) = hammingIdem u ⟨n, hn_lt⟩ * prodIdem u n := by
      simp [prodIdem, hn_lt]
    rw [hdef]
    have hmul_val : ∀ U : Finset (Fin 16),
        (hammingIdem u ⟨n, hn_lt⟩ * prodIdem u n).val U =
          (2 : F)⁻¹ * ((prodIdem u n).val U +
            (hammingRoot u ⟨n, hn_lt⟩)⁻¹ *
              cliffWeight (pfisterWeight u) (hammingSet ⟨n, hn_lt⟩)
                (symmDiff (hammingSet ⟨n, hn_lt⟩) U) *
              (prodIdem u n).val (symmDiff (hammingSet ⟨n, hn_lt⟩) U)) := by
      intro U
      unfold hammingIdem hammingInv
      rw [smul_mul_assoc, add_mul, one_mul, smul_mul_assoc]
      simp only [CliffordAlg.smul_val, CliffordAlg.add_val]
      congr 1; congr 1
      rw [CliffordAlg.mul_val, Finset.sum_eq_single (hammingSet ⟨n, hn_lt⟩)]
      · simp [CliffordAlg.basis, mul_assoc]
      · intro S _ hS; simp [CliffordAlg.basis, hS]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨?_, ?_⟩
    · intro U hU k hk
      rw [hmul_val U] at hU
      have hne_k : k ≠ ⟨n, hn_lt⟩ := fun h => by subst h; simp at hk
      have hpiv_not_Sn : hammingPivot k ∉ hammingSet ⟨n, hn_lt⟩ := by
        rw [hammingPivot_mem_iff]; exact hne_k
      intro hpiv_U
      have hpiv_sd : hammingPivot k ∈ symmDiff (hammingSet ⟨n, hn_lt⟩) U := by
        simp [Finset.mem_symmDiff, hpiv_not_Sn, hpiv_U]
      have h1 : (prodIdem u n).val U = 0 := by
        by_contra hnz; exact ih_supp U hnz k (by omega) hpiv_U
      have h2 : (prodIdem u n).val (symmDiff (hammingSet ⟨n, hn_lt⟩) U) = 0 := by
        by_contra hnz; exact ih_supp _ hnz k (by omega) hpiv_sd
      simp [h1, h2] at hU
    · rw [hmul_val ∅, CliffordAlg.symmDiff_empty_right, ih_empty]
      have hSn_zero : (prodIdem u n).val (hammingSet ⟨n, hn_lt⟩) = 0 := by
        by_contra hnz
        exact ih_supp (hammingSet ⟨n, hn_lt⟩) hnz ⟨n, hn_lt⟩ le_rfl
          ((hammingPivot_mem_iff ⟨n, hn_lt⟩ ⟨n, hn_lt⟩).mpr rfl)
      rw [hSn_zero]
      simp [pow_succ, mul_comm]

lemma prodIdem_eight_ne_zero {F : Type} [Field F] [NeZero (2 : F)] (u : Fin 4 → F) :
    prodIdem u 8 ≠ 0 := by
  intro h0
  have he := (prodIdem_support_bound u 8 le_rfl).2
  rw [h0, CliffordAlg.zero_val] at he
  have h2 : ((2 : F)⁻¹) ^ 8 ≠ 0 := pow_ne_zero 8 (inv_ne_zero (NeZero.ne (2 : F)))
  exact h2 he.symm

-- Section 5: Dimension bound `finrank F V <= 128` for `V = EvenSubalg * e`

def evenSubOfBits (f : Fin 7 → Bool) : Finset (Fin 8) :=
  let tail : Finset (Fin 8) := (Finset.univ.filter (fun i : Fin 7 => f i = true)).image Fin.succ
  if tail.card % 2 = 1 then insert 0 tail else tail

lemma evenSubOfBits_surj (A : Finset (Fin 8)) (hA : A.card % 2 = 0) :
    ∃ f : Fin 7 → Bool, evenSubOfBits f = A := by
  let f : Fin 7 → Bool := fun i => decide (i.succ ∈ A)
  refine ⟨f, ?_⟩
  let tail : Finset (Fin 8) := (Finset.univ.filter (fun i : Fin 7 => f i = true)).image Fin.succ
  have htail : tail = A.erase 0 := by
    ext x
    simp only [tail, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, f,
      decide_eq_true_eq, Finset.mem_erase]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨Fin.succ_ne_zero i, hi⟩
    · rintro ⟨hx0, hxA⟩
      revert hx0 hxA
      refine Fin.cases (fun h _ => absurd rfl h) (fun i _ hi => ⟨i, hi, rfl⟩) x
  have h0 : 0 ∈ A ↔ tail.card % 2 = 1 := by
    rw [htail]
    have hc : (A.erase 0).card + (if 0 ∈ A then 1 else 0) = A.card := by
      split_ifs with h
      · exact Finset.card_erase_add_one h
      · simp [Finset.erase_eq_of_notMem h]
    by_cases h : 0 ∈ A
    · simp [h] at hc ⊢; omega
    · simp [h] at hc ⊢; omega
  change (if tail.card % 2 = 1 then insert 0 tail else tail) = A
  split_ifs with hp
  · rw [htail, Finset.insert_erase (h0.mpr hp)]
  · rw [htail, Finset.erase_eq_of_notMem (fun h => hp (h0.mp h))]

lemma basis_mul_prodIdem_mem_span {F : Type} [Field F] (u : Fin 4 → F) (hu : ∀ j, u j ≠ 0) :
    let e := prodIdem u 8
    let genVec : (Fin 7 → Bool) → CliffordAlg F 16 (pfisterWeight u) :=
      fun f => CliffordAlg.basis ((evenSubOfBits f).image nonPivotVal) * e
    ∀ U : Finset (Fin 16), U.card % 2 = 0 →
      CliffordAlg.basis U * e ∈ Submodule.span F (Set.range genVec) := by
  intro e genVec
  have hstep : ∀ (n : ℕ), n ≤ 8 → ∀ U : Finset (Fin 16), U.card % 2 = 0 →
      (∀ k : Fin 8, n ≤ k.val → hammingPivot k ∉ U) →
      CliffordAlg.basis U * e ∈ Submodule.span F (Set.range genVec) := by
    intro n
    induction n with
    | zero =>
      intro _ U hU hno
      let A : Finset (Fin 8) := Finset.univ.filter (fun i => nonPivotVal i ∈ U)
      have himg : A.image nonPivotVal = U := by
        ext x
        simp only [Finset.mem_image, A, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx
          obtain ⟨i, rfl⟩ := mem_nonPivot_of_not_pivot x (fun k hk => hno k (Nat.zero_le _) (hk ▸ hx))
          exact ⟨i, hx, rfl⟩
      have hA_card : A.card % 2 = 0 := by
        have hc : (A.image nonPivotVal).card = A.card :=
          Finset.card_image_of_injective A nonPivot_injective
        rw [himg] at hc
        omega
      obtain ⟨f, hf⟩ := evenSubOfBits_surj A hA_card
      rw [← himg, ← hf]
      exact Submodule.subset_span ⟨f, rfl⟩
    | succ n ih =>
      intro hn U hU hno
      have hn_lt : n < 8 := by omega
      let kn : Fin 8 := ⟨n, hn_lt⟩
      by_cases hpiv : hammingPivot kn ∈ U
      · let U' := symmDiff U (hammingSet kn)
        have hU'_even : U'.card % 2 = 0 := by
          rw [card_symmDiff_mod_two, hammingSet_card kn]; omega
        have hU'_no : ∀ k : Fin 8, n ≤ k.val → hammingPivot k ∉ U' := by
          intro k hk
          simp only [U', Finset.mem_symmDiff]
          by_cases hkn : k = kn
          · subst hkn
            simp [hpiv, (hammingPivot_mem_iff kn kn).mpr rfl]
          · have hgt : n + 1 ≤ k.val := by
              have : k.val ≠ n := fun h => hkn (Fin.ext h)
              omega
            have h1 : hammingPivot k ∉ U := hno k hgt
            have h2 : hammingPivot k ∉ hammingSet kn := by
              rw [hammingPivot_mem_iff]; exact hkn
            simp [h1, h2]
        have hmem' := ih (by omega) U' hU'_even hU'_no
        have hmul : CliffordAlg.basis U * e =
            ((hammingRoot u kn)⁻¹ * cliffWeight (pfisterWeight u) U (hammingSet kn)) •
              (CliffordAlg.basis U' * e) := by
          have he_inv : hammingInv u kn * e = e := hammingInv_mul_prodIdem u hu kn 8 kn.isLt
          calc CliffordAlg.basis U * e
              = CliffordAlg.basis U * (hammingInv u kn * e) := by rw [he_inv]
            _ = (CliffordAlg.basis U * hammingInv u kn) * e := by rw [mul_assoc]
            _ = (CliffordAlg.basis U * ((hammingRoot u kn)⁻¹ • CliffordAlg.basis (hammingSet kn))) * e := rfl
            _ = ((hammingRoot u kn)⁻¹ • (CliffordAlg.basis U * CliffordAlg.basis (hammingSet kn))) * e := by
                rw [mul_smul_comm]
            _ = ((hammingRoot u kn)⁻¹ •
                  (cliffWeight (pfisterWeight u) U (hammingSet kn) • CliffordAlg.basis U')) * e := by
                rw [CliffordAlg.basis_mul_basis]
            _ = ((hammingRoot u kn)⁻¹ * cliffWeight (pfisterWeight u) U (hammingSet kn)) •
                  (CliffordAlg.basis U' * e) := by rw [smul_smul, smul_mul_assoc]
        rw [hmul]
        exact Submodule.smul_mem _ _ hmem'
      · refine ih (by omega) U hU fun k hk => ?_
        by_cases hkn : k = kn
        · subst hkn; exact hpiv
        · have hgt : n + 1 ≤ k.val := by
            have : k.val ≠ n := fun h => hkn (Fin.ext h)
            omega
          exact hno k hgt
  intro U hU
  exact hstep 8 le_rfl U hU (fun k hk => by omega)

-- Section 6: Main proof of `H2`

lemma even_mul_mem_span {F : Type} [Field F] {m : ℕ} {w : Fin m → F}
    {S : Set (CliffordAlg F m w)}
    (e : CliffordAlg F m w)
    (hspan : ∀ U : Finset (Fin m), U.card % 2 = 0 →
      CliffordAlg.basis U * e ∈ Submodule.span F S)
    (z : CliffordAlg F m w) (hz : isEvenElem z) :
    z * e ∈ Submodule.span F S := by
  rw [← CliffordAlg.sum_val_smul_basis z, Finset.sum_mul]
  refine Submodule.sum_mem _ fun U _ => ?_
  by_cases hU : U.card % 2 = 0
  · rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ (hspan U hU)
  · have hU1 : U.card % 2 = 1 := by omega
    rw [hz U hU1, zero_smul, zero_mul]
    exact Submodule.zero_mem _

lemma contradiction_of_even_idem {F D A ι : Type} [Field F]
    [Ring D] [Algebra F D] [NoZeroDivisors D] [FiniteDimensional F D]
    [Ring A] [Algebra F A] [Fintype ι] [DecidableEq ι]
    (hfinD : Module.finrank F D = 256)
    (hcard : Fintype.card ι = 128)
    (ψ : D →ₐ[F] A)
    (e : A) (he_ne : e ≠ 0)
    (genVec : ι → A)
    (hV_mem : ∀ x : D, ψ x * e ∈ Submodule.span F (Set.range genVec)) : False := by
  let V : Submodule F A := Submodule.span F (Set.range genVec)
  let ρ : D →ₗ[F] V :=
    { toFun := fun x => ⟨ψ x * e, hV_mem x⟩
      map_add' := fun x y => Subtype.ext (by simp [map_add, add_mul])
      map_smul' := fun r x => Subtype.ext (by simp [map_smul]) }
  have hρ_inj : Function.Injective ρ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx0 : ψ x * e = 0 := congrArg Subtype.val hx
    by_contra hxne
    let mulR : D →ₗ[F] D :=
      { toFun := fun y => y * x
        map_add' := fun y₁ y₂ => add_mul y₁ y₂ x
        map_smul' := fun r y => smul_mul_assoc r y x }
    have hmulR_inj : Function.Injective mulR := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      exact (‹NoZeroDivisors D›.eq_zero_or_eq_zero_of_mul_eq_zero hy).resolve_right hxne
    have hmulR_surj : Function.Surjective mulR :=
      LinearMap.injective_iff_surjective.mp hmulR_inj
    obtain ⟨y, hy⟩ := hmulR_surj 1
    have hy' : y * x = 1 := hy
    have h1 : e = 0 := by
      calc e = 1 * e := (one_mul e).symm
        _ = ψ 1 * e := by rw [map_one]
        _ = ψ (y * x) * e := by rw [← hy']
        _ = ψ y * (ψ x * e) := by rw [map_mul, mul_assoc]
        _ = 0 := by rw [hx0, mul_zero]
    exact he_ne h1
  let Lgen : (ι → F) →ₗ[F] A :=
    { toFun := fun f => ∑ x, f x • genVec x
      map_add' := fun f g => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r f => by simp [Finset.smul_sum, mul_smul] }
  have hV_le_range : V ≤ LinearMap.range Lgen := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    refine ⟨Pi.single (M := fun _ => F) x (1 : F), ?_⟩
    change ∑ y, Pi.single (M := fun _ => F) x (1 : F) y • genVec y = genVec x
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [Pi.single_eq_of_ne hy]
    · intro h; exact absurd (Finset.mem_univ x) h
  have _ : FiniteDimensional F (LinearMap.range Lgen) := inferInstance
  have _ : FiniteDimensional F V := FiniteDimensional.span_of_finite F (Set.finite_range genVec)
  have hV_fin : Module.finrank F V ≤ 128 := by
    have h1 : Module.finrank F V ≤ Module.finrank F (LinearMap.range Lgen) :=
      Submodule.finrank_mono hV_le_range
    have h2 : Module.finrank F (LinearMap.range Lgen) ≤ Module.finrank F (ι → F) :=
      LinearMap.finrank_range_le Lgen
    rw [Module.finrank_fintype_fun_eq_card, hcard] at h2
    omega
  have hle : Module.finrank F D ≤ Module.finrank F V :=
    LinearMap.finrank_le_finrank_of_injective hρ_inj
  omega

theorem main_proof :
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H2_R1.H2 := by
  intro F _ _ a ha hdom c hc u hu T hT
  let eExpl := evenEquivExplicit a (ha (Fin.last 8))
  have _ : FiniteDimensional F
      (CliffordAlg F 8 (fun i => -(a (Fin.last 8))⁻¹ * a i.castSucc)) :=
    CliffordAlg.finiteDimensional _
  have _ : FiniteDimensional F (CliffordAlgebra.even (QuadraticMap.weightedSumSquares F a)) :=
    eExpl.toLinearEquiv.symm.finiteDimensional
  have hfinD : Module.finrank F (CliffordAlgebra.even (QuadraticMap.weightedSumSquares F a)) = 256 := by
    rw [eExpl.toLinearEquiv.finrank_eq, CliffordAlg.finrank_eq]
    norm_num
  have hcard : Fintype.card (Fin 7 → Bool) = 128 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  exact contradiction_of_even_idem hfinD hcard
    (embedToPfisterExplicit a c hc u T hT)
    (prodIdem u 8) (prodIdem_eight_ne_zero u)
    (fun f => CliffordAlg.basis ((evenSubOfBits f).image nonPivotVal) * prodIdem u 8)
    (fun x => even_mul_mem_span (prodIdem u 8) (basis_mul_prodIdem_mem_span u hu)
      (embedToPfisterExplicit a c hc u T hT x) (embedToPfisterExplicit_isEven a c hc u T hT x))

end OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H2_R1_H2

theorem OMA.solution :
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H2_R1.H2 :=
  OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H2_R1_H2.main_proof

