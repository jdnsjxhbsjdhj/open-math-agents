import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2.H1`.

For every `d : ℕ` (in particular `d >= 4`), let `m = 2 * d`, `R = MvPolynomial (Fin m) ℚ`,
`K = FractionRing R`, `t i = algebraMap R K (MvPolynomial.X i)`, and `a = Fin.snoc t (-1)`.
We prove:
1. `K` is countable of characteristic not `2` and every `a i` is nonzero.
2. `a` is anisotropic over `K`, by clearing denominators to `R` and comparing coordinate
   degree parities under `MonomialOrder.lex`.
3. `CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a)` has no zero divisors, by
   isomorphism with `CliffordAlgebra (QuadraticMap.weightedSumSquares K t)` (via
   `CliffordAlgebra.equivEven`), an injective algebra homomorphism into the explicit
   Clifford algebra `CliffordAlg K m t` on `Finset (Fin m) → K`, and the lexicographic
   scaled-degree argument `2 • ord.degree (x_S) + ind(S)` over `R`.
-/

namespace OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H1

open scoped BigOperators MonomialOrder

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

lemma symmDiff_assoc_finset (S T U : Finset (Fin m)) :
    symmDiff (symmDiff S T) U = symmDiff S (symmDiff T U) := by
  ext i
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> by_cases hU : i ∈ U <;>
    simp [Finset.mem_symmDiff, hS, hT, hU]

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
    have hTU : symmDiff T U = symmDiff S W := by
      rw [hU, symmDiff_cancel_left]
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
    · subst hU
      rw [symmDiff_cancel_left]
      simp
    · have hne : symmDiff S U ≠ T := by
        intro h
        apply hU
        rw [← h, symmDiff_cancel_left]
      simp [hU, hne]
  · intro A _ hA
    simp [basis, hA]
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
  have hinter : ({i} : Finset (Fin m)) ∩ {j} = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
    (Finset.disjoint_singleton.mpr hij)
  have hinter' : ({j} : Finset (Fin m)) ∩ {i} = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
    (Finset.disjoint_singleton.mpr hij.symm)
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

end CliffordAlg

-- Section 2: Injective algebra map from `CliffordAlgebra (weightedSumSquares K t)` to `CliffordAlg K m t`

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
       map_add' := fun u v => by
         simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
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

lemma iota_single_sq {K : Type} [Field K] {m : ℕ} (t : Fin m → K) (i : Fin m) :
    CliffordAlgebra.ι (QuadraticMap.weightedSumSquares K t) (Pi.single i 1) *
      CliffordAlgebra.ι (QuadraticMap.weightedSumSquares K t) (Pi.single i 1) =
    algebraMap K _ (t i) := by
  rw [CliffordAlgebra.ι_sq_scalar]
  congr 1
  rw [QuadraticMap.weightedSumSquares_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma iota_single_anticomm {K : Type} [Field K] {m : ℕ} (t : Fin m → K) {i j : Fin m} (hij : i ≠ j) :
    CliffordAlgebra.ι (QuadraticMap.weightedSumSquares K t) (Pi.single i 1) *
      CliffordAlgebra.ι (QuadraticMap.weightedSumSquares K t) (Pi.single j 1) =
    -(CliffordAlgebra.ι (QuadraticMap.weightedSumSquares K t) (Pi.single j 1) *
      CliffordAlgebra.ι (QuadraticMap.weightedSumSquares K t) (Pi.single i 1)) := by
  apply eq_neg_of_add_eq_zero_left
  rw [CliffordAlgebra.ι_mul_ι_add_swap]
  have hpol : QuadraticMap.polar (QuadraticMap.weightedSumSquares K t) (Pi.single i 1) (Pi.single j 1) = 0 := by
    unfold QuadraticMap.polar
    simp only [QuadraticMap.weightedSumSquares_apply, Pi.add_apply, smul_eq_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k = i
    · subst hki; simp [Pi.single_eq_of_ne hij]
    · by_cases hkj : k = j
      · subst hkj; simp [Pi.single_eq_of_ne hki]
      · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
  rw [hpol, map_zero]

lemma embList_to_explicit {K : Type} [Field K] {m : ℕ} (t : Fin m → K) :
    ∀ (l : List (Fin m)), l.Pairwise (· < ·) →
      cliffordToExplicit t (embList t l) = CliffordAlg.basis l.toFinset
  | [], _ => by
    simp [embList, CliffordAlg.basis]
    rfl
  | i :: l, hpair => by
    rw [List.pairwise_cons] at hpair
    obtain ⟨hhead, htail⟩ := hpair
    simp only [embList, map_mul, List.toFinset_cons]
    have hi : cliffordToExplicit t
        (CliffordAlgebra.ι (QuadraticMap.weightedSumSquares K t) (Pi.single i 1)) =
        CliffordAlg.gen i := by
      simp only [cliffordToExplicit, CliffordAlgebra.lift_ι_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hi, embList_to_explicit t l htail]
    exact CliffordAlg.gen_mul_basis_lt i l.toFinset (fun j hj => hhead j (List.mem_toFinset.mp hj))

lemma sort_pairwise_lt {m : ℕ} (S : Finset (Fin m)) :
    (S.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2

lemma pairwise_lt_eq_of_perm {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by simpa using (h b).mpr List.mem_cons_self
  | a :: _, [], _, _, h => by simpa using (h a).mp List.mem_cons_self
  | a :: t₁, b :: t₂, h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      have ha : a ∈ b :: t₂ := (h a).mp List.mem_cons_self
      have hb : b ∈ a :: t₁ := (h b).mpr List.mem_cons_self
      rcases List.mem_cons.mp ha with rfl | ha'
      · rfl
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exact absurd (lt_trans (h₁.1 b hb') (h₂.1 a ha')) (lt_irrefl a)
    subst b
    congr 1
    refine pairwise_lt_eq_of_perm h₁.2 h₂.2 fun x => ?_
    have hx := h x
    by_cases hxa : x = a
    · rw [hxa]
      have h1a : a ∉ t₁ := fun hm => lt_irrefl a (h₁.1 a hm)
      have h2a : a ∉ t₂ := fun hm => lt_irrefl a (h₂.1 a hm)
      simp [h1a, h2a]
    · simpa [List.mem_cons, hxa] using hx

lemma embBasis_to_explicit {K : Type} [Field K] {m : ℕ} (t : Fin m → K) (S : Finset (Fin m)) :
    cliffordToExplicit t (embBasis t S) = CliffordAlg.basis S := by
  unfold embBasis
  have hpair : (S.sort (· ≤ ·)).Pairwise (· < ·) := sort_pairwise_lt S
  have hto : (S.sort (· ≤ ·)).toFinset = S := Finset.sort_toFinset S (· ≤ ·)
  rw [embList_to_explicit t _ hpair, hto]

lemma iota_single_mul_embList {K : Type} [Field K] {m : ℕ} (t : Fin m → K) :
    ∀ (l : List (Fin m)), l.Pairwise (· < ·) → ∀ (i : Fin m),
      ∃ (c : K) (l' : List (Fin m)),
        l'.Pairwise (· < ·) ∧
        (∀ x ∈ l', x = i ∨ x ∈ l) ∧
        CliffordAlgebra.ι (QuadraticMap.weightedSumSquares K t) (Pi.single i 1) * embList t l =
          c • embList t l'
  | [], _, i => ⟨1, [i], List.pairwise_singleton _ _, fun x hx => Or.inl (List.mem_singleton.mp hx),
      by simp [embList]⟩
  | j :: l, hpair, i => by
    rw [List.pairwise_cons] at hpair
    obtain ⟨hhead, htail⟩ := hpair
    set e := fun k : Fin m => CliffordAlgebra.ι (QuadraticMap.weightedSumSquares K t) (Pi.single k 1)
    rcases lt_trichotomy i j with hij | rfl | hij
    · refine ⟨1, i :: j :: l, ?_, ?_, by simp [embList]⟩
      · rw [List.pairwise_cons]
        refine ⟨fun k hk => ?_, List.pairwise_cons.mpr ⟨hhead, htail⟩⟩
        rcases List.mem_cons.mp hk with rfl | hk'
        · exact hij
        · exact lt_trans hij (hhead k hk')
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr hx'
    · refine ⟨t i, l, htail, fun x hx => Or.inr (List.mem_cons_of_mem i hx), ?_⟩
      change e i * (e i * embList t l) = t i • embList t l
      rw [← mul_assoc, iota_single_sq t i, ← Algebra.smul_def]
    · obtain ⟨c, l', hl'_pair, hl'_sub, hl'_eq⟩ := iota_single_mul_embList t l htail i
      refine ⟨-c, j :: l', ?_, ?_, ?_⟩
      · rw [List.pairwise_cons]
        refine ⟨fun x hx => ?_, hl'_pair⟩
        rcases hl'_sub x hx with rfl | hxl
        · exact hij
        · exact hhead x hxl
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inr List.mem_cons_self
        · rcases hl'_sub x hx' with rfl | hxl
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem j hxl)
      · change e i * (e j * embList t l) = (-c) • (e j * embList t l')
        rw [← mul_assoc, iota_single_anticomm t (ne_of_gt hij), neg_mul, mul_assoc, hl'_eq,
          mul_smul_comm, neg_smul]

lemma sort_toFinset_eq_self {m : ℕ} (l : List (Fin m)) (h : l.Pairwise (· < ·)) :
    l.toFinset.sort (· ≤ ·) = l :=
  pairwise_lt_eq_of_perm (sort_pairwise_lt l.toFinset) h (fun x => by simp)

lemma embList_mem_span {K : Type} [Field K] {m : ℕ} (t : Fin m → K)
    (l : List (Fin m)) (h : l.Pairwise (· < ·)) :
    embList t l ∈ Submodule.span K (Set.range (embBasis t)) := by
  have hmem : embBasis t l.toFinset ∈ Submodule.span K (Set.range (embBasis t)) :=
    Submodule.subset_span ⟨l.toFinset, rfl⟩
  simpa only [embBasis, sort_toFinset_eq_self l h] using hmem

lemma span_embBasis_eq_top {K : Type} [Field K] {m : ℕ} (t : Fin m → K) :
    Submodule.span K (Set.range (embBasis t)) = ⊤ := by
  set Q := QuadraticMap.weightedSumSquares K t
  have hmul_single : ∀ (i : Fin m) (x : CliffordAlgebra Q),
      x ∈ Submodule.span K (Set.range (embBasis t)) →
      CliffordAlgebra.ι Q (Pi.single i 1) * x ∈ Submodule.span K (Set.range (embBasis t)) := by
    intro i x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨S, rfl⟩
      obtain ⟨c, l', hl'_pair, _, hl'_eq⟩ := iota_single_mul_embList t (S.sort (· ≤ ·))
        (sort_pairwise_lt S) i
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
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, smul_mul_assoc]
    exact Submodule.smul_mem _ (v i) (hmul_single i x hx)
  have hmul_all : ∀ (y : CliffordAlgebra Q), ∀ x ∈ Submodule.span K (Set.range (embBasis t)),
      y * x ∈ Submodule.span K (Set.range (embBasis t)) := by
    intro y
    induction y using CliffordAlgebra.induction with
    | algebraMap r =>
      intro x hx
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ r hx
    | ι v => exact hmul_vec v
    | mul a b ha hb =>
      intro x hx
      rw [mul_assoc]
      exact ha _ (hb x hx)
    | add a b ha hb =>
      intro x hx
      rw [add_mul]
      exact Submodule.add_mem _ (ha x hx) (hb x hx)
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
    rw [span_embBasis_eq_top t]
    trivial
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
    · intro U _ hne
      simp [CliffordAlg.basis, hne.symm]
    · intro h; exact absurd (Finset.mem_univ S) h
  simp [hc0]

-- Section 3: Algebra equivalence between `CliffordAlgebra.even (weightedSumSquares K (Fin.snoc t (-1)))`
-- and `CliffordAlgebra (weightedSumSquares K t)`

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
      ext i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simp [Fin.snoc_last]
      · simp [Fin.snoc_castSucc]
    map_smul' := fun c p => by
      ext i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simp [Fin.snoc_last]
      · simp [Fin.snoc_castSucc]
    map_app' := fun ⟨v, r⟩ => by
      change QuadraticMap.weightedSumSquares K (Fin.snoc (α := fun _ => K) t (-1))
          (Fin.snoc (α := fun _ => K) v r) =
        CliffordAlgebra.EquivEven.Q' (QuadraticMap.weightedSumSquares K t) (v, r)
      rw [CliffordAlgebra.EquivEven.Q'_apply]
      simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul,
        Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      ring }

noncomputable def evenEquivOfSnoc {K : Type} [Field K] {m : ℕ} (t : Fin m → K) :
    CliffordAlgebra.even (QuadraticMap.weightedSumSquares K (Fin.snoc (α := fun _ => K) t (-1))) →ₐ[K]
      CliffordAlgebra (QuadraticMap.weightedSumSquares K t) :=
  (CliffordAlgebra.equivEven (QuadraticMap.weightedSumSquares K t)).symm.toAlgHom.comp
    (evenMapOfIsometry (snocIsometry t).symm)

lemma evenEquivOfSnoc_injective {K : Type} [Field K] {m : ℕ} (t : Fin m → K) :
    Function.Injective (evenEquivOfSnoc t) := by
  unfold evenEquivOfSnoc
  refine (CliffordAlgebra.equivEven _).symm.injective.comp ?_
  intro x y hxy
  have hxy' : evenMapOfIsometry (snocIsometry t).symm x =
      evenMapOfIsometry (snocIsometry t).symm y := hxy
  have hid := evenMapOfIsometry_comp_symm (snocIsometry t).symm
  have hx := AlgHom.congr_fun hid x
  have hy := AlgHom.congr_fun hid y
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at hx hy
  rw [← hx, ← hy, hxy']

-- Section 4: Lexicographic monomial degree, anisotropy, and `NoZeroDivisors`

noncomputable def indFinsupp {m : ℕ} (S : Finset (Fin m)) : Fin m →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single i 1

lemma indFinsupp_apply {m : ℕ} (S : Finset (Fin m)) (i : Fin m) :
    indFinsupp S i = if i ∈ S then 1 else 0 := by
  classical
  unfold indFinsupp
  rw [Finsupp.finsetSum_apply]
  by_cases hi : i ∈ S
  · rw [if_pos hi, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Finsupp.single_eq_of_ne hji.symm]
    · intro h; exact absurd hi h
  · rw [if_neg hi]
    refine Finset.sum_eq_zero fun j hj => ?_
    exact Finsupp.single_eq_of_ne (fun h => hi (h ▸ hj))

lemma indFinsupp_add_identity {m : ℕ} (S T : Finset (Fin m)) :
    2 • indFinsupp (S ∩ T) + indFinsupp (symmDiff S T) = indFinsupp S + indFinsupp T := by
  ext i
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, indFinsupp_apply]
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
    simp [Finset.mem_inter, Finset.mem_symmDiff, hS, hT]

lemma scaled_deg_inj {m : ℕ} (d₁ d₂ : Fin m →₀ ℕ) (S₁ S₂ : Finset (Fin m))
    (h : 2 • d₁ + indFinsupp S₁ = 2 • d₂ + indFinsupp S₂) : S₁ = S₂ := by
  ext i
  have hi := congrArg (fun f : Fin m →₀ ℕ => (f i) % 2) h
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, indFinsupp_apply,
    Nat.mul_add_mod] at hi
  by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> simp [h1, h2] at hi ⊢

lemma monic_prod_X {m : ℕ} (S : Finset (Fin m)) :
    let ord : MonomialOrder (Fin m) := MonomialOrder.lex
    ord.degree (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin m) ℚ)) = indFinsupp S ∧
    ord.leadingCoeff (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin m) ℚ)) = 1 := by
  classical
  dsimp only
  set ord : MonomialOrder (Fin m) := MonomialOrder.lex
  induction S using Finset.induction_on with
  | empty =>
    simp [indFinsupp, ord.degree_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hmul_ne : ord.leadingCoeff (MvPolynomial.X a : MvPolynomial (Fin m) ℚ) *
        ord.leadingCoeff (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin m) ℚ)) ≠ 0 := by
      rw [ord.leadingCoeff_X, ih.2]; norm_num
    constructor
    · rw [ord.degree_mul_of_mul_leadingCoeff_ne_zero hmul_ne, ord.degree_X, ih.1]
      unfold indFinsupp
      rw [Finset.sum_insert ha]
    · rw [ord.leadingCoeff_mul_of_mul_leadingCoeff_ne_zero hmul_ne, ord.leadingCoeff_X, ih.2,
        one_mul]

lemma poly_anisotropic_snoc {m : ℕ} (p : Fin (m + 1) → MvPolynomial (Fin m) ℚ)
    (hsum : (∑ k : Fin m, MvPolynomial.X k * p k.castSucc ^ 2) +
      (-1 : MvPolynomial (Fin m) ℚ) * p (Fin.last m) ^ 2 = 0) :
    p = 0 := by
  classical
  let R := MvPolynomial (Fin m) ℚ
  set ord : MonomialOrder (Fin m) := MonomialOrder.lex
  by_contra hp
  let term : Fin (m + 1) → R := fun i =>
    if h : i.val < m then MvPolynomial.X ⟨i.val, h⟩ * p i ^ 2 else (-1 : R) * p i ^ 2
  have hsum_term : ∑ i : Fin (m + 1), term i = 0 := by
    rw [Fin.sum_univ_castSucc]
    have h1 : ∀ k : Fin m, term k.castSucc = MvPolynomial.X k * p k.castSucc ^ 2 := by
      intro k; dsimp [term]; rw [if_pos k.isLt]
    have h2 : term (Fin.last m) = (-1 : R) * p (Fin.last m) ^ 2 := by
      dsimp [term]; rw [dif_neg (by simp)]
    rw [Finset.sum_congr rfl fun k _ => h1 k, h2]
    exact hsum
  let S : Finset (Fin (m + 1)) := Finset.univ.filter (fun i => p i ≠ 0)
  have hS_ne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hp
    funext i
    by_contra hi
    have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [hne] at this
    exact Finset.notMem_empty i this
  have hterm_deg : ∀ i ∈ S,
      ord.degree (term i) =
        (if h : i.val < m then Finsupp.single ⟨i.val, h⟩ 1 else 0) + 2 • ord.degree (p i) ∧
      term i ≠ 0 := by
    intro i hi
    have hpi : p i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hlc : ord.leadingCoeff (p i) ≠ 0 := ord.leadingCoeff_ne_zero_iff.mpr hpi
    have hsq_ne : ord.leadingCoeff (p i) * ord.leadingCoeff (p i) ≠ 0 := mul_ne_zero hlc hlc
    have hdeg_sq : ord.degree (p i ^ 2) = 2 • ord.degree (p i) := by
      rw [sq, ord.degree_mul_of_mul_leadingCoeff_ne_zero hsq_ne, two_nsmul]
    have hlc_sq : ord.leadingCoeff (p i ^ 2) ≠ 0 := by
      rw [sq, ord.leadingCoeff_mul_of_mul_leadingCoeff_ne_zero hsq_ne]
      exact hsq_ne
    by_cases hm : i.val < m
    · dsimp [term]
      rw [dif_pos hm]
      have hmul_ne : ord.leadingCoeff (MvPolynomial.X ⟨i.val, hm⟩ : R) *
          ord.leadingCoeff (p i ^ 2) ≠ 0 := by
        rw [ord.leadingCoeff_X, one_mul]; exact hlc_sq
      refine ⟨?_, ord.leadingCoeff_ne_zero_iff.mp ?_⟩
      · rw [ord.degree_mul_of_mul_leadingCoeff_ne_zero hmul_ne, ord.degree_X, hdeg_sq, dif_pos hm]
      · rw [ord.leadingCoeff_mul_of_mul_leadingCoeff_ne_zero hmul_ne]; exact hmul_ne
    · dsimp [term]
      rw [dif_neg hm]
      have hneg1 : (-1 : R) = MvPolynomial.C (-1 : ℚ) := by simp
      have hmul_ne : ord.leadingCoeff (-1 : R) * ord.leadingCoeff (p i ^ 2) ≠ 0 := by
        rw [hneg1, ord.leadingCoeff_C]; exact mul_ne_zero (by norm_num) hlc_sq
      refine ⟨?_, ord.leadingCoeff_ne_zero_iff.mp ?_⟩
      · rw [ord.degree_mul_of_mul_leadingCoeff_ne_zero hmul_ne, hneg1, ord.degree_C, hdeg_sq, dif_neg hm]
      · rw [ord.leadingCoeff_mul_of_mul_leadingCoeff_ne_zero hmul_ne]; exact hmul_ne
  obtain ⟨i₀, hi₀S, hi₀_max⟩ := Finset.exists_max_image S (fun i => ord.toSyn (ord.degree (term i))) hS_ne
  have hdeg_inj : ∀ i ∈ S, i ≠ i₀ → ord.degree (term i) ≠ ord.degree (term i₀) := by
    intro i hi hne heq
    have h1 := (hterm_deg i hi).1
    have h2 := (hterm_deg i₀ hi₀S).1
    rw [h1, h2] at heq
    have hpar : ∀ j : Fin m,
        ((if h : i.val < m then Finsupp.single ⟨i.val, h⟩ 1 else (0 : Fin m →₀ ℕ)) j) % 2 =
        ((if h : i₀.val < m then Finsupp.single ⟨i₀.val, h⟩ 1 else (0 : Fin m →₀ ℕ)) j) % 2 := by
      intro j
      have hj := congrArg (fun f : Fin m →₀ ℕ => (f j) % 2) heq
      simpa only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.add_mul_mod_self_left] using hj
    by_cases h1m : i.val < m
    · have hj := hpar ⟨i.val, h1m⟩
      rw [dif_pos h1m, Finsupp.single_eq_same] at hj
      by_cases h2m : i₀.val < m
      · rw [dif_pos h2m] at hj
        by_cases he : (⟨i₀.val, h2m⟩ : Fin m) = ⟨i.val, h1m⟩
        · exact hne (Fin.ext (congrArg Fin.val he).symm)
        · rw [Finsupp.single_eq_of_ne (Ne.symm he)] at hj
          simp at hj
      · rw [dif_neg h2m, Finsupp.zero_apply] at hj
        simp at hj
    · by_cases h2m : i₀.val < m
      · have hj := hpar ⟨i₀.val, h2m⟩
        rw [dif_neg h1m, dif_pos h2m, Finsupp.zero_apply, Finsupp.single_eq_same] at hj
        simp at hj
      · exact hne (Fin.ext (by omega))
  have hcoeff0 : (∑ i : Fin (m + 1), term i).coeff (ord.degree (term i₀)) = 0 := by
    rw [hsum_term, MvPolynomial.coeff_zero]
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single i₀] at hcoeff0
  · exact (hterm_deg i₀ hi₀S).2 (ord.leadingCoeff_eq_zero_iff.mp hcoeff0)
  · intro i _ hne
    by_cases hiS : i ∈ S
    · have hle := hi₀_max i hiS
      have hlt : ord.degree (term i) ≺[ord] ord.degree (term i₀) :=
        lt_of_le_of_ne hle (fun h => hdeg_inj i hiS hne (ord.toSyn.injective h))
      exact ord.coeff_eq_zero_of_lt hlt
    · have hpi0 : p i = 0 := by
        by_contra h
        exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      have hterm0 : term i = 0 := by
        dsimp [term]; split_ifs <;> simp [hpi0]
      rw [hterm0, MvPolynomial.coeff_zero]
  · intro h; exact absurd (Finset.mem_univ i₀) h

lemma cliffordAlg_poly_noZeroDivisors (m : ℕ) :
    NoZeroDivisors (CliffordAlg (MvPolynomial (Fin m) ℚ) m (fun i => MvPolynomial.X i)) := by
  classical
  set R := MvPolynomial (Fin m) ℚ
  set ord : MonomialOrder (Fin m) := MonomialOrder.lex
  refine ⟨fun {x y} hxy => ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨hx, hy⟩ := hne
  let SX : Finset (Finset (Fin m)) := Finset.univ.filter (fun S => x.val S ≠ 0)
  let SY : Finset (Finset (Fin m)) := Finset.univ.filter (fun T => y.val T ≠ 0)
  have hSX : SX.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hx; apply CliffordAlg.ext; intro S
    by_contra hS
    have hm : S ∈ SX := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩
    rw [h] at hm; exact Finset.notMem_empty S hm
  have hSY : SY.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hy; apply CliffordAlg.ext; intro T
    by_contra hT
    have hm : T ∈ SY := Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩
    rw [h] at hm; exact Finset.notMem_empty T hm
  let sdegX : Finset (Fin m) → ord.syn := fun S => ord.toSyn (2 • ord.degree (x.val S) + indFinsupp S)
  let sdegY : Finset (Fin m) → ord.syn := fun T => ord.toSyn (2 • ord.degree (y.val T) + indFinsupp T)
  obtain ⟨S₀, hS₀, hS₀_max⟩ := Finset.exists_max_image SX sdegX hSX
  obtain ⟨T₀, hT₀, hT₀_max⟩ := Finset.exists_max_image SY sdegY hSY
  let U₀ : Finset (Fin m) := symmDiff S₀ T₀
  have hU₀_val : (x * y).val U₀ = 0 := by
    rw [hxy]; rfl
  let d₀ : Fin m →₀ ℕ := indFinsupp (S₀ ∩ T₀) + ord.degree (x.val S₀) + ord.degree (y.val T₀)
  have hterm_deg_lc : ∀ (S T : Finset (Fin m)), x.val S ≠ 0 → y.val T ≠ 0 →
      ord.degree (cliffWeight (fun i => (MvPolynomial.X i : R)) S T * x.val S * y.val T) =
        indFinsupp (S ∩ T) + ord.degree (x.val S) + ord.degree (y.val T) ∧
      ord.leadingCoeff (cliffWeight (fun i => (MvPolynomial.X i : R)) S T * x.val S * y.val T) ≠ 0 := by
    intro S T hxS hyT
    have hsign_ne : ((cliffSign S T : ℤ) : ℚ) ≠ 0 := by
      unfold cliffSign
      norm_cast
      exact pow_ne_zero _ (by norm_num)
    have hC_eq : ((cliffSign S T : ℤ) : R) = MvPolynomial.C ((cliffSign S T : ℤ) : ℚ) := by simp
    have hprod := monic_prod_X (S ∩ T)
    have hcw_mul : ord.leadingCoeff ((cliffSign S T : ℤ) : R) *
        ord.leadingCoeff (∏ i ∈ S ∩ T, (MvPolynomial.X i : R)) ≠ 0 := by
      rw [hC_eq, ord.leadingCoeff_C, hprod.2, mul_one]; exact hsign_ne
    have hcw_deg : ord.degree (cliffWeight (fun i => (MvPolynomial.X i : R)) S T) = indFinsupp (S ∩ T) := by
      unfold cliffWeight
      rw [ord.degree_mul_of_mul_leadingCoeff_ne_zero hcw_mul, hC_eq, ord.degree_C, hprod.1, zero_add]
    have hcw_lc : ord.leadingCoeff (cliffWeight (fun i => (MvPolynomial.X i : R)) S T) ≠ 0 := by
      unfold cliffWeight
      rw [ord.leadingCoeff_mul_of_mul_leadingCoeff_ne_zero hcw_mul]; exact hcw_mul
    have hx_lc : ord.leadingCoeff (x.val S) ≠ 0 := ord.leadingCoeff_ne_zero_iff.mpr hxS
    have hy_lc : ord.leadingCoeff (y.val T) ≠ 0 := ord.leadingCoeff_ne_zero_iff.mpr hyT
    have h1_ne : ord.leadingCoeff (cliffWeight (fun i => (MvPolynomial.X i : R)) S T) *
        ord.leadingCoeff (x.val S) ≠ 0 := mul_ne_zero hcw_lc hx_lc
    have h1_deg : ord.degree (cliffWeight (fun i => (MvPolynomial.X i : R)) S T * x.val S) =
        indFinsupp (S ∩ T) + ord.degree (x.val S) := by
      rw [ord.degree_mul_of_mul_leadingCoeff_ne_zero h1_ne, hcw_deg]
    have h1_lc : ord.leadingCoeff (cliffWeight (fun i => (MvPolynomial.X i : R)) S T * x.val S) ≠ 0 := by
      rw [ord.leadingCoeff_mul_of_mul_leadingCoeff_ne_zero h1_ne]; exact h1_ne
    have h2_ne : ord.leadingCoeff (cliffWeight (fun i => (MvPolynomial.X i : R)) S T * x.val S) *
        ord.leadingCoeff (y.val T) ≠ 0 := mul_ne_zero h1_lc hy_lc
    exact ⟨by rw [ord.degree_mul_of_mul_leadingCoeff_ne_zero h2_ne, h1_deg],
      by rw [ord.leadingCoeff_mul_of_mul_leadingCoeff_ne_zero h2_ne]; exact h2_ne⟩
  have hcoeff0 : ((x * y).val U₀).coeff d₀ = 0 := by
    rw [hU₀_val, MvPolynomial.coeff_zero]
  rw [CliffordAlg.mul_val, MvPolynomial.coeff_sum, Finset.sum_eq_single S₀] at hcoeff0
  · have hT_eq : symmDiff S₀ U₀ = T₀ := CliffordAlg.symmDiff_cancel_left S₀ T₀
    rw [hT_eq] at hcoeff0
    have h0 := hterm_deg_lc S₀ T₀ (Finset.mem_filter.mp hS₀).2 (Finset.mem_filter.mp hT₀).2
    dsimp only [d₀] at hcoeff0
    rw [← h0.1] at hcoeff0
    exact h0.2 hcoeff0
  · intro S _ hne
    let T := symmDiff S U₀
    by_cases hxS : x.val S = 0
    · simp [hxS]
    by_cases hyT : y.val T = 0
    · simp [T, hyT]
    have hS_mem : S ∈ SX := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hxS⟩
    have hT_mem : T ∈ SY := Finset.mem_filter.mpr ⟨Finset.mem_univ T, hyT⟩
    have hS_lt : sdegX S < sdegX S₀ :=
      lt_of_le_of_ne (hS₀_max S hS_mem) (fun h => hne (scaled_deg_inj _ _ S S₀ (ord.toSyn.injective h)))
    have hT_le : sdegY T ≤ sdegY T₀ := hT₀_max T hT_mem
    have hsum_lt : sdegX S + sdegY T < sdegX S₀ + sdegY T₀ := add_lt_add_of_lt_of_le hS_lt hT_le
    let dST : Fin m →₀ ℕ := indFinsupp (S ∩ T) + ord.degree (x.val S) + ord.degree (y.val T)
    have hid_ST : 2 • dST + indFinsupp U₀ =
        (2 • ord.degree (x.val S) + indFinsupp S) + (2 • ord.degree (y.val T) + indFinsupp T) := by
      have hsd : symmDiff S T = U₀ := CliffordAlg.symmDiff_cancel_left S U₀
      dsimp [dST]
      rw [smul_add, smul_add, ← hsd]
      calc 2 • indFinsupp (S ∩ T) + 2 • ord.degree (x.val S) + 2 • ord.degree (y.val T) +
            indFinsupp (symmDiff S T)
          = (2 • indFinsupp (S ∩ T) + indFinsupp (symmDiff S T)) +
            2 • ord.degree (x.val S) + 2 • ord.degree (y.val T) := by abel
        _ = (indFinsupp S + indFinsupp T) + 2 • ord.degree (x.val S) + 2 • ord.degree (y.val T) := by
            rw [indFinsupp_add_identity S T]
        _ = (2 • ord.degree (x.val S) + indFinsupp S) + (2 • ord.degree (y.val T) + indFinsupp T) := by
            abel
    have hid_0 : 2 • d₀ + indFinsupp U₀ =
        (2 • ord.degree (x.val S₀) + indFinsupp S₀) + (2 • ord.degree (y.val T₀) + indFinsupp T₀) := by
      dsimp [d₀, U₀]
      rw [smul_add, smul_add]
      calc 2 • indFinsupp (S₀ ∩ T₀) + 2 • ord.degree (x.val S₀) + 2 • ord.degree (y.val T₀) +
            indFinsupp (symmDiff S₀ T₀)
          = (2 • indFinsupp (S₀ ∩ T₀) + indFinsupp (symmDiff S₀ T₀)) +
            2 • ord.degree (x.val S₀) + 2 • ord.degree (y.val T₀) := by abel
        _ = (indFinsupp S₀ + indFinsupp T₀) + 2 • ord.degree (x.val S₀) + 2 • ord.degree (y.val T₀) := by
            rw [indFinsupp_add_identity S₀ T₀]
        _ = (2 • ord.degree (x.val S₀) + indFinsupp S₀) + (2 • ord.degree (y.val T₀) + indFinsupp T₀) := by
            abel
    have h2_lt : ord.toSyn (2 • dST) < ord.toSyn (2 • d₀) := by
      apply lt_of_add_lt_add_right (a := ord.toSyn (indFinsupp U₀))
      rw [← map_add, ← map_add, hid_ST, hid_0, map_add, map_add]
      exact hsum_lt
    have hd_lt : dST ≺[ord] d₀ := by
      by_contra hle
      rw [not_lt] at hle
      have h2le : ord.toSyn (2 • d₀) ≤ ord.toSyn (2 • dST) := by
        rw [two_nsmul, two_nsmul, map_add, map_add]
        exact add_le_add hle hle
      exact not_lt_of_ge h2le h2_lt
    have hdeg_eq := (hterm_deg_lc S T hxS hyT).1
    exact ord.coeff_eq_zero_of_lt (by rw [hdeg_eq]; exact hd_lt)
  · intro h; exact absurd (Finset.mem_univ S₀) h

lemma cliffordAlg_frac_noZeroDivisors (m : ℕ) :
    let R := MvPolynomial (Fin m) ℚ
    let K := FractionRing R
    NoZeroDivisors (CliffordAlg K m (fun i => algebraMap R K (MvPolynomial.X i))) := by
  classical
  dsimp only
  set R := MvPolynomial (Fin m) ℚ
  set K := FractionRing R
  set t : Fin m → K := fun i => algebraMap R K (MvPolynomial.X i)
  have _ : NoZeroDivisors (CliffordAlg R m (fun i => MvPolynomial.X i)) :=
    cliffordAlg_poly_noZeroDivisors m
  refine ⟨fun {x y} hxy => ?_⟩
  obtain ⟨dx, hdx⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) x.val
  obtain ⟨dy, hdy⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) y.val
  choose rx hrx using hdx
  choose ry hry using hdy
  let xR : CliffordAlg R m (fun i => MvPolynomial.X i) := ⟨rx⟩
  let yR : CliffordAlg R m (fun i => MvPolynomial.X i) := ⟨ry⟩
  have hdx_ne : algebraMap R K (dx : R) ≠ 0 :=
    fun h => nonZeroDivisors.ne_zero dx.2 (IsFractionRing.injective R K (h.trans (map_zero _).symm))
  have hdy_ne : algebraMap R K (dy : R) ≠ 0 :=
    fun h => nonZeroDivisors.ne_zero dy.2 (IsFractionRing.injective R K (h.trans (map_zero _).symm))
  have hcw_map : ∀ S T : Finset (Fin m),
      algebraMap R K (cliffWeight (fun i => MvPolynomial.X i) S T) = cliffWeight t S T := by
    intro S T
    unfold cliffWeight
    simp only [map_mul, map_intCast, map_prod, t]
  have hmul_zero : xR * yR = 0 := by
    apply CliffordAlg.ext
    intro U
    apply IsFractionRing.injective R K
    rw [CliffordAlg.zero_val, map_zero, CliffordAlg.mul_val, map_sum]
    have hterm : ∀ S : Finset (Fin m),
        algebraMap R K (cliffWeight (fun i => MvPolynomial.X i) S (symmDiff S U) *
          xR.val S * yR.val (symmDiff S U)) =
        (algebraMap R K (dx : R) * algebraMap R K (dy : R)) *
          (cliffWeight t S (symmDiff S U) * x.val S * y.val (symmDiff S U)) := by
      intro S
      rw [map_mul, map_mul, hcw_map]
      have hxS : algebraMap R K (xR.val S) = algebraMap R K (dx : R) * x.val S := by
        simpa [xR, Algebra.smul_def] using hrx S
      have hyS : algebraMap R K (yR.val (symmDiff S U)) =
          algebraMap R K (dy : R) * y.val (symmDiff S U) := by
        simpa [yR, Algebra.smul_def] using hry (symmDiff S U)
      rw [hxS, hyS]
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    have hval0 : (x * y).val U = 0 := by rw [hxy]; rfl
    rw [CliffordAlg.mul_val] at hval0
    rw [hval0, mul_zero]
  rcases eq_zero_or_eq_zero_of_mul_eq_zero hmul_zero with hxR0 | hyR0
  · left
    apply CliffordAlg.ext
    intro U
    have hU : algebraMap R K (dx : R) * x.val U = 0 := by
      have h1 : algebraMap R K (xR.val U) = algebraMap R K (dx : R) * x.val U := by
        simpa [xR, Algebra.smul_def] using hrx U
      rw [← h1, hxR0, CliffordAlg.zero_val, map_zero]
    exact (mul_eq_zero.mp hU).resolve_left hdx_ne
  · right
    apply CliffordAlg.ext
    intro U
    have hU : algebraMap R K (dy : R) * y.val U = 0 := by
      have h1 : algebraMap R K (yR.val U) = algebraMap R K (dy : R) * y.val U := by
        simpa [yR, Algebra.smul_def] using hry U
      rw [← h1, hyR0, CliffordAlg.zero_val, map_zero]
    exact (mul_eq_zero.mp hU).resolve_left hdy_ne

lemma frac_anisotropic_snoc (m : ℕ) :
    let R := MvPolynomial (Fin m) ℚ
    let K := FractionRing R
    let t : Fin m → K := fun i => algebraMap R K (MvPolynomial.X i)
    let a : Fin (m + 1) → K := Fin.snoc t (-1)
    ∀ x : Fin (m + 1) → K, (∑ i : Fin (m + 1), a i * x i ^ 2) = 0 → x = 0 := by
  classical
  dsimp only
  set R := MvPolynomial (Fin m) ℚ
  set K := FractionRing R
  set t : Fin m → K := fun i => algebraMap R K (MvPolynomial.X i)
  set a : Fin (m + 1) → K := Fin.snoc t (-1)
  intro x hx
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) x
  choose p hp using hD
  have hD_ne : algebraMap R K (D : R) ≠ 0 :=
    fun h => nonZeroDivisors.ne_zero D.2 (IsFractionRing.injective R K (h.trans (map_zero _).symm))
  have hpoly : (∑ k : Fin m, MvPolynomial.X k * p k.castSucc ^ 2) +
      (-1 : R) * p (Fin.last m) ^ 2 = 0 := by
    apply IsFractionRing.injective R K
    rw [map_add, map_sum, map_mul, map_neg, map_one, map_pow, map_zero]
    have hterm : ∀ k : Fin m,
        algebraMap R K (MvPolynomial.X k * p k.castSucc ^ 2) =
          (algebraMap R K (D : R)) ^ 2 * (a k.castSucc * x k.castSucc ^ 2) := by
      intro k
      have hpk : algebraMap R K (p k.castSucc) = algebraMap R K (D : R) * x k.castSucc := by
        simpa [Algebra.smul_def] using hp k.castSucc
      rw [map_mul, map_pow, hpk]
      dsimp [a, t]
      rw [Fin.snoc_castSucc]
      ring
    have hlast : (-1 : K) * algebraMap R K (p (Fin.last m)) ^ 2 =
        (algebraMap R K (D : R)) ^ 2 * (a (Fin.last m) * x (Fin.last m) ^ 2) := by
      have hpl : algebraMap R K (p (Fin.last m)) = algebraMap R K (D : R) * x (Fin.last m) := by
        simpa [Algebra.smul_def] using hp (Fin.last m)
      rw [hpl]
      dsimp [a]
      rw [Fin.snoc_last]
      ring
    simp_rw [hterm]
    rw [hlast, ← Finset.mul_sum, ← mul_add]
    have hx' : (∑ i : Fin m, a i.castSucc * x i.castSucc ^ 2) +
        a (Fin.last m) * x (Fin.last m) ^ 2 = 0 := by
      simpa only [Fin.sum_univ_castSucc] using hx
    rw [hx', mul_zero]
  have hp0 : p = 0 := poly_anisotropic_snoc p hpoly
  funext i
  have hpi : algebraMap R K (D : R) * x i = 0 := by
    have h1 : algebraMap R K (p i) = algebraMap R K (D : R) * x i := by
      simpa [Algebra.smul_def] using hp i
    rw [← h1, hp0, Pi.zero_apply, map_zero]
  exact (mul_eq_zero.mp hpi).resolve_left hD_ne

end OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H1

theorem OMA.solution :
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2.H1 := by
  intro d _ _ _
  let m := 2 * d
  let R := MvPolynomial (Fin m) ℚ
  let K := FractionRing R
  let t : Fin m → K := fun i => algebraMap R K (MvPolynomial.X i)
  let a : Fin (m + 1) → K := Fin.snoc (α := fun _ => K) t (-1)
  have _ : Countable R :=
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2.countable_mvPolynomial_fin m ℚ
  have hCK : Countable K :=
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2.countable_fractionRing R
  have h2K : NeZero (2 : K) := NeZero.nat_of_injective (n := 2) (algebraMap ℚ K).injective
  refine ⟨K, inferInstance, h2K, hCK, a, ?_, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · change Fin.snoc (α := fun _ => K) t (-1) (Fin.last m) ≠ 0
      rw [Fin.snoc_last]
      exact neg_ne_zero.mpr one_ne_zero
    · simp only [a, Fin.snoc_castSucc, t]
      intro h0
      have hX0 : (MvPolynomial.X k : R) = 0 :=
        IsFractionRing.injective R K (h0.trans (map_zero _).symm)
      have hev := congrArg (MvPolynomial.eval (fun _ : Fin m => (1 : ℚ))) hX0
      simp at hev
  · exact OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H1.frac_anisotropic_snoc m
  · have _ : NoZeroDivisors (OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H1.CliffordAlg K m t) :=
      OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H1.cliffordAlg_frac_noZeroDivisors m
    let φ := (OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H1.cliffordToExplicit t).comp
      (OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H1.evenEquivOfSnoc t)
    have hφ_inj : Function.Injective φ :=
      (OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H1.cliffordToExplicit_injective t).comp
        (OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H1.evenEquivOfSnoc_injective t)
    exact Function.Injective.noZeroDivisors φ hφ_inj (map_zero φ) (map_mul φ)
