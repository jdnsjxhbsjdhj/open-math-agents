import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Proof of `R1.H2.R2.H2.R1.H3.R1.H1`: purely transcendental preservation of an almost-essential
non-4-fold-Pfister-neighbor 9-form

Over `E = FractionRing (MvPolynomial (Fin 9) F)`:
1. Anisotropy is preserved by `anisotropic_fractionRing_mvPolynomial`.
2. `F` is infinite by Chevalley-Warning (`infinite_of_anisotropic`), so non-4-fold-Pfister-neighbor
   status is preserved by `noPfisterNeighbor_fractionRing_mvPolynomial`.
3. Almost-essentiality (no three nonzero pairwise orthogonal idempotents in `CliffordAlgebra.even`)
   is preserved by identifying `CliffordAlgebra.even` with the explicit polynomial-multiplication
   algebra `CliffordAlg K 8 t` and applying rational specialization (`exists_specialization`) to
   the `3 × 256` coordinates of any three putative nonzero pairwise orthogonal idempotents.
-/

namespace OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H2_R1_H3_R1_H1

open scoped BigOperators
open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H2_R1_H3_R1

-- Section 1: Explicit Clifford algebra on `Finset (Fin m) → K`

def invCount {m : ℕ} (S T : Finset (Fin m)) : ℕ :=
  ∑ i ∈ S, (T.filter (· < i)).card

def cliffSign {m : ℕ} (S T : Finset (Fin m)) : ℤ :=
  (-1) ^ invCount S T

def cliffWeight {K : Type*} [CommRing K] {m : ℕ} (c : Fin m → K) (S T : Finset (Fin m)) : K :=
  (cliffSign S T : K) * ∏ i ∈ S ∩ T, c i

lemma invCount_empty_left {m : ℕ} (T : Finset (Fin m)) : invCount ∅ T = 0 := by
  simp [invCount]

lemma invCount_empty_right {m : ℕ} (S : Finset (Fin m)) : invCount S ∅ = 0 := by
  simp [invCount]

lemma cliffWeight_empty_left {K : Type*} [CommRing K] {m : ℕ} (c : Fin m → K)
    (T : Finset (Fin m)) : cliffWeight c ∅ T = 1 := by
  simp [cliffWeight, cliffSign, invCount_empty_left]

lemma cliffWeight_empty_right {K : Type*} [CommRing K] {m : ℕ} (c : Fin m → K)
    (S : Finset (Fin m)) : cliffWeight c S ∅ = 1 := by
  simp [cliffWeight, cliffSign, invCount_empty_right]

lemma cliffWeight_map {A B : Type*} [CommRing A] [CommRing B] {m : ℕ} (φ : A →+* B)
    (c : Fin m → A) (S T : Finset (Fin m)) :
    φ (cliffWeight c S T) = cliffWeight (fun i => φ (c i)) S T := by
  simp [cliffWeight, map_mul, map_intCast, map_prod]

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

lemma cliffWeight_cocycle {K : Type*} [CommRing K] {m : ℕ} (c : Fin m → K)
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

structure CliffordAlg (K : Type*) (m : ℕ) (c : Fin m → K) where
  val : Finset (Fin m) → K

namespace CliffordAlg

variable {K : Type*} [CommRing K] {m : ℕ} {c : Fin m → K}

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

def map {A B : Type*} [CommRing A] [CommRing B] {m : ℕ} {t : Fin m → A}
    (φ : A →+* B) : CliffordAlg A m t →+* CliffordAlg B m (fun i => φ (t i)) where
  toFun := fun x => ⟨fun U => φ (x.val U)⟩
  map_one' := ext fun U => by by_cases hU : U = ∅ <;> simp [hU]
  map_mul' := fun x y => ext fun U => by
    change φ (∑ S : Finset (Fin m), cliffWeight t S (symmDiff S U) * x.val S * y.val (symmDiff S U)) =
      ∑ S : Finset (Fin m), cliffWeight (fun i => φ (t i)) S (symmDiff S U) *
        φ (x.val S) * φ (y.val (symmDiff S U))
    rw [map_sum]
    refine Finset.sum_congr rfl fun S _ => by rw [map_mul, map_mul, cliffWeight_map]
  map_zero' := ext fun U => by simp
  map_add' := fun x y => ext fun U => by simp

lemma map_injective {A B : Type*} [CommRing A] [CommRing B] {m : ℕ} {t : Fin m → A}
    {φ : A →+* B} (hφ : Function.Injective φ) : Function.Injective (map (t := t) φ) := by
  intro x y h
  apply ext
  intro U
  exact hφ (congrArg (fun z : CliffordAlg B m (fun i => φ (t i)) => z.val U) h)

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

end CliffordAlg

-- Section 2: Isomorphism `CliffordAlgebra.even (weightedSumSquares K a) ≃ₐ[K] CliffordAlg K m t`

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
  congr 1; ext x; simp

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

-- Section 3: Infinitude from anisotropy and rational specialization of orthogonal idempotents

lemma infinite_of_anisotropic {F ι : Type*} [Field F] [Fintype ι]
    (hι : 2 < Fintype.card ι) (a : ι → F)
    (ha : ∀ x : ι → F, (∑ i, a i * x i ^ 2) = 0 → x = 0) : Infinite F := by
  classical
  by_contra! hn
  let _ := Fintype.ofFinite F
  let _ : CharP F (ringChar F) := ringChar.charP F
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  let f : ι → MvPolynomial ι F := fun i => MvPolynomial.C (a i) * MvPolynomial.X i ^ 2
  have hdeg (s : Finset ι) : (∑ i ∈ s, f i).totalDegree ≤ 2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      apply (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ih)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X_pow])
  let P : MvPolynomial ι F := ∑ i, f i
  have heval (x : ι → F) : MvPolynomial.eval x P = ∑ i, a i * x i ^ 2 := by
    simp [P, f, map_sum]
  have hdiv := char_dvd_card_solutions (ringChar F)
    (f := P) ((hdeg Finset.univ).trans_lt hι)
  let _ : Unique { x : ι → F // MvPolynomial.eval x P = 0 } :=
    { default := ⟨0, by rw [heval]; simp⟩
      uniq := fun x => Subtype.ext (ha x (by simpa only [heval] using x.property)) }
  rw [Fintype.card_unique] at hdiv
  exact hp.ne_one (Nat.dvd_one.mp hdiv)

lemma almostEssential_fractionRing_mvPolynomial (F : Type) [Field F] [Infinite F]
    (a : Fin 9 → F) (ha_ne : ∀ j, a j ≠ 0)
    (hae : ∀ e : Fin 3 → CliffordAlgebra.even (QuadraticMap.weightedSumSquares F a),
      (∀ i, e i * e i = e i) → (∀ i j, i ≠ j → e i * e j = 0) → ∃ i, e i = 0) :
    let E := FractionRing (MvPolynomial (Fin 9) F)
    ∀ e : Fin 3 → CliffordAlgebra.even
        (QuadraticMap.weightedSumSquares E (fun j => algebraMap F E (a j))),
      (∀ i, e i * e i = e i) → (∀ i j, i ≠ j → e i * e j = 0) → ∃ i, e i = 0 := by
  intro E e hidem horth
  by_contra hnz
  push Not at hnz
  have haE_last : algebraMap F E (a (Fin.last 8)) ≠ 0 :=
    (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr (ha_ne (Fin.last 8))
  let t : Fin 8 → F := fun i => -(a (Fin.last 8))⁻¹ * a i.castSucc
  have htE : (fun i : Fin 8 => -(algebraMap F E (a (Fin.last 8)))⁻¹ * algebraMap F E (a i.castSucc)) =
      fun i => algebraMap F E (t i) := by
    funext i
    simp [t, map_mul, map_neg, map_inv₀]
    ring
  let eF := evenEquivExplicit a (ha_ne (Fin.last 8))
  let eE := evenEquivExplicit (fun j => algebraMap F E (a j)) haE_last
  let f : Fin 3 → CliffordAlg E 8 (fun i => algebraMap F E (t i)) := fun i =>
    ⟨(eE (e i)).val⟩
  have hf_idem : ∀ i, f i * f i = f i := fun i => by
    apply CliffordAlg.ext; intro U
    have h1 := congrArg (fun z => z.val U) (by rw [← map_mul, hidem i] : eE (e i) * eE (e i) = eE (e i))
    simpa only [CliffordAlg.mul_val, f, htE] using h1
  have hf_orth : ∀ i k, i ≠ k → f i * f k = 0 := fun i k hik => by
    apply CliffordAlg.ext; intro U
    have h1 := congrArg (fun z => z.val U) (by rw [← map_mul, horth i k hik, map_zero] : eE (e i) * eE (e k) = 0)
    simpa only [CliffordAlg.mul_val, CliffordAlg.zero_val, f, htE] using h1
  have hf_nz : ∀ i, ∃ S : Finset (Fin 8), (f i).val S ≠ 0 := fun i => by
    by_contra! hall
    apply hnz i
    apply eE.injective
    rw [map_zero]
    exact CliffordAlg.ext hall
  choose Si hSi using hf_nz
  obtain ⟨A, _, _, j, ev, y, hj_inj, hj_eq, hev_nz⟩ :=
    exists_specialization (K := F) (J := Fin 9) (fun p : Fin 3 × Finset (Fin 8) => (f p.1).val p.2)
  let tA : Fin 8 → A := fun k => algebraMap F A (t k)
  let g : Fin 3 → CliffordAlg A 8 tA := fun i => ⟨fun U => y (i, U)⟩
  have hj_t : (fun k => j.toRingHom (tA k)) = fun k => algebraMap F E (t k) := by
    funext k; exact j.commutes (t k)
  have hev_t : (fun k => ev.toRingHom (tA k)) = t := by
    funext k; exact ev.commutes (t k)
  have hj_g : ∀ i U, (CliffordAlg.map (t := tA) j.toRingHom (g i)).val U = (f i).val U :=
    fun i U => hj_eq (i, U)
  have hg_idem : ∀ i, g i * g i = g i := fun i => by
    apply CliffordAlg.map_injective (t := tA) hj_inj
    rw [map_mul]
    apply CliffordAlg.ext; intro U
    have h1 := congrArg (fun z => z.val U) (hf_idem i)
    simp only [CliffordAlg.mul_val, hj_g, hj_t] at h1 ⊢
    exact h1
  have hg_orth : ∀ i k, i ≠ k → g i * g k = 0 := fun i k hik => by
    apply CliffordAlg.map_injective (t := tA) hj_inj
    rw [map_mul, map_zero]
    apply CliffordAlg.ext; intro U
    have h1 := congrArg (fun z => z.val U) (hf_orth i k hik)
    simp only [CliffordAlg.mul_val, CliffordAlg.zero_val, hj_g, hj_t] at h1 ⊢
    exact h1
  let h : Fin 3 → CliffordAlg F 8 t := fun i =>
    ⟨fun U => (CliffordAlg.map (t := tA) ev.toRingHom (g i)).val U⟩
  have hh_idem : ∀ i, h i * h i = h i := fun i => by
    apply CliffordAlg.ext; intro U
    have h1 := congrArg (fun z => z.val U)
      (by rw [← map_mul, hg_idem i] :
        CliffordAlg.map (t := tA) ev.toRingHom (g i) *
          CliffordAlg.map (t := tA) ev.toRingHom (g i) =
        CliffordAlg.map (t := tA) ev.toRingHom (g i))
    simpa only [CliffordAlg.mul_val, h, hev_t] using h1
  have hh_orth : ∀ i k, i ≠ k → h i * h k = 0 := fun i k hik => by
    apply CliffordAlg.ext; intro U
    have h1 := congrArg (fun z => z.val U)
      (by rw [← map_mul, hg_orth i k hik, map_zero] :
        CliffordAlg.map (t := tA) ev.toRingHom (g i) *
          CliffordAlg.map (t := tA) ev.toRingHom (g k) = 0)
    simpa only [CliffordAlg.mul_val, CliffordAlg.zero_val, h, hev_t] using h1
  have hh_nz : ∀ i, h i ≠ 0 := fun i h0 => by
    have h1 := congrArg (fun z => z.val (Si i)) h0
    exact hev_nz (i, Si i) (hSi i) h1
  obtain ⟨i, hi⟩ := hae (fun i => eF.symm (h i))
    (fun i => by rw [← map_mul, hh_idem i])
    (fun i k hik => by rw [← map_mul, hh_orth i k hik, map_zero])
  exact hh_nz i (eF.symm.injective (by simpa using hi))

end OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H2_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H2_R1_H3_R1.H1 := by
  intro F _ _ a ha_aniso ha_ae ha_npn
  have ha_ne : ∀ j : Fin 9, a j ≠ 0 := fun j h0 => by
    have h := ha_aniso (Pi.single j 1) (by
      rw [Finset.sum_eq_single j]
      · simp [h0]
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hj; exact absurd (Finset.mem_univ j) hj)
    have h1 := congrFun h j; simp at h1
  have _ : Infinite F := OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H2_R1_H3_R1_H1.infinite_of_anisotropic
    (by simp) a ha_aniso
  refine ⟨?_, ?_, ?_⟩
  · exact OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H2_R1_H3_R1.anisotropic_fractionRing_mvPolynomial
      9 a ha_aniso
  · exact OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H2_R1_H3_R1_H1.almostEssential_fractionRing_mvPolynomial
      F a ha_ne ha_ae
  · exact OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H2_R1_H3_R1.noPfisterNeighbor_fractionRing_mvPolynomial
      (J := Fin 9) a ha_npn
