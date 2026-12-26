import OMAReductions.R_quadratic_two_way_capacity_additive_gaussian_noise_R2
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace OMA_QuadH3

open scoped BigOperators Matrix ComplexConjugate
open Matrix Finset

/-! ### Part 1: Symplectic Pauli group, transvections, and random Clifford hashing -/

abbrev Vec (m : ℕ) := Fin m → ZMod 2
abbrev PVec (m : ℕ) := Vec m × Vec m

lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl
lemma zmod2_add_self (c : ZMod 2) : c + c = 0 := by fin_cases c <;> decide
lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

def vdot {m : ℕ} (a b : Vec m) : ZMod 2 := ∑ i : Fin m, a i * b i

lemma vdot_comm {m : ℕ} (a b : Vec m) : vdot a b = vdot b a := by
  unfold vdot; refine Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma vdot_add_left {m : ℕ} (a b c : Vec m) : vdot (a + b) c = vdot a c + vdot b c := by
  unfold vdot; simp [add_mul, Finset.sum_add_distrib]

lemma vdot_add_right {m : ℕ} (a b c : Vec m) : vdot a (b + c) = vdot a b + vdot a c := by
  rw [vdot_comm, vdot_add_left, vdot_comm b, vdot_comm c]

lemma vdot_zero_left {m : ℕ} (b : Vec m) : vdot 0 b = 0 := by simp [vdot]
lemma vdot_zero_right {m : ℕ} (a : Vec m) : vdot a 0 = 0 := by simp [vdot]

def symp {m : ℕ} (u v : PVec m) : ZMod 2 := vdot u.1 v.2 + vdot u.2 v.1

lemma vec_add_self {m : ℕ} (v : Vec m) : v + v = 0 := by ext i; exact zmod2_add_self (v i)
lemma pvec_add_self {m : ℕ} (v : PVec m) : v + v = 0 := Prod.ext (vec_add_self v.1) (vec_add_self v.2)
lemma vec_eq_of_add_eq_zero {m : ℕ} {a b : Vec m} (h : a + b = 0) : a = b := by
  ext i; exact zmod2_eq_of_add_eq_zero (congrFun h i)
lemma pvec_eq_of_add_eq_zero {m : ℕ} {a b : PVec m} (h : a + b = 0) : a = b :=
  Prod.ext (vec_eq_of_add_eq_zero (congrArg Prod.fst h)) (vec_eq_of_add_eq_zero (congrArg Prod.snd h))

lemma symp_self {m : ℕ} (u : PVec m) : symp u u = 0 := by
  unfold symp; rw [vdot_comm u.2 u.1]; exact zmod2_add_self _

lemma symp_comm {m : ℕ} (u v : PVec m) : symp u v = symp v u := by
  unfold symp; rw [add_comm, vdot_comm u.1 v.2, vdot_comm u.2 v.1]

lemma symp_add_left {m : ℕ} (u v w : PVec m) : symp (u + v) w = symp u w + symp v w := by
  unfold symp; simp only [Prod.fst_add, Prod.snd_add, vdot_add_left]; ring

lemma symp_add_right {m : ℕ} (u v w : PVec m) : symp u (v + w) = symp u v + symp u w := by
  rw [symp_comm, symp_add_left, symp_comm v, symp_comm w]

lemma symp_nondeg {m : ℕ} {v : PVec m} (hv : v ≠ 0) : ∃ w : PVec m, symp v w = 1 := by
  by_cases h1 : v.1 ≠ 0
  · obtain ⟨i, hi⟩ : ∃ i : Fin m, v.1 i ≠ 0 := by
      by_contra h; push Not at h; exact h1 (funext h)
    refine ⟨(0, Pi.single i 1), ?_⟩
    unfold symp vdot
    simp only [Pi.zero_apply, mul_zero, sum_const_zero, add_zero, Pi.single_apply, mul_ite, mul_one,
      sum_ite_eq', mem_univ, ite_true]
    exact (zmod2_cases (v.1 i)).resolve_left hi
  · push Not at h1
    have h2 : v.2 ≠ 0 := fun h => hv (Prod.ext h1 h)
    obtain ⟨i, hi⟩ : ∃ i : Fin m, v.2 i ≠ 0 := by
      by_contra h; push Not at h; exact h2 (funext h)
    refine ⟨(Pi.single i 1, 0), ?_⟩
    unfold symp vdot
    simp only [Pi.zero_apply, mul_zero, sum_const_zero, zero_add, Pi.single_apply, mul_ite, mul_one,
      sum_ite_eq', mem_univ, ite_true]
    exact (zmod2_cases (v.2 i)).resolve_left hi

lemma symp_common_one {m : ℕ} {u v : PVec m} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ w : PVec m, symp u w = 1 ∧ symp v w = 1 := by
  obtain ⟨wu, hwu⟩ := symp_nondeg hu
  by_cases hvwu : symp v wu = 1
  · exact ⟨wu, hwu, hvwu⟩
  · obtain ⟨wv, hwv⟩ := symp_nondeg hv
    by_cases huwv : symp u wv = 1
    · exact ⟨wv, huwv, hwv⟩
    · refine ⟨wu + wv, ?_, ?_⟩
      · rw [symp_add_right, hwu, (zmod2_cases (symp u wv)).resolve_right huwv, add_zero]
      · rw [symp_add_right, hwv, (zmod2_cases (symp v wu)).resolve_right hvwu, zero_add]

def sgn (c : ZMod 2) : ℂ := if c = 0 then 1 else -1

@[simp] lemma sgn_zero : sgn 0 = 1 := rfl
@[simp] lemma sgn_one : sgn 1 = -1 := by
  unfold sgn
  rw [if_neg (by decide : (1 : ZMod 2) ≠ 0)]

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sgn, zmod2_add_self]

@[simp] lemma sgn_conj (c : ZMod 2) : star (sgn c) = sgn c := by
  rcases zmod2_cases c with rfl | rfl <;> simp [sgn]

lemma sgn_mul_self (c : ZMod 2) : sgn c * sgn c = 1 := by
  rcases zmod2_cases c with rfl | rfl <;> simp [sgn]

lemma norm_sgn (c : ZMod 2) : ‖sgn c‖ = 1 := by
  rcases zmod2_cases c with rfl | rfl <;> simp [sgn]

lemma sum_sgn_vdot {m : ℕ} (b : Vec m) :
    ∑ a : Vec m, sgn (vdot a b) = if b = 0 then ((2 ^ m : ℕ) : ℂ) else 0 := by
  by_cases hb : b = 0
  · subst hb
    simp [vdot_zero_right]
  · rw [if_neg hb]
    obtain ⟨i, hi⟩ : ∃ i : Fin m, b i ≠ 0 := by
      by_contra h; push Not at h; exact hb (funext h)
    have hbi : b i = 1 := (zmod2_cases (b i)).resolve_left hi
    let e : Vec m ≃ Vec m := Equiv.addRight (Pi.single i 1)
    have hshift : ∑ a : Vec m, sgn (vdot a b) = -∑ a : Vec m, sgn (vdot a b) := by
      conv_lhs => rw [← Equiv.sum_comp e]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      change sgn (vdot (a + Pi.single i 1) b) = -sgn (vdot a b)
      rw [vdot_add_left, sgn_add]
      have h1 : vdot (Pi.single i 1) b = 1 := by
        unfold vdot
        simp [Pi.single_apply, hbi]
      rw [h1, sgn_one, mul_neg_one]
    have h2 : (2 : ℂ) * ∑ a : Vec m, sgn (vdot a b) = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

def pauliExp {m : ℕ} (w : PVec m) : ℕ := ∑ i : Fin m, (w.1 i).val * (w.2 i).val

lemma neg_one_pow_pauliExp {m : ℕ} (w : PVec m) :
    (-1 : ℂ) ^ pauliExp w = sgn (vdot w.1 w.2) := by
  unfold pauliExp vdot
  induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, pow_add, ih, sgn_add]
    congr 1
    rcases zmod2_cases (w.1 a) with h1 | h1 <;> rcases zmod2_cases (w.2 a) with h2 | h2 <;>
      simp [h1, h2, sgn, ZMod.val_one]

noncomputable def pauli {m : ℕ} (w : PVec m) : Matrix (Vec m) (Vec m) ℂ :=
  fun i j => if i = j + w.1 then Complex.I ^ pauliExp w * sgn (vdot w.2 j) else 0

lemma pauli_zero {m : ℕ} : pauli (0 : PVec m) = 1 := by
  ext i j
  simp [pauli, pauliExp, vdot_zero_left, Matrix.one_apply]

lemma pauli_conjTranspose {m : ℕ} (w : PVec m) : (pauli w)ᴴ = pauli w := by
  ext i j
  simp only [conjTranspose_apply, pauli]
  have hij : (j = i + w.1) ↔ (i = j + w.1) := by
    constructor <;> intro h <;> rw [h, add_assoc, vec_add_self, add_zero]
  by_cases h : i = j + w.1
  · rw [if_pos (hij.mpr h), if_pos h]
    rw [star_mul', sgn_conj, star_pow, Complex.star_def, Complex.conj_I]
    rw [show (-Complex.I) = (-1 : ℂ) * Complex.I by ring, mul_pow, neg_one_pow_pauliExp]
    rw [h, vdot_add_right, sgn_add, vdot_comm w.2 w.1]
    have hsq : sgn (vdot w.1 w.2) * sgn (vdot w.1 w.2) = 1 := sgn_mul_self _
    calc
      sgn (vdot w.1 w.2) * Complex.I ^ pauliExp w * (sgn (vdot w.2 j) * sgn (vdot w.1 w.2))
          = Complex.I ^ pauliExp w * sgn (vdot w.2 j) * (sgn (vdot w.1 w.2) * sgn (vdot w.1 w.2)) := by ring
      _ = Complex.I ^ pauliExp w * sgn (vdot w.2 j) := by rw [hsq, mul_one]
  · rw [if_neg (mt hij.mp h), if_neg h, star_zero]

lemma pauli_mul_exists {m : ℕ} (u v : PVec m) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ pauli u * pauli v = c • pauli (u + v) := by
  let c : ℂ := Complex.I ^ pauliExp u * Complex.I ^ pauliExp v *
    sgn (vdot u.2 v.1) * (Complex.I ^ pauliExp (u + v))⁻¹
  have hc_norm : ‖c‖ = 1 := by simp [c, norm_sgn]
  refine ⟨c, hc_norm, ?_⟩
  ext i k
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, pauli]
  have hsum : (∑ j : Vec m,
      (if i = j + u.1 then Complex.I ^ pauliExp u * sgn (vdot u.2 j) else 0) *
      (if j = k + v.1 then Complex.I ^ pauliExp v * sgn (vdot v.2 k) else 0)) =
      if i = k + (u.1 + v.1) then
        Complex.I ^ pauliExp u * sgn (vdot u.2 (k + v.1)) *
          (Complex.I ^ pauliExp v * sgn (vdot v.2 k))
      else 0 := by
    rw [Finset.sum_eq_single (k + v.1)]
    · simp only [ite_true]
      by_cases h : i = k + v.1 + u.1
      · have h' : i = k + (u.1 + v.1) := by rw [h, add_assoc, add_comm v.1 u.1]
        rw [if_pos h, if_pos h']
      · have h' : i ≠ k + (u.1 + v.1) := fun he => h (by rw [he, add_assoc, add_comm v.1 u.1])
        rw [if_neg h, if_neg h', zero_mul]
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (mem_univ _) h
  rw [hsum]
  by_cases h : i = k + (u.1 + v.1)
  · simp only [Prod.fst_add, Prod.snd_add, if_pos h]
    rw [vdot_add_right, vdot_add_left, sgn_add, sgn_add]
    have hI : Complex.I ^ pauliExp (u + v) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    dsimp [c]
    field_simp [hI]
  · simp only [Prod.fst_add, Prod.snd_add, if_neg h, mul_zero]

lemma pauli_mul_self {m : ℕ} (w : PVec m) : pauli w * pauli w = 1 := by
  ext i k
  simp only [Matrix.mul_apply, pauli, Matrix.one_apply]
  rw [Finset.sum_eq_single (k + w.1)]
  · have he : (i = k + w.1 + w.1) ↔ (i = k) := by rw [add_assoc, vec_add_self, add_zero]
    by_cases h : i = k
    · subst h
      rw [if_pos (he.mpr rfl), if_pos rfl, if_pos rfl]
      rw [vdot_add_right, sgn_add]
      have h1 : Complex.I ^ pauliExp w * Complex.I ^ pauliExp w = (-1 : ℂ) ^ pauliExp w := by
        rw [← mul_pow, Complex.I_mul_I]
      calc
        Complex.I ^ pauliExp w * (sgn (vdot w.2 i) * sgn (vdot w.2 w.1)) *
            (Complex.I ^ pauliExp w * sgn (vdot w.2 i))
            = (Complex.I ^ pauliExp w * Complex.I ^ pauliExp w) *
                (sgn (vdot w.2 i) * sgn (vdot w.2 i)) * sgn (vdot w.2 w.1) := by ring
        _ = (-1 : ℂ) ^ pauliExp w * 1 * sgn (vdot w.1 w.2) := by
              rw [h1, sgn_mul_self, vdot_comm w.2 w.1]
        _ = sgn (vdot w.1 w.2) * sgn (vdot w.1 w.2) := by rw [mul_one, neg_one_pow_pauliExp]
        _ = 1 := sgn_mul_self _
    · rw [if_neg (mt he.mp h), if_neg h, zero_mul]
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (mem_univ _) h

lemma pauli_comm {m : ℕ} (u v : PVec m) :
    pauli u * pauli v = sgn (symp u v) • (pauli v * pauli u) := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, pauli]
  rw [Finset.sum_eq_single (k + v.1)]
  · rw [Finset.sum_eq_single (k + u.1)]
    · simp only [ite_true]
      have h1 : (i = k + v.1 + u.1) ↔ (i = k + u.1 + v.1) := by
        rw [add_assoc, add_assoc, add_comm v.1 u.1]
      by_cases h : i = k + v.1 + u.1
      · rw [if_pos h, if_pos (h1.mp h)]
        rw [vdot_add_right u.2 k v.1, vdot_add_right v.2 k u.1, sgn_add, sgn_add]
        unfold symp
        rw [sgn_add, vdot_comm u.1 v.2]
        have hsq : sgn (vdot v.2 u.1) * sgn (vdot v.2 u.1) = 1 := sgn_mul_self _
        calc
          Complex.I ^ pauliExp u * (sgn (vdot u.2 k) * sgn (vdot u.2 v.1)) *
              (Complex.I ^ pauliExp v * sgn (vdot v.2 k))
              = sgn (vdot u.2 v.1) * (sgn (vdot v.2 u.1) * sgn (vdot v.2 u.1)) *
                (Complex.I ^ pauliExp v * sgn (vdot v.2 k) *
                  (Complex.I ^ pauliExp u * sgn (vdot u.2 k))) := by rw [hsq]; ring
          _ = sgn (vdot v.2 u.1) * sgn (vdot u.2 v.1) *
                (Complex.I ^ pauliExp v * (sgn (vdot v.2 k) * sgn (vdot v.2 u.1)) *
                  (Complex.I ^ pauliExp u * sgn (vdot u.2 k))) := by ring
      · rw [if_neg h, if_neg (mt h1.mpr h), zero_mul, zero_mul, mul_zero]
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (mem_univ _) h
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (mem_univ _) h

lemma trace_pauli {m : ℕ} (w : PVec m) :
    (pauli w).trace = if w = 0 then ((2 ^ m : ℕ) : ℂ) else 0 := by
  by_cases hw : w = 0
  · subst hw
    rw [pauli_zero, if_pos rfl, Matrix.trace_one]
    simp
  · rw [if_neg hw]
    unfold Matrix.trace Matrix.diag pauli
    by_cases h1 : w.1 = 0
    · have h2 : w.2 ≠ 0 := fun h => hw (Prod.ext h1 h)
      simp only [h1, add_zero, ite_true]
      rw [← Finset.mul_sum]
      have hcomm : ∑ i : Vec m, sgn (vdot w.2 i) = ∑ i : Vec m, sgn (vdot i w.2) :=
        Finset.sum_congr rfl fun i _ => by rw [vdot_comm]
      rw [hcomm, sum_sgn_vdot w.2, if_neg h2, mul_zero]
    · refine Finset.sum_eq_zero fun i _ => ?_
      have hne : i ≠ i + w.1 := fun h => h1 (by
        have := congrArg (fun x => i + x) h
        simp only [← add_assoc, vec_add_self, zero_add] at this
        exact this.symm)
      exact if_neg hne

lemma inner_pauli {m : ℕ} (u v : PVec m) :
    ∑ i : Vec m, ∑ j : Vec m, star (pauli u i j) * pauli v i j =
      if u = v then ((2 ^ m : ℕ) : ℂ) else 0 := by
  have htr : ∑ i : Vec m, ∑ j : Vec m, star (pauli u i j) * pauli v i j =
      ((pauli u)ᴴ * pauli v).trace := by
    unfold Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply, conjTranspose_apply]
    rw [Finset.sum_comm]
  rw [htr, pauli_conjTranspose]
  by_cases huv : u = v
  · subst huv
    rw [pauli_mul_self, if_pos rfl, Matrix.trace_one]
    simp
  · rw [if_neg huv]
    obtain ⟨c, _, hc⟩ := pauli_mul_exists u v
    rw [hc, Matrix.trace_smul, trace_pauli]
    have hne : u + v ≠ 0 := fun h => huv (pvec_eq_of_add_eq_zero h)
    rw [if_neg hne, smul_zero]

noncomputable def transvectionMat {m : ℕ} (w : PVec m) : Matrix (Vec m) (Vec m) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (1 + Complex.I • pauli w)

lemma transvectionMat_unitary {m : ℕ} (w : PVec m) :
    (transvectionMat w)ᴴ * transvectionMat w = 1 := by
  unfold transvectionMat
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [conjTranspose_add, conjTranspose_one, conjTranspose_smul, pauli_conjTranspose]
  rw [Complex.star_def, Complex.conj_I]
  have hsq : (starRingEnd ℂ) ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv]
    congr 1
    exact_mod_cast (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  rw [hsq]
  have hmul : (1 + (-Complex.I) • pauli w) * (1 + Complex.I • pauli w) =
      (2 : ℂ) • (1 : Matrix (Vec m) (Vec m) ℂ) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      pauli_mul_self]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    ring_nf
    simp [Complex.I_sq]
    split_ifs <;> ring
  rw [hmul, smul_smul]
  norm_num

def transvectionLin {m : ℕ} (w : PVec m) : PVec m ≃ₗ[ZMod 2] PVec m where
  toFun v := v + symp v w • w
  map_add' u v := by
    rw [symp_add_left, add_smul]; abel
  map_smul' c v := by
    rcases zmod2_cases c with rfl | rfl <;> simp [symp, vdot_zero_left]
  invFun v := v + symp v w • w
  left_inv v := by
    dsimp only
    rw [symp_add_left]
    rcases zmod2_cases (symp v w) with h | h
    · rw [h, zero_smul, add_zero, show symp 0 w = 0 by simp [symp, vdot_zero_left], add_zero, zero_smul, add_zero]
    · rw [h, one_smul, symp_self, add_zero, one_smul, add_assoc, pvec_add_self, add_zero]
  right_inv v := by
    dsimp only
    rw [symp_add_left]
    rcases zmod2_cases (symp v w) with h | h
    · rw [h, zero_smul, add_zero, show symp 0 w = 0 by simp [symp, vdot_zero_left], add_zero, zero_smul, add_zero]
    · rw [h, one_smul, symp_self, add_zero, one_smul, add_assoc, pvec_add_self, add_zero]

lemma transvectionMat_implements {m : ℕ} (w v : PVec m) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      transvectionMat w * pauli v * (transvectionMat w)ᴴ = c • pauli (transvectionLin w v) := by
  by_cases hs : symp v w = 0
  · refine ⟨1, by simp, ?_⟩
    simp only [transvectionLin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hs,
      zero_smul, add_zero, one_smul]
    have hcomm : pauli w * pauli v = pauli v * pauli w := by
      rw [pauli_comm, symp_comm, hs, sgn_zero, one_smul]
    have hcommT : transvectionMat w * pauli v = pauli v * transvectionMat w := by
      unfold transvectionMat
      rw [Matrix.smul_mul, Matrix.mul_smul]
      congr 1
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, hcomm]
    rw [hcommT, Matrix.mul_assoc, mul_eq_one_comm.mp (transvectionMat_unitary w), Matrix.mul_one]
  · have hs1 : symp v w = 1 := (zmod2_cases (symp v w)).resolve_left hs
    obtain ⟨c0, hc0, hprod⟩ := pauli_mul_exists w v
    refine ⟨Complex.I * c0, by simp [hc0], ?_⟩
    simp only [transvectionLin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hs1,
      one_smul]
    have hanti : pauli v * pauli w = -(pauli w * pauli v) := by
      rw [pauli_comm, hs1, sgn_one, neg_one_smul]
    unfold transvectionMat
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      conjTranspose_add, conjTranspose_one, conjTranspose_smul, pauli_conjTranspose,
      Complex.star_def, Complex.conj_I]
    have hsq : (starRingEnd ℂ) ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [map_inv₀, Complex.conj_ofReal, ← mul_inv]
      congr 1
      exact_mod_cast (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2))
    rw [hsq]
    have hmid : (1 + Complex.I • pauli w) * pauli v * (1 + (-Complex.I) • pauli w) =
        (2 * Complex.I) • (pauli w * pauli v) := by
      calc
        (1 + Complex.I • pauli w) * pauli v * (1 + (-Complex.I) • pauli w)
            = (1 + Complex.I • pauli w) * (pauli v * (1 + (-Complex.I) • pauli w)) := by
              rw [Matrix.mul_assoc]
        _ = (1 + Complex.I • pauli w) * (pauli v + (-Complex.I) • (pauli v * pauli w)) := by
              rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
        _ = (1 + Complex.I • pauli w) * (pauli v + Complex.I • (pauli w * pauli v)) := by
              rw [hanti]; simp [smul_neg]
        _ = (1 + Complex.I • pauli w) * ((1 + Complex.I • pauli w) * pauli v) := by
              congr 1; rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
        _ = ((1 + Complex.I • pauli w) * (1 + Complex.I • pauli w)) * pauli v := by
              rw [← Matrix.mul_assoc]
        _ = ((2 * Complex.I) • pauli w) * pauli v := by
              congr 1
              rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
              simp only [Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
                pauli_mul_self]
              ext i j
              simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
              ring_nf
              simp [Complex.I_sq]
        _ = (2 * Complex.I) • (pauli w * pauli v) := Matrix.smul_mul _ _ _
    rw [hmid, hprod, smul_smul, smul_smul, add_comm w v]
    congr 1
    ring

def Implements {m : ℕ} (U : Matrix (Vec m) (Vec m) ℂ) (L : PVec m ≃ₗ[ZMod 2] PVec m) : Prop :=
  Uᴴ * U = 1 ∧ ∀ v : PVec m, ∃ c : ℂ, ‖c‖ = 1 ∧ U * pauli v * Uᴴ = c • pauli (L v)

def cliffordSubgroup (m : ℕ) : Subgroup (PVec m ≃ₗ[ZMod 2] PVec m) where
  carrier := {L | ∃ U : Matrix (Vec m) (Vec m) ℂ, Implements U L}
  one_mem' := ⟨1, by simp, fun v => ⟨1, by simp, by simp⟩⟩
  mul_mem' := by
    rintro L1 L2 ⟨U1, hu1, hi1⟩ ⟨U2, hu2, hi2⟩
    refine ⟨U1 * U2, ?_, ?_⟩
    · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U1ᴴ, hu1, Matrix.one_mul, hu2]
    · intro v
      obtain ⟨c2, hc2, h2⟩ := hi2 v
      obtain ⟨c1, hc1, h1⟩ := hi1 (L2 v)
      refine ⟨c2 * c1, by simp [hc1, hc2], ?_⟩
      calc
        U1 * U2 * pauli v * (U1 * U2)ᴴ
            = U1 * (U2 * pauli v * U2ᴴ) * U1ᴴ := by
                rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = U1 * (c2 • pauli (L2 v)) * U1ᴴ := by rw [h2]
        _ = c2 • (U1 * pauli (L2 v) * U1ᴴ) := by rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = (c2 * c1) • pauli ((L1 * L2) v) := by rw [h1, smul_smul]; rfl
  inv_mem' := by
    rintro L ⟨U, hu, hi⟩
    refine ⟨Uᴴ, ?_, ?_⟩
    · rw [conjTranspose_conjTranspose]
      exact mul_eq_one_comm.mp hu
    · intro v
      obtain ⟨c, hc, h⟩ := hi (L.symm v)
      have hc0 : c ≠ 0 := by intro h0; rw [h0, norm_zero] at hc; norm_num at hc
      refine ⟨c⁻¹, by simp [hc], ?_⟩
      rw [conjTranspose_conjTranspose]
      have h' : U * pauli (L.symm v) * Uᴴ = c • pauli v := by simpa using h
      calc
        Uᴴ * pauli v * U = c⁻¹ • (Uᴴ * (c • pauli v) * U) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc0, one_smul]
        _ = c⁻¹ • (Uᴴ * (U * pauli (L.symm v) * Uᴴ) * U) := by rw [← h']
        _ = c⁻¹ • ((Uᴴ * U) * pauli (L.symm v) * (Uᴴ * U)) := by simp only [Matrix.mul_assoc]
        _ = c⁻¹ • pauli (L.symm v) := by rw [hu, Matrix.one_mul, Matrix.mul_one]

lemma transvection_mem_clifford {m : ℕ} (w : PVec m) :
    transvectionLin w ∈ cliffordSubgroup m :=
  ⟨transvectionMat w, transvectionMat_unitary w, transvectionMat_implements w⟩

lemma clifford_transitive {m : ℕ} {u v : PVec m} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ L ∈ cliffordSubgroup m, L u = v := by
  by_cases huv : u = v
  · subst huv; exact ⟨1, (cliffordSubgroup m).one_mem, rfl⟩
  · by_cases hs : symp u v = 1
    · refine ⟨transvectionLin (u + v), transvection_mem_clifford (u + v), ?_⟩
      change u + symp u (u + v) • (u + v) = v
      rw [symp_add_right, symp_self, zero_add, hs, one_smul]
      rw [← add_assoc, pvec_add_self, zero_add]
    · obtain ⟨w, huw, hvw⟩ := symp_common_one hu hv
      refine ⟨transvectionLin (w + v) * transvectionLin (u + w),
        (cliffordSubgroup m).mul_mem (transvection_mem_clifford _) (transvection_mem_clifford _), ?_⟩
      change transvectionLin (w + v) (transvectionLin (u + w) u) = v
      have h1 : transvectionLin (u + w) u = w := by
        change u + symp u (u + w) • (u + w) = w
        rw [symp_add_right, symp_self, zero_add, huw, one_smul, ← add_assoc, pvec_add_self, zero_add]
      rw [h1]
      change w + symp w (w + v) • (w + v) = v
      rw [symp_add_right, symp_self, zero_add, symp_comm w v, hvw, one_smul, ← add_assoc,
        pvec_add_self, zero_add]

instance instFinitePVecEquiv (m : ℕ) : Finite (PVec m ≃ₗ[ZMod 2] PVec m) :=
  Finite.of_injective (fun L : PVec m ≃ₗ[ZMod 2] PVec m => (L : PVec m → PVec m))
    (fun _ _ h => LinearEquiv.ext (congrFun h))

lemma clifford_hit_subspace_card {m : ℕ} (P : PVec m → Prop) [DecidablePred P]
    (hP0 : P 0) {v : PVec m} (hv : v ≠ 0) :
    let G := cliffordSubgroup m
    let _ : Fintype G := Fintype.ofFinite G
    (Finset.univ.filter fun L : G => P (L.val v)).card * (2 ^ (2 * m) - 1) =
      Fintype.card G * ((Finset.univ.filter P).card - 1) := by
  classical
  let G := cliffordSubgroup m
  let _ : Fintype G := Fintype.ofFinite G
  let NZ : Finset (PVec m) := Finset.univ.erase 0
  have hNZ_card : NZ.card = 2 ^ (2 * m) - 1 := by
    rw [Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ]
    simp [PVec, Vec, two_mul, pow_add]
  have horb : ∀ u ∈ NZ, (Finset.univ.filter fun L : G => L.val v = u).card =
      (Finset.univ.filter fun L : G => L.val v = v).card := by
    intro u hu
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    obtain ⟨M, hM, hMv⟩ := clifford_transitive hv hu0
    let mG : G := ⟨M, hM⟩
    refine Finset.card_bij (fun L _ => mG⁻¹ * L) ?_ ?_ ?_
    · intro L hL
      simp only [Finset.mem_filter, mem_univ, true_and] at hL ⊢
      change (mG⁻¹).val (L.val v) = v
      rw [hL, ← hMv]
      exact (mG.val).symm_apply_apply v
    · intro L1 _ L2 _ heq; exact mul_left_cancel heq
    · intro L hL
      refine ⟨mG * L, ?_, by simp⟩
      simp only [Finset.mem_filter, mem_univ, true_and] at hL ⊢
      change mG.val (L.val v) = u
      rw [hL, hMv]
  have htot : Fintype.card G =
      NZ.card * (Finset.univ.filter fun L : G => L.val v = v).card := by
    have hpart : (Finset.univ : Finset G).card =
        ∑ u ∈ NZ, (Finset.univ.filter fun L : G => L.val v = u).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext L
        simp only [mem_univ, mem_biUnion, Finset.mem_filter, true_and, true_iff]
        refine ⟨L.val v, ?_, rfl⟩
        exact Finset.mem_erase.mpr ⟨fun h0 => hv (L.val.injective (h0.trans L.val.map_zero.symm)),
          mem_univ _⟩
      · intro u _ w _ huw
        exact Finset.disjoint_left.mpr fun L h1 h2 =>
          huw ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← Finset.card_univ, hpart]
    rw [Finset.sum_congr rfl horb, Finset.sum_const, smul_eq_mul]
  let KNZ : Finset (PVec m) := (Finset.univ.filter P).erase 0
  have hKNZ_sub : KNZ ⊆ NZ := fun u hu =>
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1, mem_univ _⟩
  have hKNZ_card : KNZ.card = (Finset.univ.filter P).card - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨mem_univ 0, hP0⟩)]
  have hhit : (Finset.univ.filter fun L : G => P (L.val v)).card =
      KNZ.card * (Finset.univ.filter fun L : G => L.val v = v).card := by
    have hpart : (Finset.univ.filter fun L : G => P (L.val v)).card =
        ∑ u ∈ KNZ, (Finset.univ.filter fun L : G => L.val v = u).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext L
        simp only [mem_biUnion, Finset.mem_filter, mem_univ, true_and]
        constructor
        · intro hPL
          exact ⟨L.val v, Finset.mem_erase.mpr
            ⟨fun h0 => hv (L.val.injective (h0.trans L.val.map_zero.symm)),
             Finset.mem_filter.mpr ⟨mem_univ _, hPL⟩⟩, rfl⟩
        · rintro ⟨u, hu, rfl⟩
          exact (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
      · intro u _ w _ huw
        exact Finset.disjoint_left.mpr fun L h1 h2 =>
          huw ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart]
    rw [Finset.sum_congr rfl (fun u hu => horb u (hKNZ_sub hu)), Finset.sum_const, smul_eq_mul]
  dsimp only
  rw [hhit, ← hNZ_card, htot, ← hKNZ_card]
  ring


/-! ### Part 2: L2 norm, Instrument isometry, channel preservation, and Bell basis -/

open OMA.S_quadratic_two_way_capacity_additive_gaussian_noise

private lemma star_mul_self_re (c : ℂ) : (star c * c).re = ‖c‖ ^ 2 := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma mul_star_self_eq (c : ℂ) : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]

private lemma star_mul_self_eq (c : ℂ) : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]

noncomputable def normSq (ψ : Amplitude) : ℝ := ∑' z : ℕ × ℕ, ‖ψ z.1 z.2‖ ^ 2

def L2 (ψ : Amplitude) : Prop := Summable (fun z : ℕ × ℕ => ‖ψ z.1 z.2‖ ^ 2)

lemma L2_col {ψ : Amplitude} (hψ : L2 ψ) (b : ℕ) : Summable (fun i : ℕ => ‖ψ i b‖ ^ 2) :=
  Summable.comp_injective hψ (i := fun i : ℕ => (i, b)) (fun _ _ h => congrArg Prod.fst h)

lemma L2_row {ψ : Amplitude} (hψ : L2 ψ) (a : ℕ) : Summable (fun j : ℕ => ‖ψ a j‖ ^ 2) :=
  Summable.comp_injective hψ (i := fun j : ℕ => (a, j)) (fun _ _ h => congrArg Prod.snd h)

lemma normSq_eq_tsum_col {ψ : Amplitude} (hψ : L2 ψ) :
    normSq ψ = ∑' b : ℕ, ∑' i : ℕ, ‖ψ i b‖ ^ 2 := by
  unfold normSq
  have hswap : Summable (fun p : ℕ × ℕ => ‖ψ p.2 p.1‖ ^ 2) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hψ
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq (fun z : ℕ × ℕ => ‖ψ z.1 z.2‖ ^ 2)]
  exact hswap.tsum_prod' (fun b => L2_col hψ b)

lemma normSq_nonneg (ψ : Amplitude) : 0 ≤ normSq ψ :=
  tsum_nonneg (fun _ => sq_nonneg _)

lemma L2_initial : L2 initial := by
  refine summable_of_ne_finset_zero (s := {(0, 0)}) fun z hz => ?_
  have hne : ¬ (z.1 = 0 ∧ z.2 = 0) := fun h => hz (by simp [Prod.ext_iff, h])
  simp [initial, hne]

lemma normSq_initial : normSq initial = 1 := by
  unfold normSq
  rw [tsum_eq_single (0, 0)]
  · simp [initial]
  · intro z hz
    have hne : ¬ (z.1 = 0 ∧ z.2 = 0) := fun h => hz (Prod.ext h.1 h.2)
    simp [initial, hne]

lemma L2_smul (c : ℂ) {ψ : Amplitude} (hψ : L2 ψ) : L2 (fun a b => c * ψ a b) := by
  have heq : (fun z : ℕ × ℕ => ‖c * ψ z.1 z.2‖ ^ 2) = fun z => ‖c‖ ^ 2 * ‖ψ z.1 z.2‖ ^ 2 := by
    ext z; rw [norm_mul, mul_pow]
  unfold L2; rw [heq]; exact hψ.mul_left (‖c‖ ^ 2)

lemma normSq_smul (c : ℂ) (ψ : Amplitude) :
    normSq (fun a b => c * ψ a b) = ‖c‖ ^ 2 * normSq ψ := by
  unfold normSq
  have heq : (fun z : ℕ × ℕ => ‖c * ψ z.1 z.2‖ ^ 2) = fun z => ‖c‖ ^ 2 * ‖ψ z.1 z.2‖ ^ 2 := by
    ext z; rw [norm_mul, mul_pow]
  rw [heq, tsum_mul_left]

lemma instrument_fin_isometry (K : Instrument) (F : Finset ℕ) (v : ℕ → ℂ) :
    HasSum (fun z : ℕ × ℕ => ‖∑ i ∈ F, K.entry z.1 z.2 i * v i‖ ^ 2)
      (∑ i ∈ F, ‖v i‖ ^ 2) := by
  have h1 : HasSum (fun z : ℕ × ℕ =>
      ∑ i ∈ F, ∑ j ∈ F, star (v i) * v j * (star (K.entry z.1 z.2 i) * K.entry z.1 z.2 j))
      (∑ i ∈ F, ∑ j ∈ F, star (v i) * v j * (if i = j then (1 : ℂ) else 0)) :=
    hasSum_sum fun i _ => hasSum_sum fun j _ => (K.complete i j).mul_left (star (v i) * v j)
  have hre := Complex.hasSum_re h1
  have hlhs : (fun z : ℕ × ℕ =>
      (∑ i ∈ F, ∑ j ∈ F, star (v i) * v j * (star (K.entry z.1 z.2 i) * K.entry z.1 z.2 j)).re) =
      fun z : ℕ × ℕ => ‖∑ i ∈ F, K.entry z.1 z.2 i * v i‖ ^ 2 := by
    ext z
    have heq : (∑ i ∈ F, ∑ j ∈ F, star (v i) * v j * (star (K.entry z.1 z.2 i) * K.entry z.1 z.2 j)) =
        star (∑ i ∈ F, K.entry z.1 z.2 i * v i) * (∑ j ∈ F, K.entry z.1 z.2 j * v j) := by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [star_mul']; ring
    rw [heq, star_mul_self_re]
  have hrhs : (∑ i ∈ F, ∑ j ∈ F, star (v i) * v j * (if i = j then (1 : ℂ) else 0)).re =
      ∑ i ∈ F, ‖v i‖ ^ 2 := by
    have hsum_diag : (∑ i ∈ F, ∑ j ∈ F, star (v i) * v j * (if i = j then (1 : ℂ) else 0)) =
        ∑ i ∈ F, ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_eq_single i]
      · simp only [ite_true, mul_one, star_mul_self_eq]
      · intro j _ hji; simp [hji.symm]
      · intro h; exact absurd hi h
    rw [hsum_diag, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  rw [hlhs, hrhs] at hre
  exact hre

lemma instrument_row_norm_le_one (K : Instrument) (r a : ℕ) :
    Summable (fun i : ℕ => ‖K.entry r a i‖ ^ 2) ∧ ∑' i : ℕ, ‖K.entry r a i‖ ^ 2 ≤ 1 := by
  have hfin : ∀ F : Finset ℕ, ∑ i ∈ F, ‖K.entry r a i‖ ^ 2 ≤ 1 := by
    intro F
    have hiso := instrument_fin_isometry K F (fun i => star (K.entry r a i))
    have hle : ‖∑ i ∈ F, K.entry r a i * star (K.entry r a i)‖ ^ 2 ≤
        ∑ i ∈ F, ‖star (K.entry r a i)‖ ^ 2 :=
      (hiso.summable.le_tsum (r, a) (fun _ _ => sq_nonneg _)).trans_eq hiso.tsum_eq
    have hval : (∑ i ∈ F, K.entry r a i * star (K.entry r a i)) =
        ((∑ i ∈ F, ‖K.entry r a i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => mul_star_self_eq _
    rw [hval, Complex.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hle
    simp only [norm_star] at hle
    nlinarith [Finset.sum_nonneg (s := F) (fun i _ => sq_nonneg ‖K.entry r a i‖)]
  have hs := summable_of_sum_le (fun _ => sq_nonneg _) hfin
  exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩

lemma instrument_apply_summable (K : Instrument) (r a : ℕ) (v : ℕ → ℂ)
    (hv : Summable (fun i : ℕ => ‖v i‖ ^ 2)) :
    Summable (fun i : ℕ => K.entry r a i * v i) := by
  have hrow := (instrument_row_norm_le_one K r a).1
  refine Summable.of_norm_bounded (g := fun i => (‖K.entry r a i‖ ^ 2 + ‖v i‖ ^ 2) / 2)
    ((hrow.add hv).div_const 2) fun i => ?_
  rw [norm_mul]
  nlinarith [sq_nonneg (‖K.entry r a i‖ - ‖v i‖)]

lemma finset_sq_sum_cs {α : Type*} (S : Finset α) (a b : α → ℂ) :
    ∑ z ∈ S, (star (a z) * b z).re ≤
      Real.sqrt (∑ z ∈ S, ‖a z‖ ^ 2) * Real.sqrt (∑ z ∈ S, ‖b z‖ ^ 2) := by
  calc
    ∑ z ∈ S, (star (a z) * b z).re
        ≤ ∑ z ∈ S, ‖a z‖ * ‖b z‖ :=
          Finset.sum_le_sum fun z _ => (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
    _ ≤ Real.sqrt (∑ z ∈ S, ‖a z‖ ^ 2) * Real.sqrt (∑ z ∈ S, ‖b z‖ ^ 2) := by
          rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq S (fun z => ‖a z‖) (fun z => ‖b z‖))

lemma finset_l2_triangle {α : Type*} (S : Finset α) (a b : α → ℂ) :
    Real.sqrt (∑ z ∈ S, ‖a z + b z‖ ^ 2) ≤
      Real.sqrt (∑ z ∈ S, ‖a z‖ ^ 2) + Real.sqrt (∑ z ∈ S, ‖b z‖ ^ 2) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hpt : ∀ z, ‖a z + b z‖ ^ 2 = ‖a z‖ ^ 2 + ‖b z‖ ^ 2 + 2 * (star (a z) * b z).re := by
    intro z
    have hre := star_mul_self_re (a z + b z)
    rw [star_add, add_mul, mul_add, mul_add, Complex.add_re, Complex.add_re, Complex.add_re,
      star_mul_self_re, star_mul_self_re] at hre
    have hc : (star (b z) * a z).re = (star (a z) * b z).re := by
      calc (star (b z) * a z).re
          = (star (star (a z) * b z)).re := by rw [star_mul', star_star, mul_comm]
        _ = (star (a z) * b z).re := Complex.conj_re _
    linarith
  have hsq : ∑ z ∈ S, ‖a z + b z‖ ^ 2 =
      ∑ z ∈ S, ‖a z‖ ^ 2 + ∑ z ∈ S, ‖b z‖ ^ 2 + 2 * ∑ z ∈ S, (star (a z) * b z).re := by
    rw [Finset.sum_congr rfl fun z _ => hpt z, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  have hcs := finset_sq_sum_cs S a b
  rw [hsq]
  have ha0 : 0 ≤ ∑ z ∈ S, ‖a z‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb0 : 0 ≤ ∑ z ∈ S, ‖b z‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [Real.sq_sqrt ha0, Real.sq_sqrt hb0]

lemma instrument_isometry_le (K : Instrument) (v : ℕ → ℂ)
    (hv : Summable (fun i : ℕ => ‖v i‖ ^ 2)) :
    Summable (fun z : ℕ × ℕ => ‖∑' i : ℕ, K.entry z.1 z.2 i * v i‖ ^ 2) ∧
    ∑' z : ℕ × ℕ, ‖∑' i : ℕ, K.entry z.1 z.2 i * v i‖ ^ 2 ≤ ∑' i : ℕ, ‖v i‖ ^ 2 := by
  have hfin : ∀ S : Finset (ℕ × ℕ),
      ∑ z ∈ S, ‖∑' i : ℕ, K.entry z.1 z.2 i * v i‖ ^ 2 ≤ ∑' i : ℕ, ‖v i‖ ^ 2 := by
    intro S
    have htend : Filter.Tendsto
        (fun F : Finset ℕ => ∑ z ∈ S, ‖∑ i ∈ F, K.entry z.1 z.2 i * v i‖ ^ 2)
        Filter.atTop
        (nhds (∑ z ∈ S, ‖∑' i : ℕ, K.entry z.1 z.2 i * v i‖ ^ 2)) :=
      tendsto_finsetSum S fun z _ => ((instrument_apply_summable K z.1 z.2 v hv).hasSum.norm).pow 2
    refine le_of_tendsto htend (Filter.Eventually.of_forall fun F => ?_)
    have hiso := instrument_fin_isometry K F v
    calc
      ∑ z ∈ S, ‖∑ i ∈ F, K.entry z.1 z.2 i * v i‖ ^ 2
          ≤ ∑ i ∈ F, ‖v i‖ ^ 2 := (hiso.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans_eq hiso.tsum_eq
      _ ≤ ∑' i : ℕ, ‖v i‖ ^ 2 := hv.sum_le_tsum F (fun _ _ => sq_nonneg _)
  have hs := summable_of_sum_le (fun _ => sq_nonneg _) hfin
  exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩

lemma instrument_isometry (K : Instrument) (v : ℕ → ℂ)
    (hv : Summable (fun i : ℕ => ‖v i‖ ^ 2)) :
    Summable (fun z : ℕ × ℕ => ‖∑' i : ℕ, K.entry z.1 z.2 i * v i‖ ^ 2) ∧
    ∑' z : ℕ × ℕ, ‖∑' i : ℕ, K.entry z.1 z.2 i * v i‖ ^ 2 = ∑' i : ℕ, ‖v i‖ ^ 2 := by
  obtain ⟨hs, hle⟩ := instrument_isometry_le K v hv
  refine ⟨hs, le_antisymm hle ?_⟩
  by_contra hlt
  push Not at hlt
  set T : ℝ := ∑' i : ℕ, ‖v i‖ ^ 2
  set L : ℝ := ∑' z : ℕ × ℕ, ‖∑' i : ℕ, K.entry z.1 z.2 i * v i‖ ^ 2
  have hT0 : 0 ≤ T := tsum_nonneg fun _ => sq_nonneg _
  have hL0 : 0 ≤ L := tsum_nonneg fun _ => sq_nonneg _
  have hgap : 0 < Real.sqrt T - Real.sqrt L := sub_pos.mpr (Real.sqrt_lt_sqrt hL0 hlt)
  set ε : ℝ := (Real.sqrt T - Real.sqrt L) / 3
  have hε : 0 < ε := by positivity
  have h3ε : 3 * ε = Real.sqrt T - Real.sqrt L := by dsimp [ε]; ring
  have hε_lt : ε < Real.sqrt T := by linarith [Real.sqrt_nonneg L]
  have hsq_lt : T - ε ^ 2 < T := by nlinarith
  have hevF : ∀ᶠ F : Finset ℕ in Filter.atTop, T - ε ^ 2 < ∑ i ∈ F, ‖v i‖ ^ 2 ∧
      Real.sqrt T - ε < Real.sqrt (∑ i ∈ F, ‖v i‖ ^ 2) :=
    (hv.hasSum.eventually (lt_mem_nhds hsq_lt)).and
      (((Real.continuous_sqrt.tendsto T).comp hv.hasSum).eventually (lt_mem_nhds (by linarith)))
  obtain ⟨F, htail, hsqrtF⟩ := hevF.exists
  let vF : ℕ → ℂ := fun i => if i ∈ F then v i else 0
  let vR : ℕ → ℂ := fun i => v i - vF i
  have hvR_eq : ∀ i, ‖vR i‖ ^ 2 = if i ∈ F then 0 else ‖v i‖ ^ 2 := by
    intro i; by_cases hi : i ∈ F <;> simp [vR, vF, hi]
  have hvR_sum : Summable (fun i => ‖vR i‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun i => by rw [hvR_eq]; split_ifs; exact sq_nonneg _; exact le_rfl) hv
  have hvR_tsum : ∑' i, ‖vR i‖ ^ 2 ≤ ε ^ 2 := by
    have hsplit : T = ∑ i ∈ F, ‖v i‖ ^ 2 + ∑' i, ‖vR i‖ ^ 2 := by
      have hpt : (fun i => ‖v i‖ ^ 2) = fun i => (if i ∈ F then ‖v i‖ ^ 2 else 0) + ‖vR i‖ ^ 2 := by
        ext i; rw [hvR_eq]; by_cases hi : i ∈ F <;> simp [hi]
      have hFsum : Summable (fun i => if i ∈ F then ‖v i‖ ^ 2 else 0) :=
        summable_of_ne_finset_zero (s := F) fun i hi => by simp [hi]
      change ∑' i, ‖v i‖ ^ 2 = _
      rw [hpt, hFsum.tsum_add hvR_sum]
      congr 1
      rw [tsum_eq_sum (s := F) (fun i hi => by simp [hi])]
      exact Finset.sum_congr rfl fun i hi => by simp [vR, vF, hi]
    linarith
  have hisoF := instrument_fin_isometry K F v
  have hevS : ∀ᶠ S : Finset (ℕ × ℕ) in Filter.atTop,
      Real.sqrt (∑ i ∈ F, ‖v i‖ ^ 2) - ε <
        Real.sqrt (∑ z ∈ S, ‖∑ i ∈ F, K.entry z.1 z.2 i * v i‖ ^ 2) :=
    ((Real.continuous_sqrt.tendsto _).comp hisoF).eventually (lt_mem_nhds (by linarith))
  obtain ⟨S, hS⟩ := hevS.exists
  have hadd : ∀ z : ℕ × ℕ,
      (∑ i ∈ F, K.entry z.1 z.2 i * v i) =
      (∑' i : ℕ, K.entry z.1 z.2 i * v i) + (-(∑' i : ℕ, K.entry z.1 z.2 i * vR i)) := by
    intro z
    have h1 := instrument_apply_summable K z.1 z.2 v hv
    have h2 := instrument_apply_summable K z.1 z.2 vR hvR_sum
    have hFsum : (∑ i ∈ F, K.entry z.1 z.2 i * v i) = ∑' i : ℕ, K.entry z.1 z.2 i * vF i := by
      rw [tsum_eq_sum (s := F) (fun i hi => by simp [vF, hi])]
      exact Finset.sum_congr rfl fun i hi => by simp [vF, hi]
    rw [hFsum, ← sub_eq_add_neg, ← h1.tsum_sub h2]
    refine tsum_congr fun i => by dsimp [vR]; ring
  have htri := finset_l2_triangle S
    (fun z => ∑' i : ℕ, K.entry z.1 z.2 i * v i)
    (fun z => -(∑' i : ℕ, K.entry z.1 z.2 i * vR i))
  simp_rw [← hadd, norm_neg] at htri
  obtain ⟨hsR, hRle⟩ := instrument_isometry_le K vR hvR_sum
  have hsqrt1 : Real.sqrt (∑ z ∈ S, ‖∑' i : ℕ, K.entry z.1 z.2 i * v i‖ ^ 2) ≤ Real.sqrt L :=
    Real.sqrt_le_sqrt (hs.sum_le_tsum S (fun _ _ => sq_nonneg _))
  have hsqrt2 : Real.sqrt (∑ z ∈ S, ‖∑' i : ℕ, K.entry z.1 z.2 i * vR i‖ ^ 2) ≤ ε :=
    (Real.sqrt_le_sqrt ((hsR.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans (hRle.trans hvR_tsum))).trans_eq
      (Real.sqrt_sq hε.le)
  linarith

lemma onAlice_L2_normSq (K : Instrument) (ψ : Amplitude) (hψ : L2 ψ) :
    (∀ r : ℕ, L2 (onAlice K r ψ)) ∧
    Summable (fun r : ℕ => normSq (onAlice K r ψ)) ∧
    ∑' r : ℕ, normSq (onAlice K r ψ) = normSq ψ := by
  have hcol : ∀ b : ℕ,
      Summable (fun z : ℕ × ℕ => ‖onAlice K z.1 ψ z.2 b‖ ^ 2) ∧
      ∑' z : ℕ × ℕ, ‖onAlice K z.1 ψ z.2 b‖ ^ 2 = ∑' i : ℕ, ‖ψ i b‖ ^ 2 :=
    fun b => instrument_isometry K (fun i => ψ i b) (L2_col hψ b)
  let e1 : (ℕ × (ℕ × ℕ)) ≃ (ℕ × (ℕ × ℕ)) :=
    { toFun := fun p => (p.2.2, (p.1, p.2.1))
      invFun := fun q => (q.2.1, (q.2.2, q.1))
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let g1 : ℕ × (ℕ × ℕ) → ℝ := fun q => ‖onAlice K q.2.1 ψ q.2.2 q.1‖ ^ 2
  let f1 : ℕ × (ℕ × ℕ) → ℝ := fun p => ‖onAlice K p.1 ψ p.2.1 p.2.2‖ ^ 2
  have hswap_sum : Summable g1 := by
    refine (summable_prod_of_nonneg (f := g1) (fun _ => sq_nonneg _)).mpr ⟨fun b => (hcol b).1, ?_⟩
    have heq : (fun b : ℕ => ∑' z : ℕ × ℕ, g1 (b, z)) =
        fun b : ℕ => ∑' i : ℕ, ‖ψ i b‖ ^ 2 := funext fun b => (hcol b).2
    rw [heq]
    let ψsw : ℕ × ℕ → ℝ := fun p => ‖ψ p.2 p.1‖ ^ 2
    have hψ' : Summable ψsw :=
      (Equiv.prodComm ℕ ℕ).summable_iff (f := fun p : ℕ × ℕ => ‖ψ p.1 p.2‖ ^ 2) |>.mpr hψ
    exact ((summable_prod_of_nonneg (f := ψsw) (fun _ => sq_nonneg _)).mp hψ').2
  have hcomp : g1 ∘ e1 = f1 := rfl
  have h1 : Summable f1 := by
    rw [← hcomp]
    exact (e1.summable_iff (f := g1)).mpr hswap_sum
  have hL2_r : ∀ r : ℕ, L2 (onAlice K r ψ) := fun r =>
    Summable.comp_injective h1 (i := fun z : ℕ × ℕ => (r, z)) (fun _ _ h => congrArg Prod.snd h)
  have hr_sum : Summable (fun r : ℕ => normSq (onAlice K r ψ)) :=
    ((summable_prod_of_nonneg (f := f1) (fun _ => sq_nonneg _)).mp h1).2
  refine ⟨hL2_r, hr_sum, ?_⟩
  rw [normSq_eq_tsum_col hψ]
  calc
    ∑' r : ℕ, normSq (onAlice K r ψ)
        = ∑' p : ℕ × (ℕ × ℕ), f1 p := (h1.tsum_prod' hL2_r).symm
    _ = ∑' q : ℕ × (ℕ × ℕ), g1 q := by rw [← hcomp]; exact e1.tsum_eq g1
    _ = ∑' b : ℕ, ∑' z : ℕ × ℕ, g1 (b, z) := hswap_sum.tsum_prod' (fun b => (hcol b).1)
    _ = ∑' b : ℕ, ∑' i : ℕ, ‖ψ i b‖ ^ 2 := tsum_congr fun b => (hcol b).2

lemma onBob_L2_normSq (K : Instrument) (ψ : Amplitude) (hψ : L2 ψ) :
    (∀ r : ℕ, L2 (onBob K r ψ)) ∧
    Summable (fun r : ℕ => normSq (onBob K r ψ)) ∧
    ∑' r : ℕ, normSq (onBob K r ψ) = normSq ψ := by
  let ψT : Amplitude := fun a b => ψ b a
  have hψT : L2 ψT := (Equiv.prodComm ℕ ℕ).summable_iff.mpr hψ
  have hT_norm : normSq ψT = normSq ψ :=
    (Equiv.prodComm ℕ ℕ).tsum_eq (fun z : ℕ × ℕ => ‖ψ z.1 z.2‖ ^ 2)
  obtain ⟨hL2, hs, heq⟩ := onAlice_L2_normSq K ψT hψT
  have hswap : ∀ r : ℕ, normSq (onBob K r ψ) = normSq (onAlice K r ψT) := fun r =>
    (Equiv.prodComm ℕ ℕ).tsum_eq (fun z : ℕ × ℕ => ‖onAlice K r ψT z.1 z.2‖ ^ 2)
  refine ⟨fun r => (Equiv.prodComm ℕ ℕ).summable_iff.mpr (hL2 r), ?_, ?_⟩
  · have : (fun r => normSq (onBob K r ψ)) = fun r => normSq (onAlice K r ψT) := funext hswap
    rw [this]; exact hs
  · rw [← hT_norm, ← heq]; exact tsum_congr hswap

lemma neg_binom_hasSum (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun g : ℕ => (Nat.choose (k + g) g : ℝ) * t ^ g / (1 + t) ^ (k + g + 1)) 1 := by
  have ht1 : 0 < 1 + t := by linarith
  have hv0 : 0 ≤ t / (1 + t) := by positivity
  have hv1 : ‖t / (1 + t)‖ < 1 := by
    rw [Real.norm_of_nonneg hv0, div_lt_one ht1]; linarith
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one k hv1).mul_left ((1 + t)⁻¹ ^ (k + 1))
  have hsub : 1 - t / (1 + t) = (1 + t)⁻¹ := by
    field_simp [ht1.ne']; ring
  have hfn : (fun g : ℕ => (1 + t)⁻¹ ^ (k + 1) * ((g + k).choose k * (t / (1 + t)) ^ g)) =
      fun g : ℕ => (Nat.choose (k + g) g : ℝ) * t ^ g / (1 + t) ^ (k + g + 1) := by
    ext g
    rw [Nat.add_comm g k, Nat.choose_symm_add, div_pow, inv_pow,
      show k + g + 1 = (k + 1) + g by omega, pow_add]
    field_simp [ht1.ne']; ring
  have hval : (1 + t)⁻¹ ^ (k + 1) * (1 / (1 - t / (1 + t)) ^ (k + 1)) = 1 := by
    rw [hsub, one_div, inv_pow, inv_inv, inv_mul_cancel₀ (by positivity)]
  rw [hfn, hval] at h
  exact h

lemma channel_loss_gain_hasSum {t : ℝ} (ht : 0 < t) (m : ℕ) :
    HasSum (fun p : ℕ × ℕ => if p.1 ≤ m then coefficient t p.1 p.2 (m - p.1) ^ 2 else 0) 1 := by
  have ht1 : 0 < 1 + t := by linarith
  have hrow : ∀ l : ℕ, HasSum (fun g : ℕ => if l ≤ m then coefficient t l g (m - l) ^ 2 else 0)
      (if l ≤ m then (Nat.choose m l : ℝ) * t ^ l / (1 + t) ^ m else 0) := by
    intro l
    by_cases hlm : l ≤ m
    · simp only [if_pos hlm]
      have hnb := (neg_binom_hasSum (m - l) ht).mul_left
        ((Nat.choose m l : ℝ) * t ^ l / (1 + t) ^ m)
      have hfn : (fun g : ℕ => ((Nat.choose m l : ℝ) * t ^ l / (1 + t) ^ m) *
          ((Nat.choose (m - l + g) g : ℝ) * t ^ g / (1 + t) ^ (m - l + g + 1))) =
          fun g : ℕ => coefficient t l g (m - l) ^ 2 := by
        ext g
        unfold coefficient
        rw [Real.sq_sqrt (by positivity), Nat.sub_add_cancel hlm,
          pow_add t l g, show 2 * (m - l) + l + g + 1 = m + (m - l + g + 1) by omega,
          pow_add (1 + t) m]
        field_simp [ht1.ne']
      rw [hfn, mul_one] at hnb
      exact hnb
    · simp only [if_neg hlm, hasSum_zero]
  have hsum_l : HasSum (fun l : ℕ => if l ≤ m then (Nat.choose m l : ℝ) * t ^ l / (1 + t) ^ m else 0) 1 := by
    have hfin : ∑ l ∈ Finset.range (m + 1), (Nat.choose m l : ℝ) * t ^ l / (1 + t) ^ m = 1 := by
      rw [← Finset.sum_div]
      have hbin : ∑ l ∈ Finset.range (m + 1), (Nat.choose m l : ℝ) * t ^ l = (1 + t) ^ m := by
        rw [show (1 + t) ^ m = (t + 1) ^ m by ring, add_pow]
        refine Finset.sum_congr rfl fun l _ => by simp [mul_comm]
      rw [hbin, div_self (by positivity)]
    have hhs : HasSum (fun l : ℕ => if l ≤ m then (Nat.choose m l : ℝ) * t ^ l / (1 + t) ^ m else 0)
        (∑ l ∈ Finset.range (m + 1), if l ≤ m then (Nat.choose m l : ℝ) * t ^ l / (1 + t) ^ m else 0) :=
      hasSum_sum_of_ne_finset_zero (s := Finset.range (m + 1)) (L := SummationFilter.unconditional ℕ)
        (f := fun l : ℕ => if l ≤ m then (Nat.choose m l : ℝ) * t ^ l / (1 + t) ^ m else 0)
        (fun l hl => by simp only [mem_range, not_lt] at hl; rw [if_neg (by omega)])
    have heq_s : ∑ l ∈ Finset.range (m + 1),
        (if l ≤ m then (Nat.choose m l : ℝ) * t ^ l / (1 + t) ^ m else 0) = 1 := by
      calc ∑ l ∈ Finset.range (m + 1),
              (if l ≤ m then (Nat.choose m l : ℝ) * t ^ l / (1 + t) ^ m else 0)
          = ∑ l ∈ Finset.range (m + 1), (Nat.choose m l : ℝ) * t ^ l / (1 + t) ^ m :=
              Finset.sum_congr rfl fun l hl => if_pos (Nat.lt_succ_iff.mp (mem_range.mp hl))
        _ = 1 := hfin
    rwa [heq_s] at hhs
  have hs_prod : Summable (fun p : ℕ × ℕ => if p.1 ≤ m then coefficient t p.1 p.2 (m - p.1) ^ 2 else 0) :=
    (summable_prod_of_nonneg (fun _ => by split_ifs <;> positivity)).mpr
      ⟨fun l => (hrow l).summable, by
        have heq : (fun l => ∑' g, if l ≤ m then coefficient t l g (m - l) ^ 2 else 0) =
            fun l => if l ≤ m then (Nat.choose m l : ℝ) * t ^ l / (1 + t) ^ m else 0 :=
          funext fun l => (hrow l).tsum_eq
        rw [heq]; exact hsum_l.summable⟩
  refine hs_prod.hasSum_iff.mpr ?_
  rw [hs_prod.tsum_prod' (fun l => (hrow l).summable)]
  have heq : (fun l => ∑' g, if l ≤ m then coefficient t l g (m - l) ^ 2 else 0) =
      fun l => if l ≤ m then (Nat.choose m l : ℝ) * t ^ l / (1 + t) ^ m else 0 :=
    funext fun l => (hrow l).tsum_eq
  rw [heq]; exact hsum_l.tsum_eq

lemma throughChannel_term_normSq {t : ℝ} (ht : 0 < t) (l g : ℕ) (ψ : Amplitude) (hψ : L2 ψ) :
    L2 (throughChannel t l g ψ) ∧
    normSq (throughChannel t l g ψ) =
      ∑' p : ℕ × ℕ,
        (if l ≤ (Nat.unpair p.1).2 then coefficient t l g ((Nat.unpair p.1).2 - l) ^ 2 else 0) *
          ‖ψ p.1 p.2‖ ^ 2 := by
  let srcFun : ℕ × ℕ → ℝ := fun p =>
    (if l ≤ (Nat.unpair p.1).2 then coefficient t l g ((Nat.unpair p.1).2 - l) ^ 2 else 0) *
      ‖ψ p.1 p.2‖ ^ 2
  have hs_src : Summable srcFun := by
    refine Summable.of_nonneg_of_le (fun _ => by dsimp [srcFun]; split_ifs <;> positivity) (fun p => ?_) hψ
    dsimp [srcFun]
    by_cases hlm : l ≤ (Nat.unpair p.1).2
    · rw [if_pos hlm]
      have hhs := channel_loss_gain_hasSum ht (Nat.unpair p.1).2
      have hle1 : coefficient t l g ((Nat.unpair p.1).2 - l) ^ 2 ≤ 1 := by
        have h := (hhs.summable.le_tsum (l, g) (fun _ _ => by split_ifs <;> positivity)).trans_eq hhs.tsum_eq
        rwa [if_pos hlm] at h
      exact mul_le_of_le_one_left (sq_nonneg _) hle1
    · rw [if_neg hlm, zero_mul]; exact sq_nonneg _
  let sP : Set (ℕ × ℕ) := {p | l ≤ (Nat.unpair p.1).2}
  let sQ : Set (ℕ × ℕ) := {q | g ≤ (Nat.unpair q.2).2}
  let e : sP ≃ sQ :=
    { toFun := fun p =>
        ⟨((Nat.unpair p.1.1).1, Nat.pair p.1.2 (g + ((Nat.unpair p.1.1).2 - l))),
          by change g ≤ _; rw [Nat.unpair_pair]; omega⟩
      invFun := fun q =>
        ⟨(Nat.pair q.1.1 (((Nat.unpair q.1.2).2 - g) + l), (Nat.unpair q.1.2).1),
          by change l ≤ _; rw [Nat.unpair_pair]; omega⟩
      left_inv := fun ⟨⟨a, b⟩, hl⟩ => by
        apply Subtype.ext; apply Prod.ext
        · change Nat.pair (Nat.unpair a).1 ((Nat.unpair (Nat.pair b (g + ((Nat.unpair a).2 - l)))).2 - g + l) = a
          rw [Nat.unpair_pair]
          change Nat.pair (Nat.unpair a).1 (g + ((Nat.unpair a).2 - l) - g + l) = a
          rw [Nat.add_sub_cancel_left, Nat.sub_add_cancel hl, Nat.pair_unpair]
        · change (Nat.unpair (Nat.pair b (g + ((Nat.unpair a).2 - l)))).1 = b
          rw [Nat.unpair_pair]
      right_inv := fun ⟨⟨a, b⟩, hg⟩ => by
        apply Subtype.ext; apply Prod.ext
        · change (Nat.unpair (Nat.pair a ((Nat.unpair b).2 - g + l))).1 = a
          rw [Nat.unpair_pair]
        · change Nat.pair (Nat.unpair b).1 (g + ((Nat.unpair (Nat.pair a ((Nat.unpair b).2 - g + l))).2 - l)) = b
          rw [Nat.unpair_pair]
          change Nat.pair (Nat.unpair b).1 (g + ((Nat.unpair b).2 - g + l - l)) = b
          rw [Nat.add_sub_cancel, Nat.add_sub_of_le hg, Nat.pair_unpair] }
  have hval : ∀ q : sQ, ‖throughChannel t l g ψ q.1.1 q.1.2‖ ^ 2 = srcFun (e.symm q).1 := by
    rintro ⟨⟨a, b⟩, hg⟩
    change ‖throughChannel t l g ψ a b‖ ^ 2 = _
    have hg' : g ≤ (Nat.unpair b).2 := hg
    unfold throughChannel
    dsimp only
    rw [if_pos hg']
    dsimp [srcFun, e]
    rw [Nat.unpair_pair, if_pos (by omega : l ≤ (Nat.unpair b).2 - g + l), Nat.add_sub_cancel,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hhs_p : HasSum (fun p : sP => srcFun p.1) (∑' p : ℕ × ℕ, srcFun p) :=
    (Subtype.val_injective.hasSum_iff (f := srcFun) fun x hx => by
      have hnot : ¬ l ≤ (Nat.unpair x.1).2 := fun h => hx ⟨⟨x, h⟩, rfl⟩
      simp [srcFun, hnot]).mpr hs_src.hasSum
  have hhs_subq : HasSum (fun q : sQ => ‖throughChannel t l g ψ q.1.1 q.1.2‖ ^ 2)
      (∑' p : ℕ × ℕ, srcFun p) := by
    have heq : (fun q : sQ => ‖throughChannel t l g ψ q.1.1 q.1.2‖ ^ 2) = fun q => srcFun (e.symm q).1 :=
      funext hval
    rw [heq]; exact e.symm.hasSum_iff.mpr hhs_p
  have hhs_q : HasSum (fun q : ℕ × ℕ => ‖throughChannel t l g ψ q.1 q.2‖ ^ 2)
      (∑' p : ℕ × ℕ, srcFun p) :=
    (Subtype.val_injective.hasSum_iff
      (f := fun q : ℕ × ℕ => ‖throughChannel t l g ψ q.1 q.2‖ ^ 2) fun x hx => by
        have hnot : ¬ g ≤ (Nat.unpair x.2).2 := fun h => hx ⟨⟨x, h⟩, rfl⟩
        simp [throughChannel, hnot]).mp hhs_subq
  exact ⟨hhs_q.summable, hhs_q.tsum_eq⟩

private lemma tsum_nonneg_tonelli {α β : Type*} (F : α → β → ℝ)
    (hnn : ∀ a b, 0 ≤ F a b)
    (hrow : ∀ a, Summable (fun b => F a b))
    (houter : Summable (fun a => ∑' b, F a b)) :
    (∀ b, Summable (fun a => F a b)) ∧
    Summable (fun b => ∑' a, F a b) ∧
    ∑' b, ∑' a, F a b = ∑' a, ∑' b, F a b := by
  have hprod : Summable (fun p : α × β => F p.1 p.2) :=
    (summable_prod_of_nonneg (f := fun p : α × β => F p.1 p.2) (fun p => hnn p.1 p.2)).mpr
      ⟨hrow, houter⟩
  have hswap : Summable (fun q : β × α => F q.2 q.1) :=
    ((Equiv.prodComm β α).summable_iff (f := fun p : α × β => F p.1 p.2)).mpr hprod
  have hcol : ∀ b, Summable (fun a => F a b) := fun b =>
    Summable.comp_injective hswap (i := fun a => (b, a)) (fun _ _ h => congrArg Prod.snd h)
  have hcol_outer : Summable (fun b => ∑' a, F a b) :=
    ((summable_prod_of_nonneg (f := fun q : β × α => F q.2 q.1) (fun q => hnn q.2 q.1)).mp hswap).2
  refine ⟨hcol, hcol_outer, ?_⟩
  rw [← hswap.tsum_prod' hcol, ← hprod.tsum_prod' hrow]
  exact (Equiv.prodComm β α).tsum_eq (fun p : α × β => F p.1 p.2)

lemma throughChannel_normSq {t : ℝ} (ht : 0 < t) (ψ : Amplitude) (hψ : L2 ψ) :
    (∀ z : ℕ × ℕ, L2 (throughChannel t z.1 z.2 ψ)) ∧
    Summable (fun z : ℕ × ℕ => normSq (throughChannel t z.1 z.2 ψ)) ∧
    ∑' z : ℕ × ℕ, normSq (throughChannel t z.1 z.2 ψ) = normSq ψ := by
  have hterm := fun z : ℕ × ℕ => throughChannel_term_normSq ht z.1 z.2 ψ hψ
  have hrow : ∀ p : ℕ × ℕ, Summable (fun z : ℕ × ℕ =>
      (if z.1 ≤ (Nat.unpair p.1).2 then
        coefficient t z.1 z.2 ((Nat.unpair p.1).2 - z.1) ^ 2 else 0) * ‖ψ p.1 p.2‖ ^ 2) :=
    fun p => (channel_loss_gain_hasSum ht (Nat.unpair p.1).2).summable.mul_right _
  have hrow_eq : ∀ p : ℕ × ℕ, ∑' z : ℕ × ℕ,
      (if z.1 ≤ (Nat.unpair p.1).2 then
        coefficient t z.1 z.2 ((Nat.unpair p.1).2 - z.1) ^ 2 else 0) * ‖ψ p.1 p.2‖ ^ 2 =
      ‖ψ p.1 p.2‖ ^ 2 := fun p => by
    rw [tsum_mul_right, (channel_loss_gain_hasSum ht (Nat.unpair p.1).2).tsum_eq, one_mul]
  have houter : Summable (fun p : ℕ × ℕ => ∑' z : ℕ × ℕ,
      (if z.1 ≤ (Nat.unpair p.1).2 then
        coefficient t z.1 z.2 ((Nat.unpair p.1).2 - z.1) ^ 2 else 0) * ‖ψ p.1 p.2‖ ^ 2) := by
    simp_rw [hrow_eq]; exact hψ
  obtain ⟨_, hs_z, hswap⟩ := tsum_nonneg_tonelli
    (fun (p z : ℕ × ℕ) =>
      (if z.1 ≤ (Nat.unpair p.1).2 then
        coefficient t z.1 z.2 ((Nat.unpair p.1).2 - z.1) ^ 2 else 0) * ‖ψ p.1 p.2‖ ^ 2)
    (fun _ _ => by split_ifs <;> positivity) hrow houter
  refine ⟨fun z => (hterm z).1, ?_, ?_⟩
  · have heq : (fun z : ℕ × ℕ => normSq (throughChannel t z.1 z.2 ψ)) =
        fun z => ∑' p : ℕ × ℕ,
          (if z.1 ≤ (Nat.unpair p.1).2 then
            coefficient t z.1 z.2 ((Nat.unpair p.1).2 - z.1) ^ 2 else 0) * ‖ψ p.1 p.2‖ ^ 2 :=
      funext fun z => (hterm z).2
    rwa [heq]
  · calc
      ∑' z : ℕ × ℕ, normSq (throughChannel t z.1 z.2 ψ)
          = ∑' z : ℕ × ℕ, ∑' p : ℕ × ℕ,
              (if z.1 ≤ (Nat.unpair p.1).2 then
                coefficient t z.1 z.2 ((Nat.unpair p.1).2 - z.1) ^ 2 else 0) * ‖ψ p.1 p.2‖ ^ 2 :=
            tsum_congr fun z => (hterm z).2
      _ = ∑' p : ℕ × ℕ, ∑' z : ℕ × ℕ,
              (if z.1 ≤ (Nat.unpair p.1).2 then
                coefficient t z.1 z.2 ((Nat.unpair p.1).2 - z.1) ^ 2 else 0) * ‖ψ p.1 p.2‖ ^ 2 := hswap
      _ = normSq ψ := tsum_congr hrow_eq

lemma bellOverlap_nonneg (d : ℕ) (ψ : Amplitude) : 0 ≤ bellOverlap d ψ :=
  tsum_nonneg fun _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg d)

lemma bellOverlap_le_normSq (d : ℕ) (ψ : Amplitude) (hψ : L2 ψ) :
    bellOverlap d ψ ≤ normSq ψ := by
  by_cases hd : d = 0
  · subst hd
    unfold bellOverlap; simp [normSq_nonneg]
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  let emb : (ℕ × ℕ) × Fin d → ℕ × ℕ := fun ⟨z, i⟩ => (z.1 * d + i.val, z.2 * d + i.val)
  have hemb : Function.Injective emb := by
    rintro ⟨⟨z1, z2⟩, i⟩ ⟨⟨w1, w2⟩, j⟩ h
    simp only [emb, Prod.mk.injEq] at h
    have hi := i.isLt; have hj := j.isLt
    have hij : i.val = j.val := by
      have hm := congrArg (· % d) h.1
      simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hm
      exact hm
    have hz1 : z1 = w1 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hd) (by omega)
    have hz2 : z2 = w2 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hd) (by omega)
    exact Prod.ext (Prod.ext hz1 hz2) (Fin.ext hij)
  have hsum_emb : Summable (fun q : (ℕ × ℕ) × Fin d => ‖ψ (emb q).1 (emb q).2‖ ^ 2) :=
    hψ.comp_injective hemb
  have hterm : ∀ z : ℕ × ℕ,
      ‖∑ i ∈ Finset.range d, ψ (z.1 * d + i) (z.2 * d + i)‖ ^ 2 / (d : ℝ) ≤
        ∑ i : Fin d, ‖ψ (z.1 * d + i.val) (z.2 * d + i.val)‖ ^ 2 := by
    intro z
    rw [div_le_iff₀ hdpos]
    have h1 : ‖∑ i ∈ Finset.range d, ψ (z.1 * d + i) (z.2 * d + i)‖ ≤
        ∑ i ∈ Finset.range d, ‖ψ (z.1 * d + i) (z.2 * d + i)‖ := norm_sum_le _ _
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range d)
      (fun _ => (1 : ℝ)) (fun i => ‖ψ (z.1 * d + i) (z.2 * d + i)‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h2
    have h3 : ∑ i ∈ Finset.range d, ‖ψ (z.1 * d + i) (z.2 * d + i)‖ ^ 2 =
        ∑ i : Fin d, ‖ψ (z.1 * d + i.val) (z.2 * d + i.val)‖ ^ 2 := (Fin.sum_univ_eq_sum_range _ d).symm
    rw [h3] at h2
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith
  have hs_rhs : Summable (fun z : ℕ × ℕ => ∑ i : Fin d, ‖ψ (z.1 * d + i.val) (z.2 * d + i.val)‖ ^ 2) := by
    have h := ((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp hsum_emb).2
    have heq : (fun z : ℕ × ℕ => ∑' i : Fin d, ‖ψ (emb (z, i)).1 (emb (z, i)).2‖ ^ 2) =
        fun z => ∑ i : Fin d, ‖ψ (z.1 * d + i.val) (z.2 * d + i.val)‖ ^ 2 :=
      funext fun z => tsum_fintype _
    rwa [heq] at h
  have hs_lhs : Summable (fun z : ℕ × ℕ => ‖∑ i ∈ Finset.range d, ψ (z.1 * d + i) (z.2 * d + i)‖ ^ 2 / (d : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ => div_nonneg (sq_nonneg _) hdpos.le) hterm hs_rhs
  calc
    bellOverlap d ψ
        ≤ ∑' z : ℕ × ℕ, ∑ i : Fin d, ‖ψ (z.1 * d + i.val) (z.2 * d + i.val)‖ ^ 2 :=
          hs_lhs.tsum_le_tsum hterm hs_rhs
    _ = ∑' q : (ℕ × ℕ) × Fin d, ‖ψ (emb q).1 (emb q).2‖ ^ 2 := by
          rw [hsum_emb.tsum_prod' (fun _ => (hasSum_fintype _).summable)]
          exact tsum_congr fun z => (tsum_fintype _).symm
    _ ≤ ∑' p : ℕ × ℕ, ‖ψ p.1 p.2‖ ^ 2 :=
          tsum_comp_le_tsum_of_inj hψ (fun _ => sq_nonneg _) hemb

lemma proto_nonneg {t : ℝ} {d n : ℕ} {f : Amplitude → ℝ} (hf : Protocol t d n f) :
    ∀ ψ : Amplitude, 0 ≤ f ψ := by
  induction hf with
  | finish => exact bellOverlap_nonneg d
  | alice _ _ _ ih => intro ψ; exact tsum_nonneg fun r => ih r _
  | bob _ _ _ ih => intro ψ; exact tsum_nonneg fun r => ih r _
  | transmit _ _ ih => intro ψ; exact tsum_nonneg fun z => ih _

lemma proto_le_normSq {t : ℝ} (ht : 0 < t) {d n : ℕ} {f : Amplitude → ℝ}
    (hf : Protocol t d n f) :
    ∀ ψ : Amplitude, L2 ψ → f ψ ≤ normSq ψ := by
  induction hf with
  | finish => exact bellOverlap_le_normSq d
  | alice K f_r hnext ih =>
    intro ψ hψ
    obtain ⟨hL2, hs, heq⟩ := onAlice_L2_normSq K ψ hψ
    have hsf : Summable (fun r => f_r r (onAlice K r ψ)) :=
      Summable.of_nonneg_of_le (fun r => proto_nonneg (hnext r) _) (fun r => ih r _ (hL2 r)) hs
    exact (hsf.tsum_le_tsum (fun r => ih r _ (hL2 r)) hs).trans_eq heq
  | bob K f_r hnext ih =>
    intro ψ hψ
    obtain ⟨hL2, hs, heq⟩ := onBob_L2_normSq K ψ hψ
    have hsf : Summable (fun r => f_r r (onBob K r ψ)) :=
      Summable.of_nonneg_of_le (fun r => proto_nonneg (hnext r) _) (fun r => ih r _ (hL2 r)) hs
    exact (hsf.tsum_le_tsum (fun r => ih r _ (hL2 r)) hs).trans_eq heq
  | transmit f' hnext ih =>
    intro ψ hψ
    obtain ⟨hL2, hs, heq⟩ := throughChannel_normSq ht ψ hψ
    have hsf : Summable (fun z : ℕ × ℕ => f' (throughChannel t z.1 z.2 ψ)) :=
      Summable.of_nonneg_of_le (fun z => proto_nonneg hnext _) (fun z => ih _ (hL2 z)) hs
    exact (hsf.tsum_le_tsum (fun z => ih _ (hL2 z)) hs).trans_eq heq

lemma proto_smul {t : ℝ} {d n : ℕ} {f : Amplitude → ℝ} (hf : Protocol t d n f)
    (c : ℂ) (ψ : Amplitude) :
    f (fun a b => c * ψ a b) = ‖c‖ ^ 2 * f ψ := by
  induction hf generalizing ψ with
  | finish =>
    unfold bellOverlap
    rw [← tsum_mul_left]
    refine tsum_congr fun z => by rw [← Finset.mul_sum, norm_mul, mul_pow]; ring
  | alice K f_r _ ih =>
    have heq : ∀ r, onAlice K r (fun a b => c * ψ a b) = fun a b => c * onAlice K r ψ a b := by
      intro r; ext a b; unfold onAlice
      have h : (fun i => K.entry r a i * (c * ψ i b)) = fun i => c * (K.entry r a i * ψ i b) := by
        ext i; ring
      rw [h, tsum_mul_left]
    simp_rw [heq, ih, tsum_mul_left]
  | bob K f_r _ ih =>
    have heq : ∀ r, onBob K r (fun a b => c * ψ a b) = fun a b => c * onBob K r ψ a b := by
      intro r; ext a b; unfold onBob
      have h : (fun i => K.entry r b i * (c * ψ a i)) = fun i => c * (K.entry r b i * ψ a i) := by
        ext i; ring
      rw [h, tsum_mul_left]
    simp_rw [heq, ih, tsum_mul_left]
  | transmit f' _ ih =>
    have heq : ∀ z : ℕ × ℕ, throughChannel t z.1 z.2 (fun a b => c * ψ a b) =
        fun a b => c * throughChannel t z.1 z.2 ψ a b := by
      intro z; ext a b; unfold throughChannel
      by_cases hg : z.2 ≤ (Nat.unpair b).2 <;> simp [hg, mul_left_comm]
    simp_rw [heq, ih, tsum_mul_left]

/-! ### Binary encoding of `Vec m ≃ Fin (2 ^ m)` and Bell basis -/

def vecToFinVal : ∀ {m : ℕ}, Vec m → ℕ
  | 0, _ => 0
  | _ + 1, v => (v 0).val + 2 * vecToFinVal (fun i => v i.succ)

lemma vecToFinVal_lt : ∀ {m : ℕ} (v : Vec m), vecToFinVal v < 2 ^ m
  | 0, _ => by simp [vecToFinVal]
  | m + 1, v => by
    have h0 : (v 0).val < 2 := (v 0).val_lt
    have h1 := vecToFinVal_lt (fun i => v i.succ)
    simp only [vecToFinVal, pow_succ']; omega

def finToVec : ∀ {m : ℕ}, ℕ → Vec m
  | 0, _ => fun i => Fin.elim0 i
  | _ + 1, n => Fin.cons ((n % 2 : ℕ) : ZMod 2) (finToVec (n / 2))

lemma finToVec_vecToFinVal : ∀ {m : ℕ} (v : Vec m), finToVec (vecToFinVal v) = v
  | 0, _ => funext fun i => Fin.elim0 i
  | m + 1, v => by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [finToVec, vecToFinVal, Fin.cons_zero]
      have h0 : (v 0).val < 2 := (v 0).val_lt
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0, ZMod.natCast_zmod_val]
    · intro j
      simp only [finToVec, vecToFinVal, Fin.cons_succ]
      have h0 : (v 0).val < 2 := (v 0).val_lt
      rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.div_eq_of_lt h0, zero_add]
      exact congrFun (finToVec_vecToFinVal (fun i => v i.succ)) j

lemma vecToFinVal_finToVec : ∀ {m n : ℕ}, n < 2 ^ m → vecToFinVal (finToVec n : Vec m) = n
  | 0, n, hn => by simp at hn; simp [vecToFinVal, hn]
  | m + 1, n, hn => by
    simp only [vecToFinVal, finToVec, Fin.cons_zero, Fin.cons_succ]
    have hdiv : n / 2 < 2 ^ m := by rw [pow_succ'] at hn; omega
    rw [vecToFinVal_finToVec hdiv]
    have hmod : ((n % 2 : ℕ) : ZMod 2).val = n % 2 := by
      rw [ZMod.val_natCast]; omega
    rw [hmod]; omega

def vecEquivFin (m : ℕ) : Vec m ≃ Fin (2 ^ m) where
  toFun v := ⟨vecToFinVal v, vecToFinVal_lt v⟩
  invFun i := finToVec i.val
  left_inv := finToVec_vecToFinVal
  right_inv i := Fin.ext (vecToFinVal_finToVec i.isLt)

def vecSplit (t s : ℕ) : Vec (t + s) ≃ Vec t × Vec s where
  toFun v := (fun i => v (Fin.castAdd s i), fun j => v (Fin.natAdd t j))
  invFun p i := (finSumFinEquiv.symm i).elim p.1 p.2
  left_inv v := by
    ext i
    rcases h : finSumFinEquiv.symm i with j | j
    · have : finSumFinEquiv (Sum.inl j) = i := by rw [← h]; exact finSumFinEquiv.apply_symm_apply i
      simp [← this, finSumFinEquiv_apply_left]
    · have : finSumFinEquiv (Sum.inr j) = i := by rw [← h]; exact finSumFinEquiv.apply_symm_apply i
      simp [← this, finSumFinEquiv_apply_right]
  right_inv p := by
    apply Prod.ext <;> ext i
    · change (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))).elim p.1 p.2 = p.1 i; simp
    · change (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))).elim p.1 p.2 = p.2 i; simp

lemma pauliExp_split {t s : ℕ} (x z : Vec (t + s)) :
    pauliExp (x, z) = pauliExp ((vecSplit t s x).1, (vecSplit t s z).1) +
      pauliExp ((vecSplit t s x).2, (vecSplit t s z).2) := by
  unfold pauliExp
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp [vecSplit, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

lemma vdot_split {t s : ℕ} (a b : Vec (t + s)) :
    vdot a b = vdot (vecSplit t s a).1 (vecSplit t s b).1 +
      vdot (vecSplit t s a).2 (vecSplit t s b).2 := by
  unfold vdot
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp [vecSplit, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

lemma pauli_split {t s : ℕ} (x z i j : Vec (t + s)) :
    pauli (x, z) i j =
      pauli ((vecSplit t s x).1, (vecSplit t s z).1) (vecSplit t s i).1 (vecSplit t s j).1 *
      pauli ((vecSplit t s x).2, (vecSplit t s z).2) (vecSplit t s i).2 (vecSplit t s j).2 := by
  unfold pauli
  have hcond : (i = j + x) ↔
      ((vecSplit t s i).1 = (vecSplit t s j).1 + (vecSplit t s x).1 ∧
       (vecSplit t s i).2 = (vecSplit t s j).2 + (vecSplit t s x).2) :=
    ⟨fun h => by subst h; exact ⟨rfl, rfl⟩,
     fun ⟨h1, h2⟩ => (vecSplit t s).injective (Prod.ext h1 h2)⟩
  by_cases h1 : (vecSplit t s i).1 = (vecSplit t s j).1 + (vecSplit t s x).1 <;>
  by_cases h2 : (vecSplit t s i).2 = (vecSplit t s j).2 + (vecSplit t s x).2
  · rw [if_pos (hcond.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2,
      pauliExp_split, pow_add, vdot_split, sgn_add]; ring
  · rw [if_neg (mt hcond.mp (by tauto)), if_pos h1, if_neg h2, mul_zero]
  · rw [if_neg (mt hcond.mp (by tauto)), if_neg h1, if_pos h2, zero_mul]
  · rw [if_neg (mt hcond.mp (by tauto)), if_neg h1, if_neg h2, zero_mul]

private lemma inv_sqrt_two_pow_sq (m : ℕ) :
    ((Real.sqrt (2 ^ m : ℝ) : ℂ)⁻¹) * ((Real.sqrt (2 ^ m : ℝ) : ℂ)⁻¹) = (((2 ^ m : ℕ) : ℂ))⁻¹ := by
  have hp : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  rw [← mul_inv]; congr 1
  have hs : Real.sqrt (2 ^ m : ℝ) * Real.sqrt (2 ^ m : ℝ) = (2 ^ m : ℝ) := Real.mul_self_sqrt hp.le
  exact_mod_cast hs

noncomputable def bellCoeff {m : ℕ} (v : PVec m) (M : Matrix (Vec m) (Vec m) ℂ) : ℂ :=
  ((Real.sqrt (2 ^ m : ℝ) : ℂ)⁻¹) * ∑ i : Vec m, ∑ j : Vec m, star (pauli v i j) * M i j

lemma bellCoeff_zero {m : ℕ} (M : Matrix (Vec m) (Vec m) ℂ) :
    bellCoeff 0 M = ((Real.sqrt (2 ^ m : ℝ) : ℂ)⁻¹) * ∑ i : Vec m, M i i := by
  unfold bellCoeff; congr 1; rw [pauli_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji.symm]
  · intro h; exact absurd (mem_univ i) h

lemma bellCoeff_pauli_basis {m : ℕ} (u v : PVec m) :
    bellCoeff u (((Real.sqrt (2 ^ m : ℝ) : ℂ)⁻¹) • pauli v) = if u = v then 1 else 0 := by
  unfold bellCoeff
  simp only [Matrix.smul_apply, smul_eq_mul, mul_left_comm (star _), ← Finset.mul_sum]
  rw [inner_pauli]
  by_cases huv : u = v
  · rw [if_pos huv, if_pos huv, ← mul_assoc, inv_sqrt_two_pow_sq,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by positivity))]
  · rw [if_neg huv, if_neg huv, mul_zero, mul_zero]

lemma bellCoeff_split {t s : ℕ} (x z : Vec (t + s))
    (M1 : Matrix (Vec t) (Vec t) ℂ) (M2 : Matrix (Vec s) (Vec s) ℂ) :
    bellCoeff (x, z) (fun i j => M1 (vecSplit t s i).1 (vecSplit t s j).1 *
      M2 (vecSplit t s i).2 (vecSplit t s j).2) =
    bellCoeff ((vecSplit t s x).1, (vecSplit t s z).1) M1 *
    bellCoeff ((vecSplit t s x).2, (vecSplit t s z).2) M2 := by
  unfold bellCoeff
  have hsq : ((Real.sqrt (2 ^ (t + s) : ℝ) : ℂ)⁻¹) =
      ((Real.sqrt (2 ^ t : ℝ) : ℂ)⁻¹) * ((Real.sqrt (2 ^ s : ℝ) : ℂ)⁻¹) := by
    rw [← mul_inv]; congr 1
    rw [pow_add, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ t)]
    push_cast; rfl
  rw [hsq]
  have hsum : ∑ i : Vec (t + s), ∑ j : Vec (t + s),
      star (pauli (x, z) i j) * (M1 (vecSplit t s i).1 (vecSplit t s j).1 *
        M2 (vecSplit t s i).2 (vecSplit t s j).2) =
      (∑ i1 : Vec t, ∑ j1 : Vec t, star (pauli ((vecSplit t s x).1, (vecSplit t s z).1) i1 j1) * M1 i1 j1) *
      (∑ i2 : Vec s, ∑ j2 : Vec s, star (pauli ((vecSplit t s x).2, (vecSplit t s z).2) i2 j2) * M2 i2 j2) := by
    rw [← Equiv.sum_comp (vecSplit t s).symm]
    simp_rw [← Equiv.sum_comp (vecSplit t s).symm]
    simp only [Fintype.sum_prod_type]
    have heq : ∀ (i1 j1 : Vec t) (i2 j2 : Vec s),
        star (pauli (x, z) ((vecSplit t s).symm (i1, i2)) ((vecSplit t s).symm (j1, j2))) *
          (M1 i1 j1 * M2 i2 j2) =
        (star (pauli ((vecSplit t s x).1, (vecSplit t s z).1) i1 j1) * M1 i1 j1) *
        (star (pauli ((vecSplit t s x).2, (vecSplit t s z).2) i2 j2) * M2 i2 j2) := by
      intro i1 j1 i2 j2
      rw [pauli_split, (vecSplit t s).apply_symm_apply, (vecSplit t s).apply_symm_apply, star_mul']
      ring
    simp_rw [(vecSplit t s).apply_symm_apply, heq]
    calc
      ∑ i1, ∑ i2, ∑ j1, ∑ j2,
          (star (pauli ((vecSplit t s x).1, (vecSplit t s z).1) i1 j1) * M1 i1 j1) *
          (star (pauli ((vecSplit t s x).2, (vecSplit t s z).2) i2 j2) * M2 i2 j2)
          = ∑ i1, ∑ j1, ∑ i2, ∑ j2, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [hsum]; ring

lemma bell_expansion {m : ℕ} (M : Matrix (Vec m) (Vec m) ℂ) :
    M = ∑ v : PVec m, bellCoeff v M • (((Real.sqrt (2 ^ m : ℝ) : ℂ)⁻¹) • pauli v) := by
  have hcomp : ∀ a b i j : Vec m,
      ∑ v : PVec m, star (pauli v a b) * pauli v i j =
        if a = i ∧ b = j then ((2 ^ m : ℕ) : ℂ) else 0 := by
    intro a b i j
    rw [Fintype.sum_prod_type]
    have hsum_x : ∀ z : Vec m,
        ∑ x : Vec m, star (pauli (x, z) a b) * pauli (x, z) i j =
          if a + b = i + j then sgn (vdot z b) * sgn (vdot z j) else 0 := by
      intro z
      rw [Finset.sum_eq_single (a + b)]
      · simp only [pauli]
        have hab : a = b + (a + b) := by rw [← add_assoc, add_comm b a, add_assoc, vec_add_self, add_zero]
        rw [if_pos hab]
        by_cases hij : i = j + (a + b)
        · have heq : a + b = i + j := by
            have h := congrArg (· + j) hij
            rw [add_comm j (a + b), add_assoc, vec_add_self, add_zero] at h
            exact h.symm
          rw [if_pos hij, if_pos heq, star_mul', sgn_conj, star_pow, Complex.star_def, Complex.conj_I]
          have hI : (-Complex.I) ^ pauliExp (a + b, z) * Complex.I ^ pauliExp (a + b, z) = 1 := by
            rw [← mul_pow, show (-Complex.I) * Complex.I = 1 by simp, one_pow]
          calc
            (-Complex.I) ^ pauliExp (a + b, z) * sgn (vdot z b) *
                (Complex.I ^ pauliExp (a + b, z) * sgn (vdot z j))
                = ((-Complex.I) ^ pauliExp (a + b, z) * Complex.I ^ pauliExp (a + b, z)) *
                    (sgn (vdot z b) * sgn (vdot z j)) := by ring
            _ = sgn (vdot z b) * sgn (vdot z j) := by rw [hI, one_mul]
        · have hne : a + b ≠ i + j := fun h => hij (by
            rw [h, add_comm i j, ← add_assoc, vec_add_self, zero_add])
          rw [if_neg hij, if_neg hne, mul_zero]
      · intro x _ hx
        simp only [pauli]
        have hne : a ≠ b + x := fun h => hx (by
          have h2 := congrArg (b + ·) h
          simp only [← add_assoc, vec_add_self, zero_add, add_comm b a] at h2
          exact h2.symm)
        rw [if_neg hne, star_zero, zero_mul]
      · intro h; exact absurd (mem_univ _) h
    rw [Finset.sum_comm]; simp_rw [hsum_x]
    by_cases heq : a + b = i + j
    · simp_rw [if_pos heq, ← sgn_add, ← vdot_add_right]
      rw [sum_sgn_vdot (b + j)]
      by_cases hbj : b = j
      · have hai : a = i := by
          have h := congrArg (· + b) heq
          simp only [add_assoc, vec_add_self, add_zero, hbj] at h
          simpa [add_assoc, vec_add_self] using h
        rw [if_pos (by rw [hbj, vec_add_self]), if_pos ⟨hai, hbj⟩]
      · rw [if_neg (fun h => hbj (vec_eq_of_add_eq_zero h)), if_neg (by tauto)]
    · simp_rw [if_neg heq, Finset.sum_const_zero]
      rw [if_neg (fun ⟨h1, h2⟩ => heq (by rw [h1, h2]))]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, bellCoeff]
  have h2ne : ((2 ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  calc
    M i j
        = (((2 ^ m : ℕ) : ℂ))⁻¹ * ∑ a : Vec m, ∑ b : Vec m,
            (if a = i ∧ b = j then ((2 ^ m : ℕ) : ℂ) else 0) * M a b := by
              rw [Finset.sum_eq_single i]
              · rw [Finset.sum_eq_single j]
                · simp
                · intro b _ hb; simp [hb]
                · intro h; exact absurd (mem_univ j) h
              · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
              · intro h; exact absurd (mem_univ i) h
    _ = (((2 ^ m : ℕ) : ℂ))⁻¹ * ∑ a : Vec m, ∑ b : Vec m,
          (∑ v : PVec m, star (pauli v a b) * pauli v i j) * M a b := by
            congr 1; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hcomp]
    _ = ∑ v : PVec m, ((Real.sqrt (2 ^ m : ℝ) : ℂ)⁻¹) *
          (∑ a : Vec m, ∑ b : Vec m, star (pauli v a b) * M a b) *
          (((Real.sqrt (2 ^ m : ℝ) : ℂ)⁻¹) * pauli v i j) := by
            have hlhs : (((2 ^ m : ℕ) : ℂ))⁻¹ * ∑ a : Vec m, ∑ b : Vec m,
                (∑ v : PVec m, star (pauli v a b) * pauli v i j) * M a b =
                ∑ v : PVec m, ∑ a : Vec m, ∑ b : Vec m,
                  (((2 ^ m : ℕ) : ℂ))⁻¹ * (star (pauli v a b) * pauli v i j * M a b) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              trans ∑ a, ∑ v, ∑ b, (((2 ^ m : ℕ) : ℂ))⁻¹ * (star (pauli v a b) * pauli v i j * M a b)
              · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              · exact Finset.sum_comm
            rw [hlhs]
            refine Finset.sum_congr rfl fun v _ => ?_
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [← inv_sqrt_two_pow_sq]; ring

lemma bellCoeff_parseval {m : ℕ} (M : Matrix (Vec m) (Vec m) ℂ) :
    ∑ v : PVec m, ‖bellCoeff v M‖ ^ 2 = ∑ i : Vec m, ∑ j : Vec m, ‖M i j‖ ^ 2 := by
  let B : PVec m → Matrix (Vec m) (Vec m) ℂ := fun v => ((Real.sqrt (2 ^ m : ℝ) : ℂ)⁻¹) • pauli v
  have horth : ∀ u v : PVec m, ∑ i : Vec m, ∑ j : Vec m, star (B u i j) * B v i j =
      if u = v then (1 : ℂ) else 0 := by
    intro u v
    have h1 : ∀ i j, star (B u i j) * B v i j =
        (((2 ^ m : ℕ) : ℂ))⁻¹ * (star (pauli u i j) * pauli v i j) := by
      intro i j
      simp only [B, Matrix.smul_apply, smul_eq_mul, star_mul', star_inv₀,
        Complex.star_def, Complex.conj_ofReal, ← inv_sqrt_two_pow_sq]
      ring
    simp_rw [h1, ← Finset.mul_sum, inner_pauli]
    by_cases huv : u = v
    · rw [if_pos huv, if_pos huv, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by positivity))]
    · rw [if_neg huv, if_neg huv, mul_zero]
  have hC : ∑ i : Vec m, ∑ j : Vec m, star (M i j) * M i j =
      ∑ v : PVec m, star (bellCoeff v M) * bellCoeff v M := by
    have hM : ∀ i j, M i j = ∑ v : PVec m, bellCoeff v M * B v i j := fun i j => by
      have := congrFun (congrFun (bell_expansion M) i) j
      simpa [B, Matrix.sum_apply, Matrix.smul_apply] using this
    simp_rw [hM, star_sum, Finset.sum_mul, Finset.mul_sum]
    calc
      ∑ i, ∑ j, ∑ u, ∑ v, star (bellCoeff u M * B u i j) * (bellCoeff v M * B v i j)
          = ∑ i, ∑ u, ∑ j, ∑ v, star (bellCoeff u M * B u i j) * (bellCoeff v M * B v i j) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ u, ∑ i, ∑ j, ∑ v, star (bellCoeff u M * B u i j) * (bellCoeff v M * B v i j) :=
            Finset.sum_comm
      _ = ∑ u, ∑ i, ∑ v, ∑ j, star (bellCoeff u M * B u i j) * (bellCoeff v M * B v i j) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ u, ∑ v, ∑ i, ∑ j, star (bellCoeff u M * B u i j) * (bellCoeff v M * B v i j) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ u, ∑ v, star (bellCoeff u M) * bellCoeff v M *
            (∑ i, ∑ j, star (B u i j) * B v i j) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [star_mul']; ring
      _ = _ := by
            simp_rw [horth]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_eq_single u]
            · simp
            · intro v _ hvu; simp [hvu.symm]
            · intro h; exact absurd (mem_univ u) h
  have hre := congrArg Complex.re hC
  simp only [Complex.re_sum, star_mul_self_re] at hre
  exact hre.symm

lemma bellCoeff_pauli_conj {m : ℕ} (w v : PVec m) (M : Matrix (Vec m) (Vec m) ℂ) :
    bellCoeff v (pauli w * M * pauli w) = sgn (symp w v) * bellCoeff v M := by
  have htr : ∀ A : Matrix (Vec m) (Vec m) ℂ,
      ∑ i : Vec m, ∑ j : Vec m, star (pauli v i j) * A i j = (pauli v * A).trace := by
    intro A
    have h1 : (pauli v * A).trace = ((pauli v)ᴴ * A).trace := by rw [pauli_conjTranspose]
    rw [h1]
    unfold Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply, conjTranspose_apply]
    exact Finset.sum_comm
  unfold bellCoeff
  rw [htr, htr]
  have hcyc : (pauli v * (pauli w * M * pauli w)).trace = (pauli w * pauli v * pauli w * M).trace :=
    calc
      (pauli v * (pauli w * M * pauli w)).trace
          = ((pauli v * pauli w * M) * pauli w).trace := by simp only [Matrix.mul_assoc]
      _ = (pauli w * (pauli v * pauli w * M)).trace := Matrix.trace_mul_comm _ _
      _ = (pauli w * pauli v * pauli w * M).trace := by simp only [Matrix.mul_assoc]
  rw [hcyc, pauli_comm w v, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (pauli v),
    pauli_mul_self, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  ring

lemma pauli_twirl_norm_sq {m : ℕ} (L : Matrix (Vec m) (Vec m) ℂ →ₗ[ℂ] ℂ)
    (M : Matrix (Vec m) (Vec m) ℂ) :
    ((4 ^ m : ℕ) : ℝ)⁻¹ * ∑ w : PVec m, ‖L (pauli w * M * pauli w)‖ ^ 2 =
      ∑ v : PVec m, ‖bellCoeff v M‖ ^ 2 * ‖L (((Real.sqrt (2 ^ m : ℝ) : ℂ)⁻¹) • pauli v)‖ ^ 2 := by
  have horth : ∀ u v : PVec m,
      ∑ w : PVec m, sgn (symp w u) * sgn (symp w v) =
        if u = v then ((4 ^ m : ℕ) : ℂ) else 0 := by
    intro u v
    have h1 : ∀ w : PVec m, sgn (symp w u) * sgn (symp w v) =
        sgn (vdot w.1 (u.2 + v.2)) * sgn (vdot w.2 (u.1 + v.1)) := by
      intro w
      rw [← sgn_add, ← symp_add_right]
      unfold symp; simp only [Prod.fst_add, Prod.snd_add, sgn_add]
    simp_rw [h1]
    rw [Fintype.sum_prod_type]
    change ∑ w1 : Vec m, ∑ w2 : Vec m, sgn (vdot w1 (u.2 + v.2)) * sgn (vdot w2 (u.1 + v.1)) = _
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_sgn_vdot]
    by_cases huv : u = v
    · subst huv
      simp [vec_add_self, show (4 ^ m : ℕ) = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num]
    · rw [if_neg huv]
      by_cases h2 : u.2 + v.2 = 0
      · have h1ne : u.1 + v.1 ≠ 0 := fun h =>
          huv (Prod.ext (vec_eq_of_add_eq_zero h) (vec_eq_of_add_eq_zero h2))
        simp [h1ne]
      · simp [h2]
  have hC : ∑ w : PVec m, star (L (pauli w * M * pauli w)) * L (pauli w * M * pauli w) =
      ((4 ^ m : ℕ) : ℂ) * ∑ v : PVec m,
        star (bellCoeff v M * L (((Real.sqrt (2 ^ m : ℝ) : ℂ)⁻¹) • pauli v)) *
        (bellCoeff v M * L (((Real.sqrt (2 ^ m : ℝ) : ℂ)⁻¹) • pauli v)) := by
    have hexp : ∀ w : PVec m, L (pauli w * M * pauli w) =
        ∑ v : PVec m, sgn (symp w v) * (bellCoeff v M * L (((Real.sqrt (2 ^ m : ℝ) : ℂ)⁻¹) • pauli v)) := by
      intro w
      conv_lhs => rw [bell_expansion (pauli w * M * pauli w)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [map_smul, smul_eq_mul, bellCoeff_pauli_conj, mul_assoc]
    simp_rw [hexp, star_sum, Finset.sum_mul, Finset.mul_sum]
    calc
      ∑ w, ∑ u, ∑ v, star (sgn (symp w u) * _) * (sgn (symp w v) * _)
          = ∑ u, ∑ w, ∑ v, star (sgn (symp w u) * _) * (sgn (symp w v) * _) := Finset.sum_comm
      _ = ∑ u, ∑ v, ∑ w, star (sgn (symp w u) * _) * (sgn (symp w v) * _) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ u, ∑ v, (∑ w, sgn (symp w u) * sgn (symp w v)) *
            (star (bellCoeff u M * L (((Real.sqrt (2 ^ m : ℝ) : ℂ)⁻¹) • pauli u)) *
              (bellCoeff v M * L (((Real.sqrt (2 ^ m : ℝ) : ℂ)⁻¹) • pauli v))) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun w _ => by rw [star_mul', sgn_conj]; ring
      _ = _ := by
            simp_rw [horth]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_eq_single u]
            · simp
            · intro v _ hvu; simp [hvu.symm]
            · intro h; exact absurd (mem_univ u) h
  have hre := congrArg Complex.re hC
  have hreL : (∑ w : PVec m, star (L (pauli w * M * pauli w)) * L (pauli w * M * pauli w)).re =
      ∑ w : PVec m, ‖L (pauli w * M * pauli w)‖ ^ 2 := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun w _ => star_mul_self_re _
  have hreR : (((4 ^ m : ℕ) : ℂ) * ∑ v : PVec m,
        star (bellCoeff v M * L (((Real.sqrt (2 ^ m : ℝ) : ℂ)⁻¹) • pauli v)) *
        (bellCoeff v M * L (((Real.sqrt (2 ^ m : ℝ) : ℂ)⁻¹) • pauli v))).re =
      ((4 ^ m : ℕ) : ℝ) * ∑ v : PVec m,
        ‖bellCoeff v M‖ ^ 2 * ‖L (((Real.sqrt (2 ^ m : ℝ) : ℂ)⁻¹) • pauli v)‖ ^ 2 := by
    rw [show (((4 ^ m : ℕ) : ℂ)) = ((((4 ^ m : ℕ) : ℝ) : ℂ)) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [star_mul_self_re, norm_mul, mul_pow]
  rw [hreL, hreR] at hre
  have h4ne : ((4 ^ m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  rw [hre, inv_mul_cancel_left₀ h4ne]


/-! ### Part 3: Distillation protocol, multi-copy sequential composition, and H3 assembly -/

/-- `Protocol` preserves zero amplitudes. -/
lemma proto_zero {t : ℝ} {d n : ℕ} {f : Amplitude → ℝ} (hf : Protocol t d n f) :
    f (fun _ _ => 0) = 0 := by
  have h := proto_smul hf 0 (fun _ _ => 0)
  simpa using h

/-- General instrument induced by an injection into `(outcome, output)` with explicit partial inverse. -/
def injInstrument (e : ℕ → ℕ × ℕ) (inv : ℕ → ℕ → Option ℕ)
    (hinv : ∀ r a i, inv r a = some i ↔ e i = (r, a)) : Instrument where
  entry r a i := if inv r a = some i then 1 else 0
  complete i j := by
    refine (hasSum_ite_eq (e i) (if i = j then (1 : ℂ) else 0)).congr_fun fun z => ?_
    by_cases hi : inv z.1 z.2 = some i <;> by_cases hj : inv z.1 z.2 = some j
    · have hei : e i = z := (hinv z.1 z.2 i).mp hi
      have hij : i = j := Option.some.inj (hi.symm.trans hj)
      rw [if_pos hi, if_pos hj, if_pos hij, hei.symm, if_pos rfl, star_one, mul_one]
    · have hei : e i = z := (hinv z.1 z.2 i).mp hi
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp [hi, hj, hij]
    · have hne : z ≠ e i := fun h => hi ((hinv z.1 z.2 i).mpr h.symm)
      have hij : j ≠ i := fun h => hi (h ▸ hj)
      simp [hi, hj, hne, hij]
    · have hne : z ≠ e i := fun h => hi ((hinv z.1 z.2 i).mpr h.symm)
      simp [hi, hj, hne]

lemma onAlice_injInstrument (e : ℕ → ℕ × ℕ) (inv : ℕ → ℕ → Option ℕ)
    (hinv : ∀ r a i, inv r a = some i ↔ e i = (r, a)) (r : ℕ) (ψ : Amplitude) (a b : ℕ) :
    onAlice (injInstrument e inv hinv) r ψ a b =
      match inv r a with
      | some i => ψ i b
      | none => 0 := by
  unfold onAlice injInstrument
  cases h : inv r a with
  | none =>
    simp [h]
  | some i =>
    rw [tsum_eq_single i]
    · simp [h]
    · intro j hj; simp [h, hj.symm]

lemma onBob_injInstrument (e : ℕ → ℕ × ℕ) (inv : ℕ → ℕ → Option ℕ)
    (hinv : ∀ r a i, inv r a = some i ↔ e i = (r, a)) (r : ℕ) (ψ : Amplitude) (a b : ℕ) :
    onBob (injInstrument e inv hinv) r ψ a b =
      match inv r b with
      | some i => ψ a i
      | none => 0 := by
  unfold onBob injInstrument
  cases h : inv r b with
  | none =>
    simp [h]
  | some i =>
    rw [tsum_eq_single i]
    · simp [h]
    · intro j hj; simp [h, hj.symm]

/-- Single-outcome unitary permutation instrument from `σ : ℕ ≃ ℕ`. -/
def equivInstrument (σ : ℕ ≃ ℕ) : Instrument :=
  injInstrument (fun i => (0, σ i)) (fun r a => if r = 0 then some (σ.symm a) else none) (by
    intro r a i
    by_cases hr : r = 0
    · subst hr
      simp only [ite_true, Option.some.injEq, Prod.mk.injEq, true_and]
      exact ⟨fun h => by rw [← h, σ.apply_symm_apply], fun h => by rw [← h, σ.symm_apply_apply]⟩
    · simp [hr, Ne.symm hr])

lemma onAlice_equivInstrument_zero (σ : ℕ ≃ ℕ) (ψ : Amplitude) :
    onAlice (equivInstrument σ) 0 ψ = fun a b => ψ (σ.symm a) b := by
  ext a b; simp [equivInstrument, onAlice_injInstrument]

lemma onAlice_equivInstrument_ne (σ : ℕ ≃ ℕ) {r : ℕ} (hr : r ≠ 0) (ψ : Amplitude) :
    onAlice (equivInstrument σ) r ψ = fun _ _ => 0 := by
  ext a b; simp [equivInstrument, onAlice_injInstrument, hr]

lemma onBob_equivInstrument_zero (σ : ℕ ≃ ℕ) (ψ : Amplitude) :
    onBob (equivInstrument σ) 0 ψ = fun a b => ψ a (σ.symm b) := by
  ext a b; simp [equivInstrument, onBob_injInstrument]

lemma onBob_equivInstrument_ne (σ : ℕ ≃ ℕ) {r : ℕ} (hr : r ≠ 0) (ψ : Amplitude) :
    onBob (equivInstrument σ) r ψ = fun _ _ => 0 := by
  ext a b; simp [equivInstrument, onBob_injInstrument, hr]

/-- Embed a finite `2^m × 2^m` matrix on `Vec m` into an `Amplitude`. -/
noncomputable def ampOfMat {m : ℕ} (χ : Matrix (Vec m) (Vec m) ℂ) : Amplitude :=
  fun a b => if a < 2 ^ m ∧ b < 2 ^ m then χ (finToVec a) (finToVec b) else 0

lemma ampOfMat_add {m : ℕ} (A B : Matrix (Vec m) (Vec m) ℂ) :
    ampOfMat (A + B) = fun a b => ampOfMat A a b + ampOfMat B a b := by
  ext a b; unfold ampOfMat; split_ifs <;> simp

lemma ampOfMat_smul {m : ℕ} (c : ℂ) (A : Matrix (Vec m) (Vec m) ℂ) :
    ampOfMat (c • A) = fun a b => c * ampOfMat A a b := by
  ext a b; unfold ampOfMat; split_ifs <;> simp

lemma L2_ampOfMat {m : ℕ} (χ : Matrix (Vec m) (Vec m) ℂ) : L2 (ampOfMat χ) := by
  refine summable_of_ne_finset_zero (s := Finset.range (2 ^ m) ×ˢ Finset.range (2 ^ m)) fun z hz => ?_
  simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hz
  have hlt : ¬ (z.1 < 2 ^ m ∧ z.2 < 2 ^ m) := by omega
  simp [ampOfMat, hlt]

lemma normSq_ampOfMat {m : ℕ} (χ : Matrix (Vec m) (Vec m) ℂ) :
    normSq (ampOfMat χ) = ∑ i : Vec m, ∑ j : Vec m, ‖χ i j‖ ^ 2 := by
  unfold normSq
  rw [tsum_eq_sum (s := Finset.range (2 ^ m) ×ˢ Finset.range (2 ^ m)) (fun z hz => by
    simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hz
    have hlt : ¬ (z.1 < 2 ^ m ∧ z.2 < 2 ^ m) := by omega
    simp [ampOfMat, hlt])]
  rw [Finset.sum_product]
  have h1 : ∑ a ∈ Finset.range (2 ^ m), ∑ b ∈ Finset.range (2 ^ m), ‖ampOfMat χ a b‖ ^ 2 =
      ∑ a : Fin (2 ^ m), ∑ b : Fin (2 ^ m), ‖χ (finToVec a.val) (finToVec b.val)‖ ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun a => ∑ b : Fin (2 ^ m), ‖χ (finToVec a) (finToVec b.val)‖ ^ 2) (2 ^ m)]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Fin.sum_univ_eq_sum_range (fun b => ‖χ (finToVec a) (finToVec b)‖ ^ 2) (2 ^ m)]
    refine Finset.sum_congr rfl fun b hb => ?_
    simp [ampOfMat, Finset.mem_range.mp ha, Finset.mem_range.mp hb]
  rw [h1]
  rw [← (vecEquivFin m).sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (vecEquivFin m).sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [vecEquivFin, finToVec_vecToFinVal]

lemma normSq_ampOfMat_pauli_basis {m : ℕ} (v : PVec m) :
    normSq (ampOfMat (((Real.sqrt (2 ^ m : ℝ) : ℂ)⁻¹) • pauli v)) = 1 := by
  rw [normSq_ampOfMat, ← bellCoeff_parseval]
  simp_rw [bellCoeff_pauli_basis]
  rw [Finset.sum_eq_single v]
  · simp
  · intro u _ huv; simp [huv]
  · intro h; exact absurd (mem_univ v) h

/-- Single-outcome unitary instrument acting as `U` on `{0, ..., 2^m - 1}` and identity elsewhere. -/
noncomputable def finMatInstrument {m : ℕ} (U : Matrix (Vec m) (Vec m) ℂ) (hU : Uᴴ * U = 1) :
    Instrument where
  entry r a i :=
    if r = 0 then
      if a < 2 ^ m ∧ i < 2 ^ m then U (finToVec a) (finToVec i)
      else if a = i ∧ ¬ (i < 2 ^ m) then 1 else 0
    else 0
  complete i j := by
    have hfin : HasSum
        (fun z : ℕ × ℕ => star (if z.1 = 0 then
          if z.2 < 2 ^ m ∧ i < 2 ^ m then U (finToVec z.2) (finToVec i)
          else if z.2 = i ∧ ¬ (i < 2 ^ m) then (1 : ℂ) else 0 else 0) *
          (if z.1 = 0 then
          if z.2 < 2 ^ m ∧ j < 2 ^ m then U (finToVec z.2) (finToVec j)
          else if z.2 = j ∧ ¬ (j < 2 ^ m) then (1 : ℂ) else 0 else 0))
        (if i = j then (1 : ℂ) else 0) := by
      by_cases hi : i < 2 ^ m <;> by_cases hj : j < 2 ^ m
      · refine (hasSum_sum_of_ne_finset_zero
          (s := ({0} : Finset ℕ) ×ˢ Finset.range (2 ^ m)) fun z hz => ?_).congr_fun (fun _ => rfl)
          |>.trans_eq ?_
        · simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_range, not_and_or,
            not_lt] at hz
          rcases hz with h0 | ha
          · simp [h0]
          · simp [not_lt.mpr ha, hi, hj]
        · simp only [Finset.sum_product, Finset.sum_singleton, ite_true, hi, hj, and_true]
          have hsum : ∑ a ∈ Finset.range (2 ^ m), star (U (finToVec a) (finToVec i)) * U (finToVec a) (finToVec j) =
              (Uᴴ * U) (finToVec i) (finToVec j) := by
            rw [← Fin.sum_univ_eq_sum_range (fun a => star (U (finToVec a) (finToVec i)) * U (finToVec a) (finToVec j)) (2 ^ m)]
            rw [← (vecEquivFin m).sum_comp]
            simp only [Matrix.mul_apply, conjTranspose_apply, vecEquivFin, Equiv.coe_fn_mk, finToVec_vecToFinVal]
          have hsum2 : ∑ a ∈ Finset.range (2 ^ m),
              star (if a < 2 ^ m then U (finToVec a) (finToVec i)
                    else if a = i ∧ ¬ True then (1 : ℂ) else 0) *
                (if a < 2 ^ m then U (finToVec a) (finToVec j)
                 else if a = j ∧ ¬ True then (1 : ℂ) else 0) =
              (Uᴴ * U) (finToVec i) (finToVec j) := by
            rw [← hsum]
            exact Finset.sum_congr rfl fun a ha => by simp [Finset.mem_range.mp ha]
          rw [hsum2, hU, Matrix.one_apply]
          have heq : (finToVec i : Vec m) = finToVec j ↔ i = j :=
            ⟨fun h => by have := congrArg vecToFinVal h; rwa [vecToFinVal_finToVec hi, vecToFinVal_finToVec hj] at this,
             fun h => by rw [h]⟩
          simp [heq]
      · refine hasSum_zero.congr_fun (fun z => ?_) |>.trans_eq (by simp [show i ≠ j by omega])
        by_cases h0 : z.1 = 0
        · by_cases ha : z.2 < 2 ^ m
          · have hzj : z.2 ≠ j := by omega
            simp [h0, hi, hj, ha, hzj]
          · have hzj : z.2 = j ∨ z.2 ≠ j := eq_or_ne _ _
            rcases hzj with hzj | hzj <;> simp [h0, hi, hj, ha, hzj]
        · simp [h0]
      · refine hasSum_zero.congr_fun (fun z => ?_) |>.trans_eq (by simp [show i ≠ j by omega])
        by_cases h0 : z.1 = 0
        · by_cases ha : z.2 < 2 ^ m
          · have hzi : z.2 ≠ i := by omega
            simp [h0, hi, hj, ha, hzi]
          · have hzi : z.2 = i ∨ z.2 ≠ i := eq_or_ne _ _
            rcases hzi with hzi | hzi <;> simp [h0, hi, hj, ha, hzi]
        · simp [h0]
      · have hhs := hasSum_ite_eq ((0, i) : ℕ × ℕ) (if i = j then (1 : ℂ) else 0)
        refine hhs.congr_fun fun z => ?_
        by_cases h0 : z.1 = 0
        · by_cases hai : z.2 = i
          · have : z = (0, i) := Prod.ext h0 hai
            subst this; by_cases hij : i = j <;> simp [hi, hj, hij]
          · have hne : z ≠ (0, i) := fun h => hai (congrArg Prod.snd h)
            simp [h0, hi, hj, hai, hne]
        · have hne : z ≠ (0, i) := fun h => h0 (congrArg Prod.fst h)
          simp [h0, hne]
    exact hfin

private lemma conj_unitary {m : ℕ} {U : Matrix (Vec m) (Vec m) ℂ} (hU : Uᴴ * U = 1) :
    (U.map star)ᴴ * (U.map star) = 1 := by
  ext i j
  have h := congrArg star (congrFun (congrFun hU i) j)
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.map_apply, star_star, star_sum, star_mul',
    Matrix.one_apply] at h ⊢
  rw [show (if i = j then (1 : ℂ) else 0) = star (if i = j then (1 : ℂ) else 0) by split_ifs <;> simp, ← h]

lemma onAlice_finMat_zero {m : ℕ} (U : Matrix (Vec m) (Vec m) ℂ) (hU : Uᴴ * U = 1)
    (χ : Matrix (Vec m) (Vec m) ℂ) :
    onAlice (finMatInstrument U hU) 0 (ampOfMat χ) = ampOfMat (U * χ) := by
  ext a b
  unfold onAlice finMatInstrument ampOfMat
  by_cases ha : a < 2 ^ m <;> by_cases hb : b < 2 ^ m
  · simp only [ite_true, ha, hb, and_true, true_and]
    rw [tsum_eq_sum (s := Finset.range (2 ^ m)) (fun i hi => by
      simp [show ¬ i < 2 ^ m by exact fun h => hi (Finset.mem_range.mpr h)])]
    calc ∑ i ∈ Finset.range (2 ^ m),
            (if i < 2 ^ m then U (finToVec a) (finToVec i) else if a = i ∧ ¬ i < 2 ^ m then 1 else 0) *
              (if i < 2 ^ m then χ (finToVec i) (finToVec b) else 0)
        = ∑ i ∈ Finset.range (2 ^ m), U (finToVec a) (finToVec i) * χ (finToVec i) (finToVec b) :=
            Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]
      _ = ∑ i : Fin (2 ^ m), U (finToVec a) (finToVec i.val) * χ (finToVec i.val) (finToVec b) :=
            (Fin.sum_univ_eq_sum_range (fun i => U (finToVec a) (finToVec i) * χ (finToVec i) (finToVec b)) (2 ^ m)).symm
      _ = ∑ j : Vec m, U (finToVec a) j * χ j (finToVec b) := by
            rw [← (vecEquivFin m).sum_comp]
            refine Finset.sum_congr rfl fun j _ => by simp [vecEquivFin, finToVec_vecToFinVal]
      _ = (U * χ) (finToVec a) (finToVec b) := Matrix.mul_apply.symm
  · simp [ha, hb]
  · simp only [ha, hb, false_and, and_false, ite_false]
    rw [show (fun i : ℕ => _) = fun _ => (0 : ℂ) from funext fun i => by by_cases hi : i < 2 ^ m <;> simp [hi, ha]]
    simp
  · simp only [ha, hb, false_and, and_false, ite_false]
    rw [show (fun i : ℕ => _) = fun _ => (0 : ℂ) from funext fun i => by by_cases hi : i < 2 ^ m <;> simp [hi, ha]]
    simp

lemma onAlice_finMat_ne {m : ℕ} (U : Matrix (Vec m) (Vec m) ℂ) (hU : Uᴴ * U = 1)
    {r : ℕ} (hr : r ≠ 0) (ψ : Amplitude) :
    onAlice (finMatInstrument U hU) r ψ = fun _ _ => 0 := by
  ext a b; simp [onAlice, finMatInstrument, hr]

lemma onBob_finMat_conj_zero {m : ℕ} (U : Matrix (Vec m) (Vec m) ℂ) (hU : Uᴴ * U = 1)
    (χ : Matrix (Vec m) (Vec m) ℂ) :
    onBob (finMatInstrument (U.map star) (conj_unitary hU)) 0 (ampOfMat χ) = ampOfMat (χ * Uᴴ) := by
  ext a b
  unfold onBob finMatInstrument ampOfMat
  by_cases ha : a < 2 ^ m <;> by_cases hb : b < 2 ^ m
  · simp only [ite_true, ha, hb, and_true, true_and]
    rw [tsum_eq_sum (s := Finset.range (2 ^ m)) (fun i hi => by
      simp [show ¬ i < 2 ^ m by exact fun h => hi (Finset.mem_range.mpr h)])]
    calc ∑ i ∈ Finset.range (2 ^ m),
            (if i < 2 ^ m then (U.map star) (finToVec b) (finToVec i) else if b = i ∧ ¬ i < 2 ^ m then 1 else 0) *
              (if i < 2 ^ m then χ (finToVec a) (finToVec i) else 0)
        = ∑ i ∈ Finset.range (2 ^ m), χ (finToVec a) (finToVec i) * Uᴴ (finToVec i) (finToVec b) :=
            Finset.sum_congr rfl fun i hi => by
              simp only [Finset.mem_range.mp hi, ite_true, Matrix.map_apply, conjTranspose_apply, mul_comm]
      _ = ∑ i : Fin (2 ^ m), χ (finToVec a) (finToVec i.val) * Uᴴ (finToVec i.val) (finToVec b) :=
            (Fin.sum_univ_eq_sum_range (fun i => χ (finToVec a) (finToVec i) * Uᴴ (finToVec i) (finToVec b)) (2 ^ m)).symm
      _ = ∑ j : Vec m, χ (finToVec a) j * Uᴴ j (finToVec b) := by
            rw [← (vecEquivFin m).sum_comp]
            refine Finset.sum_congr rfl fun j _ => by simp [vecEquivFin, finToVec_vecToFinVal]
      _ = (χ * Uᴴ) (finToVec a) (finToVec b) := Matrix.mul_apply.symm
  · simp only [ha, hb, false_and, and_false, ite_false]
    rw [show (fun i : ℕ => _) = fun _ => (0 : ℂ) from funext fun i => by by_cases hi : i < 2 ^ m <;> simp [hi, hb]]
    simp
  · simp [ha, hb]
  · simp only [ha, hb, false_and, and_false, ite_false]
    rw [show (fun i : ℕ => _) = fun _ => (0 : ℂ) from funext fun i => by by_cases hi : i < 2 ^ m <;> simp [hi, hb]]
    simp

lemma onBob_finMat_conj_zero' {m : ℕ} (U : Matrix (Vec m) (Vec m) ℂ) (hU : Uᴴ * U = 1)
    (χ : Matrix (Vec m) (Vec m) ℂ) :
    onBob (finMatInstrument (U.map (starRingEnd ℂ)) (conj_unitary hU)) 0 (ampOfMat χ) = ampOfMat (χ * Uᴴ) :=
  onBob_finMat_conj_zero U hU χ

lemma onBob_finMat_ne {m : ℕ} (U : Matrix (Vec m) (Vec m) ℂ) (hU : Uᴴ * U = 1)
    {r : ℕ} (hr : r ≠ 0) (ψ : Amplitude) :
    onBob (finMatInstrument U hU) r ψ = fun _ _ => 0 := by
  ext a b; simp [onBob, finMatInstrument, hr]

/-- Equivalence `PVec m ≃ Fin (4 ^ m)`. -/
def pvecEquivFin (m : ℕ) : PVec m ≃ Fin (4 ^ m) :=
  ((vecEquivFin m).prodCongr (vecEquivFin m)).trans
    (finProdFinEquiv.trans (finCongr (by rw [← mul_pow]; norm_num)))

/-- Public Pauli twirl instrument on Alice's `m` qubits. -/
noncomputable def twirlInstrument (m : ℕ) : Instrument where
  entry r a i :=
    if hr : r < 4 ^ m then
      ((Real.sqrt (4 ^ m : ℝ) : ℂ)⁻¹) *
        (if a < 2 ^ m ∧ i < 2 ^ m then pauli ((pvecEquivFin m).symm ⟨r, hr⟩) (finToVec a) (finToVec i)
         else if a = i ∧ ¬ (i < 2 ^ m) then 1 else 0)
    else 0
  complete i j := by
    have hunit : ∀ w : PVec m, (pauli w)ᴴ * pauli w = 1 := fun w => by
      rw [pauli_conjTranspose, pauli_mul_self]
    have hc : ((Real.sqrt (4 ^ m : ℝ) : ℂ)⁻¹) * ((Real.sqrt (4 ^ m : ℝ) : ℂ)⁻¹) =
        (((4 ^ m : ℕ) : ℂ))⁻¹ := by
      have hp : (0 : ℝ) < (4 ^ m : ℝ) := by positivity
      rw [← mul_inv]; congr 1
      have hs := Real.mul_self_sqrt hp.le
      exact_mod_cast hs
    have hfin := hasSum_sum_of_ne_finset_zero
      (s := Finset.range (4 ^ m) ×ˢ (Finset.range (2 ^ m) ∪ {i}))
      (L := SummationFilter.unconditional (ℕ × ℕ))
      (f := fun z : ℕ × ℕ =>
        star (if hr : z.1 < 4 ^ m then ((Real.sqrt (4 ^ m : ℝ) : ℂ)⁻¹) *
          (if z.2 < 2 ^ m ∧ i < 2 ^ m then pauli ((pvecEquivFin m).symm ⟨z.1, hr⟩) (finToVec z.2) (finToVec i)
           else if z.2 = i ∧ ¬ (i < 2 ^ m) then 1 else 0) else 0) *
        (if hr : z.1 < 4 ^ m then ((Real.sqrt (4 ^ m : ℝ) : ℂ)⁻¹) *
          (if z.2 < 2 ^ m ∧ j < 2 ^ m then pauli ((pvecEquivFin m).symm ⟨z.1, hr⟩) (finToVec z.2) (finToVec j)
           else if z.2 = j ∧ ¬ (j < 2 ^ m) then 1 else 0) else 0))
      (fun z hz => by
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_union, Finset.mem_singleton,
          not_and_or, not_or, not_lt] at hz
        rcases hz with hr | ⟨ha, hai⟩
        · simp [not_lt.mpr hr]
        · simp [not_lt.mpr ha, hai])
    refine hfin.trans_eq ?_
    rw [Finset.sum_product]
    have hrow_sum : ∀ r ∈ Finset.range (4 ^ m),
        ∑ a ∈ (Finset.range (2 ^ m) ∪ {i}),
          star (if hr : r < 4 ^ m then ((Real.sqrt (4 ^ m : ℝ) : ℂ)⁻¹) *
            (if a < 2 ^ m ∧ i < 2 ^ m then pauli ((pvecEquivFin m).symm ⟨r, hr⟩) (finToVec a) (finToVec i)
             else if a = i ∧ ¬ (i < 2 ^ m) then 1 else 0) else 0) *
          (if hr : r < 4 ^ m then ((Real.sqrt (4 ^ m : ℝ) : ℂ)⁻¹) *
            (if a < 2 ^ m ∧ j < 2 ^ m then pauli ((pvecEquivFin m).symm ⟨r, hr⟩) (finToVec a) (finToVec j)
             else if a = j ∧ ¬ (j < 2 ^ m) then 1 else 0) else 0) =
        (((4 ^ m : ℕ) : ℂ))⁻¹ * (if i = j then 1 else 0) := by
      intro r hr
      have hrl := Finset.mem_range.mp hr
      let w := (pvecEquivFin m).symm ⟨r, hrl⟩
      have hpull : ∀ a : ℕ,
          star (if hr' : r < 4 ^ m then ((Real.sqrt (4 ^ m : ℝ) : ℂ)⁻¹) *
            (if a < 2 ^ m ∧ i < 2 ^ m then pauli ((pvecEquivFin m).symm ⟨r, hr'⟩) (finToVec a) (finToVec i)
             else if a = i ∧ ¬ (i < 2 ^ m) then 1 else 0) else 0) *
          (if hr' : r < 4 ^ m then ((Real.sqrt (4 ^ m : ℝ) : ℂ)⁻¹) *
            (if a < 2 ^ m ∧ j < 2 ^ m then pauli ((pvecEquivFin m).symm ⟨r, hr'⟩) (finToVec a) (finToVec j)
             else if a = j ∧ ¬ (j < 2 ^ m) then 1 else 0) else 0) =
          (((4 ^ m : ℕ) : ℂ))⁻¹ *
            (star (if a < 2 ^ m ∧ i < 2 ^ m then pauli w (finToVec a) (finToVec i)
                   else if a = i ∧ ¬ (i < 2 ^ m) then (1 : ℂ) else 0) *
             (if a < 2 ^ m ∧ j < 2 ^ m then pauli w (finToVec a) (finToVec j)
              else if a = j ∧ ¬ (j < 2 ^ m) then (1 : ℂ) else 0)) := by
        intro a
        simp only [dif_pos hrl, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, w]
        rw [← hc]; ring
      simp_rw [hpull, ← Finset.mul_sum]
      congr 1
      have hcomp := (finMatInstrument (pauli w) (hunit w)).complete i j
      rw [← hcomp.tsum_eq]
      rw [tsum_eq_sum (s := ({0} : Finset ℕ) ×ˢ (Finset.range (2 ^ m) ∪ {i})) fun z hz => by
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_union, Finset.mem_range,
          not_and_or, not_or, not_lt] at hz
        rcases hz with h0 | ⟨ha, hai⟩
        · simp [finMatInstrument, h0]
        · simp [finMatInstrument, not_lt.mpr ha, hai]]
      rw [Finset.sum_product, Finset.sum_singleton]
      simp [finMatInstrument]
    rw [Finset.sum_congr rfl hrow_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by positivity)), one_mul]

lemma onAlice_twirl_lt {m r : ℕ} (hr : r < 4 ^ m) (χ : Matrix (Vec m) (Vec m) ℂ) :
    onAlice (twirlInstrument m) r (ampOfMat χ) =
      fun a b => ((Real.sqrt (4 ^ m : ℝ) : ℂ)⁻¹) *
        ampOfMat (pauli ((pvecEquivFin m).symm ⟨r, hr⟩) * χ) a b := by
  have hunit : (pauli ((pvecEquivFin m).symm ⟨r, hr⟩))ᴴ * pauli ((pvecEquivFin m).symm ⟨r, hr⟩) = 1 := by
    rw [pauli_conjTranspose, pauli_mul_self]
  rw [← onAlice_finMat_zero _ hunit χ]
  ext a b; unfold onAlice twirlInstrument finMatInstrument
  have heq : (fun i =>
      (if hr' : r < 4 ^ m then ((Real.sqrt (4 ^ m : ℝ) : ℂ)⁻¹) *
        (if a < 2 ^ m ∧ i < 2 ^ m then pauli ((pvecEquivFin m).symm ⟨r, hr'⟩) (finToVec a) (finToVec i)
         else if a = i ∧ ¬ i < 2 ^ m then 1 else 0) else 0) * ampOfMat χ i b) =
      fun i => ((Real.sqrt (4 ^ m : ℝ) : ℂ)⁻¹) *
        ((if 0 = 0 then
          if a < 2 ^ m ∧ i < 2 ^ m then pauli ((pvecEquivFin m).symm ⟨r, hr⟩) (finToVec a) (finToVec i)
          else if a = i ∧ ¬ i < 2 ^ m then 1 else 0 else 0) * ampOfMat χ i b) := by
    ext i; simp [dif_pos hr, mul_assoc]
  rw [heq, tsum_mul_left]

lemma onAlice_twirl_ge {m r : ℕ} (hr : ¬ r < 4 ^ m) (ψ : Amplitude) :
    onAlice (twirlInstrument m) r ψ = fun _ _ => 0 := by
  ext a b; simp [onAlice, twirlInstrument, dif_neg hr]

/-- Measure the last `s` qubits in the computational basis (outcome `r < 2^s`), retaining the first `t` qubits. -/
def measSacInstrument (t s : ℕ) : Instrument :=
  injInstrument
    (fun i =>
      if i < 2 ^ (t + s) then
        (vecToFinVal (vecSplit t s (finToVec i)).2, vecToFinVal (vecSplit t s (finToVec i)).1)
      else (0, 2 ^ t + i))
    (fun r a =>
      if r < 2 ^ s ∧ a < 2 ^ t then
        some (vecToFinVal ((vecSplit t s).symm (finToVec a, finToVec r)))
      else if r = 0 ∧ 2 ^ t + 2 ^ (t + s) ≤ a then
        some (a - 2 ^ t)
      else none)
    (by
      intro r a i
      by_cases h1 : r < 2 ^ s ∧ a < 2 ^ t
      · rw [if_pos h1, Option.some.injEq]
        by_cases hi : i < 2 ^ (t + s)
        · rw [if_pos hi, Prod.mk.injEq]
          constructor
          · intro h
            subst h
            rw [finToVec_vecToFinVal, (vecSplit t s).apply_symm_apply,
              vecToFinVal_finToVec h1.1, vecToFinVal_finToVec h1.2]
            exact ⟨rfl, rfl⟩
          · rintro ⟨hr, ha⟩
            have h2 := congrArg (finToVec : ℕ → Vec s) hr
            have h1' := congrArg (finToVec : ℕ → Vec t) ha
            rw [finToVec_vecToFinVal] at h2 h1'
            have hp : (finToVec a, finToVec r) = vecSplit t s (finToVec i) := Prod.ext h1'.symm h2.symm
            have hsym := (vecSplit t s).symm_apply_eq.mpr hp
            have hval := congrArg (vecToFinVal : Vec (t + s) → ℕ) hsym
            exact hval.trans (vecToFinVal_finToVec hi)
        · rw [if_neg hi, Prod.mk.injEq]
          constructor
          · intro h
            have := vecToFinVal_lt ((vecSplit t s).symm (finToVec a, finToVec r))
            omega
          · rintro ⟨_, ha⟩; omega
      · rw [if_neg h1]
        by_cases h2 : r = 0 ∧ 2 ^ t + 2 ^ (t + s) ≤ a
        · rw [if_pos h2, Option.some.injEq]
          by_cases hi : i < 2 ^ (t + s)
          · rw [if_pos hi, Prod.mk.injEq]
            constructor
            · intro h; omega
            · rintro ⟨hr, ha⟩
              have := vecToFinVal_lt (vecSplit t s (finToVec i)).1
              have h2t : 0 < 2 ^ t := by positivity
              have h2ts : 0 < 2 ^ (t + s) := by positivity
              have hage := h2.2
              omega
          · rw [if_neg hi, Prod.mk.injEq]
            constructor
            · intro h; exact ⟨h2.1.symm, by rw [← h]; exact Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right _ _) h2.2)⟩
            · rintro ⟨_, ha⟩; have hage := h2.2; omega
        · rw [if_neg h2]
          by_cases hi : i < 2 ^ (t + s)
          · rw [if_pos hi, Prod.mk.injEq]; simp only [reduceCtorEq, false_iff]
            rintro ⟨hr, ha⟩
            exact h1 ⟨hr ▸ vecToFinVal_lt _, ha ▸ vecToFinVal_lt _⟩
          · rw [if_neg hi, Prod.mk.injEq]; simp only [reduceCtorEq, false_iff]
            rintro ⟨hr, ha⟩
            exact h2 ⟨hr.symm, by omega⟩)

/-- Slice a `(t+s)`-qubit matrix on fixed second-register basis states `(a2, b2)`. -/
def sliceMat (t s : ℕ) (a2 b2 : Vec s) (χ : Matrix (Vec (t + s)) (Vec (t + s)) ℂ) :
    Matrix (Vec t) (Vec t) ℂ :=
  fun i1 j1 => χ ((vecSplit t s).symm (i1, a2)) ((vecSplit t s).symm (j1, b2))

lemma onAlice_bob_measSac (t s r1 r2 : ℕ) (hr1 : r1 < 2 ^ s) (hr2 : r2 < 2 ^ s)
    (χ : Matrix (Vec (t + s)) (Vec (t + s)) ℂ) :
    onBob (measSacInstrument t s) r2 (onAlice (measSacInstrument t s) r1 (ampOfMat χ)) =
      ampOfMat (sliceMat t s (finToVec r1) (finToVec r2) χ) := by
  ext a b
  rw [measSacInstrument, onBob_injInstrument]
  by_cases hb : b < 2 ^ t
  · rw [if_pos ⟨hr2, hb⟩]; dsimp only
    rw [onAlice_injInstrument]
    by_cases ha : a < 2 ^ t
    · rw [if_pos ⟨hr1, ha⟩]
      have hlt1 := vecToFinVal_lt ((vecSplit t s).symm (finToVec a, finToVec r1))
      have hlt2 := vecToFinVal_lt ((vecSplit t s).symm (finToVec b, finToVec r2))
      simp only [ampOfMat, ha, hb, hlt1, hlt2, and_self, ite_true, finToVec_vecToFinVal, sliceMat]
    · simp only [ampOfMat, ha, false_and, and_false, ite_false]
      by_cases h2 : r1 = 0 ∧ 2 ^ t + 2 ^ (t + s) ≤ a
      · rw [if_pos h2]; dsimp only
        have hge : ¬ (a - 2 ^ t < 2 ^ (t + s)) := by have := h2.2; omega
        simp [hge]
      · rw [if_neg h2]
  · simp only [ampOfMat, hb, and_false, ite_false]
    by_cases h2 : r2 = 0 ∧ 2 ^ t + 2 ^ (t + s) ≤ b
    · rw [if_pos h2]; dsimp only; rw [onAlice_injInstrument]
      have hge : ¬ (b - 2 ^ t < 2 ^ (t + s)) := by have := h2.2; omega
      cases (if r1 < 2 ^ s ∧ a < 2 ^ t then
          some (vecToFinVal ((vecSplit t s).symm (finToVec a, finToVec r1)))
        else if r1 = 0 ∧ 2 ^ t + 2 ^ (t + s) ≤ a then some (a - 2 ^ t) else none) <;>
        simp [ampOfMat, hge]
    · rw [if_neg h2]

lemma onAlice_measSac_ge (t s r : ℕ) (hr : ¬ r < 2 ^ s) (χ : Matrix (Vec (t + s)) (Vec (t + s)) ℂ) :
    onAlice (measSacInstrument t s) r (ampOfMat χ) = fun _ _ => 0 := by
  ext a b
  rw [measSacInstrument, onAlice_injInstrument]
  have h1 : ¬ (r < 2 ^ s ∧ a < 2 ^ t) := fun h => hr h.1
  rw [if_neg h1]
  split_ifs with h2
  · have hge : ¬ (a - 2 ^ t < 2 ^ (t + s)) := by omega
    simp [ampOfMat, hge]
  · rfl

lemma onAlice_measSac_amp_zero (t s r : ℕ) (M : Matrix (Vec (t + s)) (Vec (t + s)) ℂ) :
    ∀ a b, ¬ b < 2 ^ (t + s) → onAlice (measSacInstrument t s) r (ampOfMat M) a b = 0 := by
  intro a b hb
  rw [measSacInstrument, onAlice_injInstrument]
  cases (if r < 2 ^ s ∧ a < 2 ^ t then
      some (vecToFinVal ((vecSplit t s).symm (finToVec a, finToVec r)))
    else if r = 0 ∧ 2 ^ t + 2 ^ (t + s) ≤ a then some (a - 2 ^ t) else none) <;>
    simp [ampOfMat, hb]

lemma onBob_measSac_ge (t s r : ℕ) (hr : ¬ r < 2 ^ s) (ψ : Amplitude)
    (hψ : ∀ a b, ¬ b < 2 ^ (t + s) → ψ a b = 0) :
    onBob (measSacInstrument t s) r ψ = fun _ _ => 0 := by
  ext a b
  rw [measSacInstrument, onBob_injInstrument]
  have h1 : ¬ (r < 2 ^ s ∧ b < 2 ^ t) := fun h => hr h.1
  rw [if_neg h1]
  split_ifs with h2
  · exact hψ a (b - 2 ^ t) (by omega)
  · rfl

/-- Dropping `t - r` Bell pairs can only increase `bellOverlap`. -/
lemma bellOverlap_two_pow_mono {r t : ℕ} (hrt : r ≤ t) (ψ : Amplitude) (hψ : L2 ψ) :
    bellOverlap (2 ^ t) ψ ≤ bellOverlap (2 ^ r) ψ := by
  set k := 2 ^ (t - r)
  set d := 2 ^ r
  have hkpos : (0 : ℝ) < k := by positivity
  have hdpos : (0 : ℝ) < d := by positivity
  have hmul : 2 ^ t = k * d := by
    rw [show k * d = 2 ^ ((t - r) + r) by rw [pow_add], Nat.sub_add_cancel hrt]
  have hs_r : Summable (fun z : ℕ × ℕ =>
      ‖∑ i ∈ Finset.range d, ψ (z.1 * d + i) (z.2 * d + i)‖ ^ 2 / (d : ℝ)) := by
    have hle := bellOverlap_le_normSq d ψ hψ
    -- reuse proof pattern: dominate by ∑ i : Fin d, ‖ψ (z.1*d+i) (z.2*d+i)‖^2
    let emb : (ℕ × ℕ) × Fin d → ℕ × ℕ := fun ⟨z, i⟩ => (z.1 * d + i.val, z.2 * d + i.val)
    have hemb : Function.Injective emb := by
      rintro ⟨⟨z1, z2⟩, i⟩ ⟨⟨w1, w2⟩, j⟩ h
      simp only [emb, Prod.mk.injEq] at h
      have hi := i.isLt; have hj := j.isLt
      have hij : i.val = j.val := by
        have hm := congrArg (· % d) h.1
        simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hm
        exact hm
      have hdpos_n : 0 < d := by positivity
      have hz1 : z1 = w1 := Nat.eq_of_mul_eq_mul_right hdpos_n (by omega)
      have hz2 : z2 = w2 := Nat.eq_of_mul_eq_mul_right hdpos_n (by omega)
      exact Prod.ext (Prod.ext hz1 hz2) (Fin.ext hij)
    have hsum_emb := hψ.comp_injective hemb
    have hs_rhs : Summable (fun z : ℕ × ℕ => ∑ i : Fin d, ‖ψ (z.1 * d + i.val) (z.2 * d + i.val)‖ ^ 2) := by
      have h := ((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp hsum_emb).2
      have heq : (fun z : ℕ × ℕ => ∑' i : Fin d, ‖ψ (emb (z, i)).1 (emb (z, i)).2‖ ^ 2) =
          fun z => ∑ i : Fin d, ‖ψ (z.1 * d + i.val) (z.2 * d + i.val)‖ ^ 2 :=
        funext fun z => tsum_fintype _
      rwa [heq] at h
    refine Summable.of_nonneg_of_le (fun _ => div_nonneg (sq_nonneg _) hdpos.le) (fun z => ?_) hs_rhs
    rw [div_le_iff₀ hdpos]
    have h1 := norm_sum_le (Finset.range d) (fun i => ψ (z.1 * d + i) (z.2 * d + i))
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range d)
      (fun _ => (1 : ℝ)) (fun i => ‖ψ (z.1 * d + i) (z.2 * d + i)‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h2
    have h3 : ∑ i ∈ Finset.range d, ‖ψ (z.1 * d + i) (z.2 * d + i)‖ ^ 2 =
        ∑ i : Fin d, ‖ψ (z.1 * d + i.val) (z.2 * d + i.val)‖ ^ 2 := (Fin.sum_univ_eq_sum_range _ d).symm
    rw [h3] at h2
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith
  let emb : (ℕ × ℕ) × Fin k → ℕ × ℕ := fun ⟨z, q⟩ => (z.1 * k + q.val, z.2 * k + q.val)
  have hemb : Function.Injective emb := by
    rintro ⟨⟨z1, z2⟩, q⟩ ⟨⟨w1, w2⟩, p⟩ h
    simp only [emb, Prod.mk.injEq] at h
    have hq := q.isLt; have hp := p.isLt
    have hqp : q.val = p.val := by
      have hm := congrArg (· % k) h.1
      simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hp] at hm
      exact hm
    have hkpos_n : 0 < k := by positivity
    have hz1 : z1 = w1 := Nat.eq_of_mul_eq_mul_right hkpos_n (by omega)
    have hz2 : z2 = w2 := Nat.eq_of_mul_eq_mul_right hkpos_n (by omega)
    exact Prod.ext (Prod.ext hz1 hz2) (Fin.ext hqp)
  let g : ℕ × ℕ → ℝ := fun z =>
    ‖∑ i ∈ Finset.range d, ψ (z.1 * d + i) (z.2 * d + i)‖ ^ 2 / (d : ℝ)
  have hsum_emb : Summable (fun q : (ℕ × ℕ) × Fin k => g (emb q)) := hs_r.comp_injective hemb
  have hterm : ∀ z : ℕ × ℕ,
      ‖∑ j ∈ Finset.range (2 ^ t), ψ (z.1 * 2 ^ t + j) (z.2 * 2 ^ t + j)‖ ^ 2 / ((2 ^ t : ℕ) : ℝ) ≤
        ∑ q : Fin k, g (emb (z, q)) := by
    intro z
    have hsplit : ∑ j ∈ Finset.range (2 ^ t), ψ (z.1 * 2 ^ t + j) (z.2 * 2 ^ t + j) =
        ∑ q : Fin k, ∑ i ∈ Finset.range d, ψ ((z.1 * k + q.val) * d + i) ((z.2 * k + q.val) * d + i) := by
      rw [hmul, ← Fin.sum_univ_eq_sum_range _ (k * d)]
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Fin.sum_univ_eq_sum_range _ d]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hval : (finProdFinEquiv (q, i)).val = q.val * d + i.val := by
        change i.val + d * q.val = q.val * d + i.val; ring
      rw [hval]
      congr 1 <;> ring
    rw [hsplit, hmul, Nat.cast_mul, ← Finset.sum_div, div_le_div_iff₀ (mul_pos hkpos hdpos) hdpos]
    have h1 := norm_sum_le (Finset.univ : Finset (Fin k))
      (fun q => ∑ i ∈ Finset.range d, ψ ((z.1 * k + q.val) * d + i) ((z.2 * k + q.val) * d + i))
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
      (fun _ => (1 : ℝ))
      (fun q => ‖∑ i ∈ Finset.range d, ψ ((z.1 * k + q.val) * d + i) ((z.2 * k + q.val) * d + i)‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h2
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith
  have hs_mid : Summable (fun z : ℕ × ℕ => ∑ q : Fin k, g (emb (z, q))) := by
    have h := ((summable_prod_of_nonneg (fun _ => div_nonneg (sq_nonneg _) hdpos.le)).mp hsum_emb).2
    have heq : (fun z : ℕ × ℕ => ∑' q : Fin k, g (emb (z, q))) =
        fun z => ∑ q : Fin k, g (emb (z, q)) := funext fun z => tsum_fintype _
    rwa [heq] at h
  have hs_lhs : Summable (fun z : ℕ × ℕ =>
      ‖∑ j ∈ Finset.range (2 ^ t), ψ (z.1 * 2 ^ t + j) (z.2 * 2 ^ t + j)‖ ^ 2 / ((2 ^ t : ℕ) : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ => div_nonneg (sq_nonneg _) (by positivity)) hterm hs_mid
  calc
    bellOverlap (2 ^ t) ψ
        ≤ ∑' z : ℕ × ℕ, ∑ q : Fin k, g (emb (z, q)) := hs_lhs.tsum_le_tsum hterm hs_mid
    _ = ∑' q : (ℕ × ℕ) × Fin k, g (emb q) := by
          rw [hsum_emb.tsum_prod' (fun _ => (hasSum_fintype _).summable)]
          exact tsum_congr fun z => (tsum_fintype _).symm
    _ ≤ ∑' z : ℕ × ℕ, g z := tsum_comp_le_tsum_of_inj hs_r (fun _ => div_nonneg (sq_nonneg _) hdpos.le) hemb

/-- The linear functional extracting entry-sum block `(z1, z2)` after `U`, `measSac`, and `corrBob`. -/
noncomputable def distillLin {t s r : ℕ}
    (U : Matrix (Vec (t + s)) (Vec (t + s)) ℂ)
    (L : PVec (t + s) ≃ₗ[ZMod 2] PVec (t + s))
    (dec : Vec s → PVec (t + s))
    (a2 b2 : Vec s) (z1 z2 : Fin (2 ^ (t - r))) :
    Matrix (Vec (t + s)) (Vec (t + s)) ℂ →ₗ[ℂ] ℂ where
  toFun M :=
    let p := L (dec (a2 + b2))
    let q : PVec t := ((vecSplit t s p.1).1, (vecSplit t s p.2).1)
    let N := sliceMat t s a2 b2 (U * M * Uᴴ) * pauli q
    ∑ i ∈ Finset.range (2 ^ r), ampOfMat N (z1.val * 2 ^ r + i) (z2.val * 2 ^ r + i)
  map_add' M1 M2 := by
    dsimp only
    rw [Matrix.mul_add, Matrix.add_mul]
    have h1 : sliceMat t s a2 b2 (U * M1 * Uᴴ + U * M2 * Uᴴ) =
        sliceMat t s a2 b2 (U * M1 * Uᴴ) + sliceMat t s a2 b2 (U * M2 * Uᴴ) := rfl
    rw [h1, Matrix.add_mul, ampOfMat_add, Finset.sum_add_distrib]
  map_smul' c M := by
    dsimp only [RingHom.id_apply, smul_eq_mul]
    rw [Matrix.mul_smul, Matrix.smul_mul]
    have h1 : sliceMat t s a2 b2 (c • (U * M * Uᴴ)) = c • sliceMat t s a2 b2 (U * M * Uᴴ) := rfl
    rw [h1, Matrix.smul_mul, ampOfMat_smul, Finset.mul_sum]

/-- `bellOverlap` vanishes on the zero amplitude. -/
lemma bellOverlap_zero_amp (d : ℕ) : bellOverlap d (fun _ _ => 0) = 0 := by
  unfold bellOverlap; simp

/-- Operational distillation protocol on `t + s` qubits outputting `r ≤ t` Bell pairs. -/
lemma distill_final {tNoise : ℝ} (htNoise : 0 < tNoise) {t s r : ℕ} (hr : r ≤ t)
    (L : PVec (t + s) ≃ₗ[ZMod 2] PVec (t + s))
    (U : Matrix (Vec (t + s)) (Vec (t + s)) ℂ) (hU : Uᴴ * U = 1)
    (hUL : ∀ v : PVec (t + s), ∃ c : ℂ, ‖c‖ = 1 ∧ U * pauli v * Uᴴ = c • pauli (L v))
    (dec : Vec s → PVec (t + s)) :
    ∃ (h : Amplitude → ℝ) (W : PVec (t + s) → ℝ),
      Protocol tNoise (2 ^ r) 0 h ∧
      (∀ χ : Matrix (Vec (t + s)) (Vec (t + s)) ℂ,
        h (ampOfMat χ) = ∑ v : PVec (t + s), W v * ‖bellCoeff v χ‖ ^ 2) ∧
      (∀ v : PVec (t + s), 0 ≤ W v ∧ W v ≤ 1) ∧
      (∀ v : PVec (t + s), dec (vecSplit t s (L v).1).2 = v → W v = 1) := by
  have hunit_p : ∀ w : PVec (t + s), (pauli w)ᴴ * pauli w = 1 := fun w => by
    rw [pauli_conjTranspose, pauli_mul_self]
  have hunit_pt : ∀ w : PVec t, (pauli w)ᴴ * pauli w = 1 := fun w => by
    rw [pauli_conjTranspose, pauli_mul_self]
  let corrMat (a2 b2 : Vec s) : Matrix (Vec t) (Vec t) ℂ :=
    let p := L (dec (a2 + b2))
    pauli ((vecSplit t s p.1).1, (vecSplit t s p.2).1)
  let Kcorr (r1 r2 : ℕ) : Instrument :=
    finMatInstrument ((corrMat (finToVec r1) (finToVec r2)).map star) (conj_unitary (hunit_pt _))
  let hAfter : Amplitude → ℝ := fun ψ =>
    ∑' r1 : ℕ, ∑' r2 : ℕ,
      bellOverlap (2 ^ r) (onBob (Kcorr r1 r2) 0
        (onBob (measSacInstrument t s) r2 (onAlice (measSacInstrument t s) r1 ψ)))
  have hProtoAfter : Protocol tNoise (2 ^ r) 0 hAfter := by
    have h1 : Protocol tNoise (2 ^ r) 0 (fun ψ => ∑' r1 : ℕ, ∑' r2 : ℕ, ∑' r3 : ℕ,
        bellOverlap (2 ^ r) (onBob (Kcorr r1 r2) r3
          (onBob (measSacInstrument t s) r2 (onAlice (measSacInstrument t s) r1 ψ)))) :=
      .alice (measSacInstrument t s) _ fun r1 => .bob (measSacInstrument t s) _ fun r2 =>
        .bob (Kcorr r1 r2) _ fun _ => .finish
    have heq : (fun ψ => ∑' r1 : ℕ, ∑' r2 : ℕ, ∑' r3 : ℕ,
        bellOverlap (2 ^ r) (onBob (Kcorr r1 r2) r3
          (onBob (measSacInstrument t s) r2 (onAlice (measSacInstrument t s) r1 ψ)))) = hAfter := by
      ext ψ; dsimp [hAfter]
      refine tsum_congr fun r1 => tsum_congr fun r2 => tsum_eq_single 0 fun r3 hr3 => ?_
      rw [show onBob (Kcorr r1 r2) r3 _ = fun _ _ => 0 from onBob_finMat_ne _ _ hr3 _,
        bellOverlap_zero_amp]
    exact heq ▸ h1
  have hAfter_eval : ∀ M : Matrix (Vec (t + s)) (Vec (t + s)) ℂ,
      hAfter (ampOfMat (U * M * Uᴴ)) =
        ∑ a2 : Vec s, ∑ b2 : Vec s, ∑ z1 : Fin (2 ^ (t - r)), ∑ z2 : Fin (2 ^ (t - r)),
          ‖distillLin U L dec a2 b2 z1 z2 M‖ ^ 2 / ((2 ^ r : ℕ) : ℝ) := by
    intro M
    dsimp [hAfter]
    rw [tsum_eq_sum (s := Finset.range (2 ^ s)) fun r1 hr1 => by
      have hge : ¬ r1 < 2 ^ s := fun h => hr1 (Finset.mem_range.mpr h)
      rw [onAlice_measSac_ge t s r1 hge]
      have hz : ∀ r2 : ℕ, bellOverlap (2 ^ r) (onBob (Kcorr r1 r2) 0
          (onBob (measSacInstrument t s) r2 (fun _ _ => 0))) = 0 := by
        intro r2
        have hzero : onBob (measSacInstrument t s) r2 (fun _ _ => 0) = fun _ _ => 0 := by
          ext a b; unfold onBob; simp
        rw [hzero]
        have hzero2 : onBob (Kcorr r1 r2) 0 (fun _ _ => 0) = fun _ _ => 0 := by
          ext a b; unfold onBob; simp
        rw [hzero2, bellOverlap_zero_amp]
      exact (tsum_congr hz).trans (by simp)]
    rw [← Fin.sum_univ_eq_sum_range _ (2 ^ s), ← (vecEquivFin s).sum_comp]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    have ha2_lt : vecToFinVal a2 < 2 ^ s := vecToFinVal_lt a2
    rw [tsum_eq_sum (s := Finset.range (2 ^ s)) fun r2 hr2 => by
      have hge : ¬ r2 < 2 ^ s := fun h => hr2 (Finset.mem_range.mpr h)
      rw [onBob_measSac_ge t s r2 hge _ (onAlice_measSac_amp_zero t s _ _)]
      have hzero3 : onBob (Kcorr (vecEquivFin s a2).val r2) 0 (fun _ _ => 0) = fun _ _ => 0 := by
        ext a b; unfold onBob; simp
      rw [hzero3, bellOverlap_zero_amp]]
    rw [← Fin.sum_univ_eq_sum_range _ (2 ^ s), ← (vecEquivFin s).sum_comp]
    refine Finset.sum_congr rfl fun b2 _ => ?_
    have hb2_lt : vecToFinVal b2 < 2 ^ s := vecToFinVal_lt b2
    have hA_eq : (vecEquivFin s a2).val = vecToFinVal a2 := rfl
    have hB_eq : (vecEquivFin s b2).val = vecToFinVal b2 := rfl
    rw [hA_eq, hB_eq, onAlice_bob_measSac t s _ _ ha2_lt hb2_lt,
      finToVec_vecToFinVal, finToVec_vecToFinVal]
    dsimp [Kcorr]
    rw [finToVec_vecToFinVal, finToVec_vecToFinVal,
      onBob_finMat_conj_zero' (corrMat a2 b2) (hunit_pt _), pauli_conjTranspose]
    unfold bellOverlap
    rw [tsum_eq_sum (s := Finset.range (2 ^ (t - r)) ×ˢ Finset.range (2 ^ (t - r))) fun z hz => by
      simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hz
      have h0 : ∀ i ∈ Finset.range (2 ^ r),
          ampOfMat (sliceMat t s a2 b2 (U * M * Uᴴ) * corrMat a2 b2)
            (z.1 * 2 ^ r + i) (z.2 * 2 ^ r + i) = 0 := by
        intro i _
        have h2t : 2 ^ (t - r) * 2 ^ r = 2 ^ t := by rw [← pow_add, Nat.sub_add_cancel hr]
        have hnot : ¬ (z.1 * 2 ^ r + i < 2 ^ t ∧ z.2 * 2 ^ r + i < 2 ^ t) := by
          rcases hz with h1 | h2
          · have : 2 ^ t ≤ z.1 * 2 ^ r := h2t ▸ Nat.mul_le_mul_right _ h1
            omega
          · have : 2 ^ t ≤ z.2 * 2 ^ r := h2t ▸ Nat.mul_le_mul_right _ h2
            omega
        simp [ampOfMat, hnot]
      rw [Finset.sum_eq_zero h0, norm_zero, zero_pow (by norm_num), zero_div]]
    rw [Finset.sum_product, ← Fin.sum_univ_eq_sum_range _ (2 ^ (t - r))]
    refine Finset.sum_congr rfl fun z1 _ => ?_
    rw [← Fin.sum_univ_eq_sum_range _ (2 ^ (t - r))]
    rfl
  let K0_of (r0 : ℕ) : Instrument :=
    if hr0 : r0 < 4 ^ (t + s) then
      finMatInstrument ((pauli ((pvecEquivFin (t + s)).symm ⟨r0, hr0⟩)).map star)
        (conj_unitary (hunit_p _))
    else finMatInstrument (1 : Matrix (Vec (t + s)) (Vec (t + s)) ℂ) (by simp)
  let hMid : Amplitude → ℝ := fun ψ =>
    ∑' r0 : ℕ, hAfter (onBob (finMatInstrument (U.map star) (conj_unitary hU)) 0
      (onAlice (finMatInstrument U hU) 0
        (onBob (K0_of r0) 0 (onAlice (twirlInstrument (t + s)) r0 ψ))))
  have hProtoMid : Protocol tNoise (2 ^ r) 0 hMid := by
    refine .alice (twirlInstrument (t + s))
      (fun r0 ψ => hAfter (onBob (finMatInstrument (U.map star) (conj_unitary hU)) 0
        (onAlice (finMatInstrument U hU) 0 (onBob (K0_of r0) 0 ψ)))) fun r0 => ?_
    let K0 := K0_of r0
    let KU := finMatInstrument U hU
    let KUc := finMatInstrument (U.map star) (conj_unitary hU)
    have h1 : Protocol tNoise (2 ^ r) 0 (fun ψ =>
        ∑' r1 : ℕ, ∑' r2 : ℕ, ∑' r3 : ℕ, hAfter (onBob KUc r3 (onAlice KU r2 (onBob K0 r1 ψ)))) :=
      .bob K0 _ fun _ => .alice KU _ fun _ => .bob KUc _ fun _ => hProtoAfter
    have heq : (fun ψ => ∑' r1 : ℕ, ∑' r2 : ℕ, ∑' r3 : ℕ,
        hAfter (onBob KUc r3 (onAlice KU r2 (onBob K0 r1 ψ)))) =
        fun ψ => hAfter (onBob KUc 0 (onAlice KU 0 (onBob K0 0 ψ))) := by
      have hK0_ne : ∀ r1, r1 ≠ 0 → ∀ ψ, onBob K0 r1 ψ = fun _ _ => 0 := by
        intro r1 hr1 ψ
        dsimp [K0, K0_of]
        split_ifs <;> exact onBob_finMat_ne _ _ hr1 ψ
      ext ψ
      rw [tsum_eq_single 0]
      · rw [tsum_eq_single 0]
        · rw [tsum_eq_single 0]
          intro r3 hr3; rw [onBob_finMat_ne _ _ hr3, proto_zero hProtoAfter]
        · intro r2 hr2
          rw [show (fun r3 : ℕ => hAfter (onBob KUc r3 (onAlice KU r2 (onBob K0 0 ψ)))) = fun _ => 0 from
            funext fun r3 => by
              rw [onAlice_finMat_ne _ _ hr2]
              have : onBob KUc r3 (fun _ _ => 0) = fun _ _ => 0 := by ext a b; unfold onBob; simp
              rw [this, proto_zero hProtoAfter]]; simp
      · intro r1 hr1
        rw [show (fun r2 : ℕ => ∑' r3 : ℕ, hAfter (onBob KUc r3 (onAlice KU r2 (onBob K0 r1 ψ)))) = fun _ => 0 from
          funext fun r2 => by
            rw [show (fun r3 : ℕ => hAfter (onBob KUc r3 (onAlice KU r2 (onBob K0 r1 ψ)))) = fun _ => 0 from
              funext fun r3 => by
                rw [hK0_ne r1 hr1]
                have h1' : onAlice KU r2 (fun _ _ => 0) = fun _ _ => 0 := by ext a b; unfold onAlice; simp
                have h2' : onBob KUc r3 (fun _ _ => 0) = fun _ _ => 0 := by ext a b; unfold onBob; simp
                rw [h1', h2', proto_zero hProtoAfter]]; simp]; simp
    exact heq ▸ h1
  let W : PVec (t + s) → ℝ := fun v =>
    ∑ a2 : Vec s, ∑ b2 : Vec s, ∑ z1 : Fin (2 ^ (t - r)), ∑ z2 : Fin (2 ^ (t - r)),
      ‖distillLin U L dec a2 b2 z1 z2 (((Real.sqrt (2 ^ (t + s) : ℝ) : ℂ)⁻¹) • pauli v)‖ ^ 2 /
        ((2 ^ r : ℕ) : ℝ)
  have hMid_eval : ∀ χ : Matrix (Vec (t + s)) (Vec (t + s)) ℂ,
      hMid (ampOfMat χ) = ∑ v : PVec (t + s), W v * ‖bellCoeff v χ‖ ^ 2 := by
    intro χ
    dsimp [hMid]
    rw [tsum_eq_sum (s := Finset.range (4 ^ (t + s))) fun r0 hr0 => by
      have hge : ¬ r0 < 4 ^ (t + s) := fun h => hr0 (Finset.mem_range.mpr h)
      rw [onAlice_twirl_ge hge]
      have hzero_b : ∀ K : Instrument, onBob K 0 (fun _ _ => 0) = fun _ _ => 0 :=
        fun K => by ext a b; unfold onBob; simp
      have h1' : onAlice (finMatInstrument U hU) 0 (fun _ _ => 0) = fun _ _ => 0 := by ext a b; unfold onAlice; simp
      rw [hzero_b, h1', hzero_b, proto_zero hProtoAfter]]
    rw [← Fin.sum_univ_eq_sum_range _ (4 ^ (t + s)), ← (pvecEquivFin (t + s)).sum_comp]
    have hstep : ∀ w : PVec (t + s),
        hAfter (onBob (finMatInstrument (U.map star) (conj_unitary hU)) 0
          (onAlice (finMatInstrument U hU) 0
            (onBob (K0_of ((pvecEquivFin (t + s)) w).val) 0
              (onAlice (twirlInstrument (t + s)) ((pvecEquivFin (t + s)) w).val (ampOfMat χ))))) =
        ((4 ^ (t + s) : ℕ) : ℝ)⁻¹ *
          ∑ a2 : Vec s, ∑ b2 : Vec s, ∑ z1 : Fin (2 ^ (t - r)), ∑ z2 : Fin (2 ^ (t - r)),
            ‖distillLin U L dec a2 b2 z1 z2 (pauli w * χ * pauli w)‖ ^ 2 / ((2 ^ r : ℕ) : ℝ) := by
      intro w
      have hr0 := ((pvecEquivFin (t + s)) w).isLt
      simp only [K0_of, dif_pos hr0, Fin.eta, Equiv.symm_apply_apply]
      rw [onAlice_twirl_lt hr0]
      simp only [Fin.eta, Equiv.symm_apply_apply]
      have hbob : onBob (finMatInstrument ((pauli w).map star) (conj_unitary (hunit_p w))) 0
          (fun a b => ((Real.sqrt (4 ^ (t + s) : ℝ) : ℂ)⁻¹) * ampOfMat (pauli w * χ) a b) =
          fun a b => ((Real.sqrt (4 ^ (t + s) : ℝ) : ℂ)⁻¹) * ampOfMat (pauli w * χ * pauli w) a b := by
        have h1 : ∀ c ψ, onBob (finMatInstrument ((pauli w).map star) (conj_unitary (hunit_p w))) 0
            (fun a b => c * ψ a b) =
            fun a b => c * onBob (finMatInstrument ((pauli w).map star) (conj_unitary (hunit_p w))) 0 ψ a b := by
          intro c ψ; ext a b; unfold onBob
          simp_rw [mul_left_comm _ c, tsum_mul_left]
        rw [h1, onBob_finMat_conj_zero (pauli w) (hunit_p w), pauli_conjTranspose]
      rw [hbob]
      have hA : onAlice (finMatInstrument U hU) 0
          (fun a b => ((Real.sqrt (4 ^ (t + s) : ℝ) : ℂ)⁻¹) * ampOfMat (pauli w * χ * pauli w) a b) =
          fun a b => ((Real.sqrt (4 ^ (t + s) : ℝ) : ℂ)⁻¹) * ampOfMat (U * (pauli w * χ * pauli w)) a b := by
        have h1 : ∀ c ψ, onAlice (finMatInstrument U hU) 0 (fun a b => c * ψ a b) =
            fun a b => c * onAlice (finMatInstrument U hU) 0 ψ a b := by
          intro c ψ; ext a b; unfold onAlice
          simp_rw [mul_left_comm _ c, tsum_mul_left]
        rw [h1, onAlice_finMat_zero]
      rw [hA]
      have hB : onBob (finMatInstrument (U.map star) (conj_unitary hU)) 0
          (fun a b => ((Real.sqrt (4 ^ (t + s) : ℝ) : ℂ)⁻¹) * ampOfMat (U * (pauli w * χ * pauli w)) a b) =
          fun a b => ((Real.sqrt (4 ^ (t + s) : ℝ) : ℂ)⁻¹) * ampOfMat (U * (pauli w * χ * pauli w) * Uᴴ) a b := by
        have h1 : ∀ c ψ, onBob (finMatInstrument (U.map star) (conj_unitary hU)) 0 (fun a b => c * ψ a b) =
            fun a b => c * onBob (finMatInstrument (U.map star) (conj_unitary hU)) 0 ψ a b := by
          intro c ψ; ext a b; unfold onBob
          simp_rw [mul_left_comm _ c, tsum_mul_left]
        rw [h1, onBob_finMat_conj_zero U hU]
      rw [hB, proto_smul hProtoAfter]
      have hnorm : ‖((Real.sqrt (4 ^ (t + s) : ℝ) : ℂ)⁻¹)‖ ^ 2 = ((4 ^ (t + s) : ℕ) : ℝ)⁻¹ := by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
          Real.sq_sqrt (by positivity)]
        push_cast; rfl
      rw [hnorm, hAfter_eval]
    trans ∑ w : PVec (t + s), ((4 ^ (t + s) : ℕ) : ℝ)⁻¹ *
        ∑ a2 : Vec s, ∑ b2 : Vec s, ∑ z1 : Fin (2 ^ (t - r)), ∑ z2 : Fin (2 ^ (t - r)),
          ‖distillLin U L dec a2 b2 z1 z2 (pauli w * χ * pauli w)‖ ^ 2 / ((2 ^ r : ℕ) : ℝ)
    · exact Finset.sum_congr rfl fun w _ => hstep w
    rw [← Finset.mul_sum]
    have htwirl : ∀ (a2 b2 : Vec s) (z1 z2 : Fin (2 ^ (t - r))),
        ((4 ^ (t + s) : ℕ) : ℝ)⁻¹ * ∑ w : PVec (t + s),
          ‖distillLin U L dec a2 b2 z1 z2 (pauli w * χ * pauli w)‖ ^ 2 / ((2 ^ r : ℕ) : ℝ) =
        ∑ v : PVec (t + s),
          (‖distillLin U L dec a2 b2 z1 z2 (((Real.sqrt (2 ^ (t + s) : ℝ) : ℂ)⁻¹) • pauli v)‖ ^ 2 /
            ((2 ^ r : ℕ) : ℝ)) * ‖bellCoeff v χ‖ ^ 2 := by
      intro a2 b2 z1 z2
      rw [← Finset.sum_div, ← mul_div_assoc, pauli_twirl_norm_sq, Finset.sum_div]
      exact Finset.sum_congr rfl fun v _ => by ring
    trans ∑ a2 : Vec s, ∑ b2 : Vec s, ∑ z1 : Fin (2 ^ (t - r)), ∑ z2 : Fin (2 ^ (t - r)),
        ((4 ^ (t + s) : ℕ) : ℝ)⁻¹ * ∑ w : PVec (t + s),
          ‖distillLin U L dec a2 b2 z1 z2 (pauli w * χ * pauli w)‖ ^ 2 / ((2 ^ r : ℕ) : ℝ)
    · trans ((4 ^ (t + s) : ℕ) : ℝ)⁻¹ * ∑ a2 : Vec s, ∑ b2 : Vec s, ∑ z1 : Fin (2 ^ (t - r)),
          ∑ z2 : Fin (2 ^ (t - r)), ∑ w : PVec (t + s),
            ‖distillLin U L dec a2 b2 z1 z2 (pauli w * χ * pauli w)‖ ^ 2 / ((2 ^ r : ℕ) : ℝ)
      · congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => ?_
        exact Finset.sum_comm
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.mul_sum]
    simp_rw [htwirl]
    -- swap v to outside
    let f (v : PVec (t + s)) (a2 b2 : Vec s) (z1 z2 : Fin (2 ^ (t - r))) : ℝ :=
      (‖distillLin U L dec a2 b2 z1 z2 (((Real.sqrt (2 ^ (t + s) : ℝ) : ℂ)⁻¹) • pauli v)‖ ^ 2 /
        ((2 ^ r : ℕ) : ℝ)) * ‖bellCoeff v χ‖ ^ 2
    trans ∑ a2 : Vec s, ∑ b2 : Vec s, ∑ z1 : Fin (2 ^ (t - r)), ∑ v : PVec (t + s), ∑ z2 : Fin (2 ^ (t - r)), f v a2 b2 z1 z2
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    trans ∑ a2 : Vec s, ∑ b2 : Vec s, ∑ v : PVec (t + s), ∑ z1 : Fin (2 ^ (t - r)), ∑ z2 : Fin (2 ^ (t - r)), f v a2 b2 z1 z2
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    trans ∑ a2 : Vec s, ∑ v : PVec (t + s), ∑ b2 : Vec s, ∑ z1 : Fin (2 ^ (t - r)), ∑ z2 : Fin (2 ^ (t - r)), f v a2 b2 z1 z2
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    trans ∑ v : PVec (t + s), ∑ a2 : Vec s, ∑ b2 : Vec s, ∑ z1 : Fin (2 ^ (t - r)), ∑ z2 : Fin (2 ^ (t - r)), f v a2 b2 z1 z2
    · exact Finset.sum_comm
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp [W, f]
    simp_rw [Finset.sum_mul]
  have hW_eq : ∀ v : PVec (t + s), W v = hAfter (ampOfMat (U * (((Real.sqrt (2 ^ (t + s) : ℝ) : ℂ)⁻¹) • pauli v) * Uᴴ)) :=
    fun v => (hAfter_eval _).symm
  have hW_bounds : ∀ v : PVec (t + s), 0 ≤ W v ∧ W v ≤ 1 := by
    intro v
    rw [hW_eq v]
    refine ⟨proto_nonneg hProtoAfter _, ?_⟩
    obtain ⟨c, hc, hUeq⟩ := hUL v
    have hmat : U * (((Real.sqrt (2 ^ (t + s) : ℝ) : ℂ)⁻¹) • pauli v) * Uᴴ =
        c • (((Real.sqrt (2 ^ (t + s) : ℝ) : ℂ)⁻¹) • pauli (L v)) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, hUeq, smul_comm]
    rw [hmat, ampOfMat_smul, proto_smul hProtoAfter, hc, one_pow, one_mul]
    exact (proto_le_normSq htNoise hProtoAfter _ (L2_ampOfMat _)).trans_eq (normSq_ampOfMat_pauli_basis (L v))
  have hW_good : ∀ v : PVec (t + s), dec (vecSplit t s (L v).1).2 = v → W v = 1 := by
    intro v hdec
    refine le_antisymm (hW_bounds v).2 ?_
    rw [hW_eq v]
    obtain ⟨c, hc, hUeq⟩ := hUL v
    have hmat : U * (((Real.sqrt (2 ^ (t + s) : ℝ) : ℂ)⁻¹) • pauli v) * Uᴴ =
        c • (((Real.sqrt (2 ^ (t + s) : ℝ) : ℂ)⁻¹) • pauli (L v)) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, hUeq, smul_comm]
    rw [hmat, ampOfMat_smul, proto_smul hProtoAfter, hc, one_pow, one_mul]
    dsimp [hAfter]
    rw [tsum_eq_sum (s := Finset.range (2 ^ s)) fun r1 hr1 => by
      have hge : ¬ r1 < 2 ^ s := fun h => hr1 (Finset.mem_range.mpr h)
      rw [onAlice_measSac_ge t s r1 hge]
      have hz : ∀ r2 : ℕ, bellOverlap (2 ^ r) (onBob (Kcorr r1 r2) 0
          (onBob (measSacInstrument t s) r2 (fun _ _ => 0))) = 0 := by
        intro r2
        have hzero : onBob (measSacInstrument t s) r2 (fun _ _ => 0) = fun _ _ => 0 := by
          ext a b; unfold onBob; simp
        rw [hzero]
        have hzero2 : onBob (Kcorr r1 r2) 0 (fun _ _ => 0) = fun _ _ => 0 := by
          ext a b; unfold onBob; simp
        rw [hzero2, bellOverlap_zero_amp]
      exact (tsum_congr hz).trans (by simp)]
    rw [← Fin.sum_univ_eq_sum_range _ (2 ^ s), ← (vecEquivFin s).sum_comp]
    set x2 : Vec s := (vecSplit t s (L v).1).2
    set z2 : Vec s := (vecSplit t s (L v).2).2
    set x1 : Vec t := (vecSplit t s (L v).1).1
    set z1 : Vec t := (vecSplit t s (L v).2).1
    have hterm : ∀ a2 : Vec s,
        (((2 ^ s : ℕ) : ℝ)⁻¹) ≤
          ∑' r2 : ℕ, bellOverlap (2 ^ r)
            (onBob (Kcorr (vecEquivFin s a2).val r2) 0
              (onBob (measSacInstrument t s) r2
                (onAlice (measSacInstrument t s) (vecEquivFin s a2).val
                  (ampOfMat (((Real.sqrt (2 ^ (t + s) : ℝ) : ℂ)⁻¹) • pauli (L v)))))) := by
      intro a2
      let b2 : Vec s := a2 + x2
      have hb2_eq : a2 + b2 = x2 := by
        dsimp [b2]; rw [← add_assoc, vec_add_self, zero_add]
      have hle_single :
          bellOverlap (2 ^ r)
            (onBob (Kcorr (vecEquivFin s a2).val (vecEquivFin s b2).val) 0
              (onBob (measSacInstrument t s) (vecEquivFin s b2).val
                (onAlice (measSacInstrument t s) (vecEquivFin s a2).val
                  (ampOfMat (((Real.sqrt (2 ^ (t + s) : ℝ) : ℂ)⁻¹) • pauli (L v)))))) ≤
          ∑' r2 : ℕ, bellOverlap (2 ^ r)
            (onBob (Kcorr (vecEquivFin s a2).val r2) 0
              (onBob (measSacInstrument t s) r2
                (onAlice (measSacInstrument t s) (vecEquivFin s a2).val
                  (ampOfMat (((Real.sqrt (2 ^ (t + s) : ℝ) : ℂ)⁻¹) • pauli (L v)))))) := by
        have hsum_r2 : Summable (fun r2 : ℕ => bellOverlap (2 ^ r)
            (onBob (Kcorr (vecEquivFin s a2).val r2) 0
              (onBob (measSacInstrument t s) r2
                (onAlice (measSacInstrument t s) (vecEquivFin s a2).val
                  (ampOfMat (((Real.sqrt (2 ^ (t + s) : ℝ) : ℂ)⁻¹) • pauli (L v))))))) := by
          refine summable_of_ne_finset_zero (s := Finset.range (2 ^ s)) fun r2 hr2 => ?_
          have hge : ¬ r2 < 2 ^ s := fun h => hr2 (Finset.mem_range.mpr h)
          rw [onBob_measSac_ge t s r2 hge _ (onAlice_measSac_amp_zero t s _ _)]
          have hzero2 : onBob (Kcorr (vecEquivFin s a2).val r2) 0 (fun _ _ => 0) = fun _ _ => 0 := by
            ext a b; unfold onBob; simp
          rw [hzero2, bellOverlap_zero_amp]
        exact hsum_r2.le_tsum (vecEquivFin s b2).val (fun _ _ => bellOverlap_nonneg _ _)
      refine le_trans ?_ hle_single
      have hA_eq : (vecEquivFin s a2).val = vecToFinVal a2 := rfl
      have hB_eq : (vecEquivFin s b2).val = vecToFinVal b2 := rfl
      rw [hA_eq, hB_eq, onAlice_bob_measSac t s _ _ (vecToFinVal_lt a2) (vecToFinVal_lt b2),
        finToVec_vecToFinVal, finToVec_vecToFinVal]
      dsimp [Kcorr]
      rw [finToVec_vecToFinVal, finToVec_vecToFinVal,
        onBob_finMat_conj_zero' (corrMat a2 b2) (hunit_pt _), pauli_conjTranspose]
      have hcorr : corrMat a2 b2 = pauli (x1, z1) := by
        dsimp [corrMat]; rw [hb2_eq, hdec]
      have hslice : sliceMat t s a2 b2 (((Real.sqrt (2 ^ (t + s) : ℝ) : ℂ)⁻¹) • pauli (L v)) * corrMat a2 b2 =
          (((Real.sqrt (2 ^ (t + s) : ℝ) : ℂ)⁻¹) * pauli (x2, z2) a2 b2) • (1 : Matrix (Vec t) (Vec t) ℂ) := by
        rw [hcorr]
        ext i1 j1
        rw [Matrix.mul_apply]
        have h1 : ∀ k1 : Vec t,
            sliceMat t s a2 b2 (((Real.sqrt (2 ^ (t + s) : ℝ) : ℂ)⁻¹) • pauli (L v)) i1 k1 *
              pauli (x1, z1) k1 j1 =
            (((Real.sqrt (2 ^ (t + s) : ℝ) : ℂ)⁻¹) * pauli (x2, z2) a2 b2) *
              (pauli (x1, z1) i1 k1 * pauli (x1, z1) k1 j1) := by
          intro k1
          simp only [sliceMat, Matrix.smul_apply, smul_eq_mul]
          rw [show L v = ((L v).1, (L v).2) from rfl, pauli_split,
            (vecSplit t s).apply_symm_apply, (vecSplit t s).apply_symm_apply]
          ring
        simp_rw [h1, ← Finset.mul_sum]
        have hmul := congrFun (congrFun (pauli_mul_self (x1, z1)) i1) j1
        rw [Matrix.mul_apply] at hmul
        rw [hmul, Matrix.smul_apply, smul_eq_mul]
      rw [hslice]
      refine le_trans ?_ (bellOverlap_two_pow_mono hr _ (L2_ampOfMat _))
      have hnorm_p2 : ‖pauli (x2, z2) a2 b2‖ = 1 := by
        unfold pauli
        rw [if_pos (by dsimp [b2]; rw [add_assoc, vec_add_self, add_zero])]
        rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, norm_sgn]
      have hlb : ‖∑ i ∈ Finset.range (2 ^ t),
            ampOfMat ((((Real.sqrt (2 ^ (t + s) : ℝ) : ℂ)⁻¹) * pauli (x2, z2) a2 b2) •
              (1 : Matrix (Vec t) (Vec t) ℂ)) (0 * 2 ^ t + i) (0 * 2 ^ t + i)‖ ^ 2 / ((2 ^ t : ℕ) : ℝ) ≤
          bellOverlap (2 ^ t) (ampOfMat ((((Real.sqrt (2 ^ (t + s) : ℝ) : ℂ)⁻¹) * pauli (x2, z2) a2 b2) •
            (1 : Matrix (Vec t) (Vec t) ℂ))) := by
        have hsum_t : Summable (fun z : ℕ × ℕ =>
            ‖∑ i ∈ Finset.range (2 ^ t), ampOfMat
              ((((Real.sqrt (2 ^ (t + s) : ℝ) : ℂ)⁻¹) * pauli (x2, z2) a2 b2) •
                (1 : Matrix (Vec t) (Vec t) ℂ)) (z.1 * 2 ^ t + i) (z.2 * 2 ^ t + i)‖ ^ 2 / ((2 ^ t : ℕ) : ℝ)) := by
          refine summable_of_ne_finset_zero (s := {(0, 0)}) fun z hz => ?_
          have h0 : ∀ i ∈ Finset.range (2 ^ t), ampOfMat
              ((((Real.sqrt (2 ^ (t + s) : ℝ) : ℂ)⁻¹) * pauli (x2, z2) a2 b2) •
                (1 : Matrix (Vec t) (Vec t) ℂ)) (z.1 * 2 ^ t + i) (z.2 * 2 ^ t + i) = 0 := by
            intro i _
            have hne : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
              by_contra h; push Not at h; exact hz (by simp [Prod.ext_iff, h])
            have hnot : ¬ (z.1 * 2 ^ t + i < 2 ^ t ∧ z.2 * 2 ^ t + i < 2 ^ t) := by
              rcases hne with h1 | h2
              · have := Nat.mul_le_mul_right (2 ^ t) (Nat.pos_of_ne_zero h1); omega
              · have := Nat.mul_le_mul_right (2 ^ t) (Nat.pos_of_ne_zero h2); omega
            simp [ampOfMat, hnot]
          rw [Finset.sum_eq_zero h0, norm_zero, zero_pow (by norm_num), zero_div]
        exact hsum_t.le_tsum (0, 0) (fun _ _ => div_nonneg (sq_nonneg _) (by positivity))
      refine le_trans ?_ hlb
      have hdiag : ∑ i ∈ Finset.range (2 ^ t),
          ampOfMat ((((Real.sqrt (2 ^ (t + s) : ℝ) : ℂ)⁻¹) * pauli (x2, z2) a2 b2) •
            (1 : Matrix (Vec t) (Vec t) ℂ)) (0 * 2 ^ t + i) (0 * 2 ^ t + i) =
          ((2 ^ t : ℕ) : ℂ) * (((Real.sqrt (2 ^ (t + s) : ℝ) : ℂ)⁻¹) * pauli (x2, z2) a2 b2) := by
        have hpt : ∀ i ∈ Finset.range (2 ^ t),
            ampOfMat ((((Real.sqrt (2 ^ (t + s) : ℝ) : ℂ)⁻¹) * pauli (x2, z2) a2 b2) •
              (1 : Matrix (Vec t) (Vec t) ℂ)) (0 * 2 ^ t + i) (0 * 2 ^ t + i) =
            ((Real.sqrt (2 ^ (t + s) : ℝ) : ℂ)⁻¹) * pauli (x2, z2) a2 b2 := by
          intro i hi; simp [ampOfMat, Finset.mem_range.mp hi]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hdiag, norm_mul, norm_mul, hnorm_p2, mul_one, Complex.norm_natCast,
        norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
        Real.sq_sqrt (by positivity)]
      rw [pow_add (2 : ℝ) t s]
      have ht_pos : (0 : ℝ) < (2 ^ t : ℝ) := by positivity
      have hs_pos : (0 : ℝ) < (2 ^ s : ℝ) := by positivity
      push_cast
      field_simp [ht_pos.ne', hs_pos.ne']
      exact le_rfl
    have hsum_ge := Finset.sum_le_sum fun a2 (_ : a2 ∈ (Finset.univ : Finset (Vec s))) => hterm a2
    have hcard : ∑ _a2 : Vec s, (((2 ^ s : ℕ) : ℝ)⁻¹) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, show Fintype.card (Vec s) = 2 ^ s by
        simp [Vec, Fintype.card_pi, ZMod.card], nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by positivity))]
    linarith
  exact ⟨hMid, W, hProtoMid, hMid_eval, hW_bounds, hW_good⟩


/-! ### Part 4: Block encoding, Clifford syndrome pigeonhole, sequential copy composition, and H3 -/

private lemma pair_eq_zero_iff (a b : ℕ) : Nat.pair a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hu := congrArg Nat.unpair h
    simp only [Nat.unpair_pair, Nat.unpair_zero] at hu
    exact ⟨congrArg Prod.fst hu, congrArg Prod.snd hu⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma tsum_pair_snd (s : ℕ) (g : ℕ → ℂ)
    (hg : ∀ x : ℕ, (Nat.unpair x).2 ≠ s → g x = 0) :
    ∑' x : ℕ, g x = ∑' i : ℕ, g (Nat.pair i s) := by
  let e : ℕ → ℕ := fun i => Nat.pair i s
  have he : Function.Injective e := fun i j h => by
    have := congrArg (fun x => (Nat.unpair x).1) h; simpa [e] using this
  have hiff : ∀ c : ℂ, HasSum (fun i => g (e i)) c ↔ HasSum g c := fun c =>
    he.hasSum_iff (f := g) fun x hx => hg x fun h2 =>
      hx ⟨(Nat.unpair x).1, by dsimp [e]; rw [← h2, Nat.pair_unpair]⟩
  by_cases hs : Summable g
  · exact ((hiff _).mpr hs.hasSum).tsum_eq.symm
  · rw [tsum_eq_zero_of_not_summable hs,
      tsum_eq_zero_of_not_summable (fun h => hs ((hiff _).mp h.hasSum).summable)]

/-- Recursive block decomposition `Vec (k * L) ≃ (Fin L → Vec k)` aligned with `vecSplit (k * L) k`. -/
def vecBlockEquiv : ∀ (L k : ℕ), Vec (k * L) ≃ (Fin L → Vec k)
  | 0, _ =>
    { toFun := fun _ j => Fin.elim0 j
      invFun := fun _ i => Fin.elim0 i
      left_inv := fun _ => funext fun i => Fin.elim0 i
      right_inv := fun _ => funext fun j => Fin.elim0 j }
  | L + 1, k =>
    (vecSplit (k * L) k).trans
      { toFun := fun p => Fin.snoc (α := fun _ => Vec k) (vecBlockEquiv L k p.1) p.2
        invFun := fun f => ((vecBlockEquiv L k).symm (Fin.init f), f (Fin.last L))
        left_inv := fun ⟨v1, v2⟩ => by
          apply Prod.ext
          · simp only [Fin.init_snoc, Equiv.symm_apply_apply]
          · simp only [Fin.snoc_last]
        right_inv := fun f => by
          simp only [Equiv.apply_symm_apply, Fin.snoc_init_self] }

def pvecBlockEquiv (L k : ℕ) : PVec (k * L) ≃ (Fin L → PVec k) :=
  ((vecBlockEquiv L k).prodCongr (vecBlockEquiv L k)).trans (Equiv.arrowProdEquivProdArrow _ _ _).symm

lemma pvecBlockEquiv_succ_castSucc (L k : ℕ) (v : PVec (k * L + k)) (j : Fin L) :
    pvecBlockEquiv (L + 1) k v j.castSucc =
      pvecBlockEquiv L k ((vecSplit (k * L) k v.1).1, (vecSplit (k * L) k v.2).1) j := by
  simp [pvecBlockEquiv, vecBlockEquiv, Fin.snoc_castSucc]

lemma pvecBlockEquiv_succ_last (L k : ℕ) (v : PVec (k * L + k)) :
    pvecBlockEquiv (L + 1) k v (Fin.last L) =
      ((vecSplit (k * L) k v.1).2, (vecSplit (k * L) k v.2).2) := by
  simp [pvecBlockEquiv, vecBlockEquiv, Fin.snoc_last]

/-- Number of nonzero `k`-qubit Pauli blocks. -/
def blockWeight (L k : ℕ) (v : PVec (k * L)) : ℕ :=
  (Finset.univ.filter fun j : Fin L => pvecBlockEquiv L k v j ≠ 0).card

/-- Cardinality of the radius-`q` block-Hamming ball over `PVec k`. -/
lemma card_blockBall (L k q : ℕ) :
    ((Finset.univ.filter fun v : PVec (k * L) => blockWeight L k v ≤ q).card : ℝ) =
      ∑ i ∈ Finset.range (q + 1), ((4 : ℝ) ^ k - 1) ^ i * ((L.choose i : ℕ) : ℝ) := by
  classical
  have hcard_nat : (Finset.univ.filter fun v : PVec (k * L) => blockWeight L k v ≤ q).card =
      ∑ i ∈ Finset.range (q + 1), (4 ^ k - 1) ^ i * L.choose i := by
    have hbij : (Finset.univ.filter fun v : PVec (k * L) => blockWeight L k v ≤ q).card =
        (Finset.univ.filter fun f : Fin L → PVec k =>
          (Finset.univ.filter fun j : Fin L => f j ≠ 0).card ≤ q).card := by
      refine Finset.card_bij (fun v _ => pvecBlockEquiv L k v) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact hv
      · intro v1 _ v2 _ h; exact (pvecBlockEquiv L k).injective h
      · intro f hf
        refine ⟨(pvecBlockEquiv L k).symm f, ?_, (pvecBlockEquiv L k).apply_symm_apply f⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
        change (Finset.univ.filter fun j : Fin L => pvecBlockEquiv L k ((pvecBlockEquiv L k).symm f) j ≠ 0).card ≤ q
        simpa only [(pvecBlockEquiv L k).apply_symm_apply] using hf
    rw [hbij]
    have hpart_i : (Finset.univ.filter fun f : Fin L → PVec k =>
          (Finset.univ.filter fun j : Fin L => f j ≠ 0).card ≤ q).card =
        ∑ i ∈ Finset.range (q + 1),
          (Finset.univ.filter fun f : Fin L → PVec k =>
            (Finset.univ.filter fun j : Fin L => f j ≠ 0).card = i).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_range]
        exact ⟨fun h => ⟨_, by omega, rfl⟩, fun ⟨i, hi, heq⟩ => by omega⟩
      · intro i _ j _ hij
        exact Finset.disjoint_left.mpr fun f h1 h2 =>
          hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart_i]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpart_s : (Finset.univ.filter fun f : Fin L → PVec k =>
          (Finset.univ.filter fun j : Fin L => f j ≠ 0).card = i).card =
        ∑ S ∈ Finset.powersetCard i (Finset.univ : Finset (Fin L)),
          (Finset.univ.filter fun f : Fin L → PVec k =>
            Finset.univ.filter (fun j : Fin L => f j ≠ 0) = S).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_powersetCard, Finset.subset_univ]
        exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨S, hS, heq⟩ => heq ▸ hS⟩
      · intro S _ T _ hST
        exact Finset.disjoint_left.mpr fun f h1 h2 =>
          hST ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart_s]
    have hsupp : ∀ S ∈ Finset.powersetCard i (Finset.univ : Finset (Fin L)),
        (Finset.univ.filter fun f : Fin L → PVec k =>
          Finset.univ.filter (fun j : Fin L => f j ≠ 0) = S).card = (4 ^ k - 1) ^ i := by
      intro S hS
      have hScard : S.card = i := (Finset.mem_powersetCard.mp hS).2
      have hcard_nz : Fintype.card {x : PVec k // x ≠ 0} = 4 ^ k - 1 := by
        have h1 : Fintype.card {x : PVec k // x = 0} = 1 :=
          Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨x, hx⟩ => Subtype.ext hx⟩
        rw [Fintype.card_subtype_compl, h1]
        simp [PVec, Vec, ← mul_pow]
      have hbij2 : (Finset.univ.filter fun f : Fin L → PVec k =>
            Finset.univ.filter (fun j : Fin L => f j ≠ 0) = S).card =
          Fintype.card (S → {x : PVec k // x ≠ 0}) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij
          (fun f hf j => ⟨f j.1, by
            have := (Finset.mem_filter.mp hf).2
            have hj : j.1 ∈ Finset.univ.filter (fun j : Fin L => f j ≠ 0) := this.symm ▸ j.2
            exact (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun f1 hf1 f2 hf2 heq => by
            funext j
            by_cases hj : j ∈ S
            · have hsub := congrFun heq ⟨j, hj⟩
              exact congrArg (fun x : {x : PVec k // x ≠ 0} => x.val) hsub
            · have h1 : f1 j = 0 := by
                by_contra hne
                have := (Finset.mem_filter.mp hf1).2
                exact hj (this ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
              have h2 : f2 j = 0 := by
                by_contra hne
                have := (Finset.mem_filter.mp hf2).2
                exact hj (this ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
              rw [h1, h2])
          (fun g _ => by
            let f : Fin L → PVec k := fun j => if hj : j ∈ S then (g ⟨j, hj⟩).1 else 0
            refine ⟨f, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
              constructor
              · intro hne; by_contra hj; simp [hj] at hne
              · intro hj; simp only [dif_pos hj]; exact (g ⟨j, hj⟩).2
            · funext ⟨j, hj⟩; apply Subtype.ext; simp [f, hj])
      rw [hbij2, Fintype.card_fun, hcard_nz, Fintype.card_coe, hScard]
    rw [Finset.sum_congr rfl hsupp, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  rw [hcard_nat]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (1 : ℕ) ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
  rw [Nat.cast_sub h1]
  push_cast; rfl

/-- Product probability tail equals the binomial tail of `blockWeight`. -/
lemma tail_eq_sum_blockWeight (L k q : ℕ) (P : PVec k → ℝ) (p : ℝ)
    (hsum : ∑ e : PVec k, P e = 1) (h0 : P 0 = 1 - p) :
    ∑ v : PVec (k * L), (if q < blockWeight L k v then ∏ j : Fin L, P (pvecBlockEquiv L k v j) else 0) =
      ∑ i ∈ Finset.range (L + 1), if q < i then p ^ i * (1 - p) ^ (L - i) * ((L.choose i : ℕ) : ℝ) else 0 := by
  have hnz_sum : ∑ e ∈ Finset.univ.erase (0 : PVec k), P e = p := by
    have := Finset.add_sum_erase Finset.univ P (Finset.mem_univ (0 : PVec k))
    linarith
  rw [← (pvecBlockEquiv L k).symm.sum_comp]
  have hrew : ∀ f : Fin L → PVec k,
      (if q < blockWeight L k ((pvecBlockEquiv L k).symm f) then
        ∏ j : Fin L, P (pvecBlockEquiv L k ((pvecBlockEquiv L k).symm f) j) else 0) =
      if q < (Finset.univ.filter fun j : Fin L => f j ≠ 0).card then ∏ j : Fin L, P (f j) else 0 := by
    intro f; simp only [blockWeight, Equiv.apply_symm_apply]
  simp_rw [hrew]
  have hsupp_sum : ∀ S : Finset (Fin L),
      ∑ f ∈ Finset.univ.filter (fun f : Fin L → PVec k =>
          Finset.univ.filter (fun j : Fin L => f j ≠ 0) = S),
        ∏ j : Fin L, P (f j) = p ^ S.card * (1 - p) ^ (L - S.card) := by
    intro S
    let Q : Fin L → Finset (PVec k) := fun j => if j ∈ S then Finset.univ.erase 0 else {0}
    have hset : Finset.univ.filter (fun f : Fin L → PVec k =>
          Finset.univ.filter (fun j : Fin L => f j ≠ 0) = S) = Fintype.piFinset Q := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, Q]
      constructor
      · intro h j
        by_cases hj : j ∈ S
        · rw [if_pos hj, Finset.mem_erase]
          have hj' : j ∈ Finset.univ.filter (fun j : Fin L => f j ≠ 0) := by rw [h]; exact hj
          exact ⟨(Finset.mem_filter.mp hj').2, Finset.mem_univ _⟩
        · rw [if_neg hj, Finset.mem_singleton]
          by_contra hne
          exact hj (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      · intro h; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hj' := h j
        by_cases hj : j ∈ S
        · rw [if_pos hj, Finset.mem_erase] at hj'; exact ⟨fun _ => hj, fun _ => hj'.1⟩
        · rw [if_neg hj, Finset.mem_singleton] at hj'; exact ⟨fun hne => (hne hj').elim, fun hc => (hj hc).elim⟩
    rw [hset]
    have hpi : ∑ f ∈ Fintype.piFinset Q, ∏ j : Fin L, P (f j) = ∏ j : Fin L, ∑ e ∈ Q j, P e := by
      calc ∑ f ∈ Fintype.piFinset Q, ∏ j : Fin L, P (f j)
          = ∑ g : (j : Fin L) → Q j, ∏ j : Fin L, P (g j).1 := by
              refine Finset.sum_bij (fun f hf j => ⟨f j, (Fintype.mem_piFinset.mp hf) j⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun f1 _ f2 _ heq => funext fun j => congrArg Subtype.val (congrFun heq j))
                (fun g _ => ⟨fun j => (g j).1, Fintype.mem_piFinset.mpr fun j => (g j).2, rfl⟩)
                (fun _ _ => rfl)
        _ = ∏ j : Fin L, ∑ e : Q j, P e.1 := (Fintype.prod_sum (fun j (e : Q j) => P e.1)).symm
        _ = ∏ j : Fin L, ∑ e ∈ Q j, P e :=
              Finset.prod_congr rfl fun j _ => Finset.sum_coe_sort (Q j) P
    rw [hpi]
    have hprod_split : ∏ j : Fin L, ∑ e ∈ Q j, P e =
        (∏ j ∈ S, ∑ e ∈ Q j, P e) * (∏ j ∈ Finset.univ \ S, ∑ e ∈ Q j, P e) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
    rw [hprod_split]
    have h1 : ∏ j ∈ S, ∑ e ∈ Q j, P e = p ^ S.card := by
      have : ∀ j ∈ S, ∑ e ∈ Q j, P e = p := fun j hj => by dsimp [Q]; rw [if_pos hj, hnz_sum]
      rw [Finset.prod_congr rfl this, Finset.prod_const]
    have h2 : ∏ j ∈ Finset.univ \ S, ∑ e ∈ Q j, P e = (1 - p) ^ (L - S.card) := by
      have : ∀ j ∈ Finset.univ \ S, ∑ e ∈ Q j, P e = 1 - p := fun j hj => by
        dsimp [Q]; rw [if_neg (Finset.mem_sdiff.mp hj).2, Finset.sum_singleton, h0]
      rw [Finset.prod_congr rfl this, Finset.prod_const,
        Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    rw [h1, h2]
  have hgroupS : ∑ f : Fin L → PVec k,
        (if q < (Finset.univ.filter fun j : Fin L => f j ≠ 0).card then ∏ j : Fin L, P (f j) else 0) =
      ∑ S : Finset (Fin L), if q < S.card then p ^ S.card * (1 - p) ^ (L - S.card) else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun f : Fin L → PVec k => Finset.univ.filter fun j : Fin L => f j ≠ 0)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hqS : q < S.card
    · rw [if_pos hqS]
      have hcongr : ∀ f ∈ Finset.univ.filter (fun f : Fin L → PVec k =>
            Finset.univ.filter (fun j : Fin L => f j ≠ 0) = S),
          (if q < (Finset.univ.filter fun j : Fin L => f j ≠ 0).card then ∏ j : Fin L, P (f j) else 0) =
          ∏ j : Fin L, P (f j) := fun f hf => by rw [(Finset.mem_filter.mp hf).2, if_pos hqS]
      rw [Finset.sum_congr rfl hcongr, hsupp_sum]
    · rw [if_neg hqS]
      exact Finset.sum_eq_zero fun f hf => by rw [(Finset.mem_filter.mp hf).2, if_neg hqS]
  rw [hgroupS]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (L + 1))
    (g := fun S : Finset (Fin L) => S.card)
    (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      have := Finset.card_le_univ S; rwa [Fintype.card_fin] at this)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hqi : q < i
  · rw [if_pos hqi]
    have hcongr : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin L) => S.card = i),
        (if q < S.card then p ^ S.card * (1 - p) ^ (L - S.card) else 0) =
        p ^ i * (1 - p) ^ (L - i) := fun S hS => by rw [(Finset.mem_filter.mp hS).2, if_pos hqi]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hfib : Finset.univ.filter (fun S : Finset (Fin L) => S.card = i) =
        Finset.powersetCard i (Finset.univ : Finset (Fin L)) := by
      ext S; simp [Finset.mem_powersetCard]
    rw [hfib, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · rw [if_neg hqi]
    exact Finset.sum_eq_zero fun S hS => by rw [(Finset.mem_filter.mp hS).2, if_neg hqi]

/-- Existence of a Clifford encoder `L` and unique-radius-`q` syndrome decoder `dec` with small collision probability. -/
lemma clifford_exists_good {t s k q : ℕ} (hm : t + s = k * (8 * q))
    (P : PVec (t + s) → ℝ) (hPnn : ∀ v, 0 ≤ P v) (hPsum : ∑ v : PVec (t + s), P v = 1) :
    ∃ (L : PVec (t + s) ≃ₗ[ZMod 2] PVec (t + s))
      (U : Matrix (Vec (t + s)) (Vec (t + s)) ℂ)
      (dec : Vec s → PVec (t + s)),
      Uᴴ * U = 1 ∧
      (∀ v : PVec (t + s), ∃ c : ℂ, ‖c‖ = 1 ∧ U * pauli v * Uᴴ = c • pauli (L v)) ∧
      ∑ v : PVec (t + s),
        (if (blockWeight (8 * q) k (hm ▸ v) ≤ q) ∧ dec (vecSplit t s (L v).1).2 ≠ v
         then P v else 0) ≤
        (∑ i ∈ Finset.range (q + 1), ((4 : ℝ) ^ k - 1) ^ i * (((8 * q).choose i : ℕ) : ℝ)) /
          ((2 : ℝ) ^ s) := by
  classical
  let m := t + s
  let G := cliffordSubgroup m
  let _ : Fintype G := Fintype.ofFinite G
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    have hne : Nonempty G := ⟨⟨1, G.one_mem⟩⟩
    exact_mod_cast Fintype.card_pos_iff.mpr hne
  let syn (L : PVec m ≃ₗ[ZMod 2] PVec m) (e : PVec m) : Vec s := (vecSplit t s (L e).1).2
  let kerPred (u : PVec m) : Prop := (vecSplit t s u.1).2 = 0
  have hker0 : kerPred 0 := by ext j; simp [kerPred, vecSplit]
  have hker_card : (Finset.univ.filter kerPred).card = 2 ^ (2 * m - s) := by
    have hbij : (Finset.univ.filter kerPred).card =
        Fintype.card (Vec t × Vec m) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun u _ => ((vecSplit t s u.1).1, u.2))
        (fun _ _ => Finset.mem_univ _)
        (fun u1 hu1 u2 hu2 heq => by
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          have hz1 := (Finset.mem_filter.mp hu1).2
          have hz2 := (Finset.mem_filter.mp hu2).2
          exact Prod.ext ((vecSplit t s).injective (Prod.ext h1 (hz1.trans hz2.symm))) h2)
        (fun p _ => by
          refine ⟨((vecSplit t s).symm (p.1, 0), p.2), ?_, ?_⟩
          · simp [Finset.mem_filter, kerPred]
          · simp)
    rw [hbij]
    simp only [Fintype.card_prod, Vec, Fintype.card_pi, ZMod.card, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [← pow_add]; congr 1; omega
  have hsyn_prob : ∀ w : PVec m, w ≠ 0 →
      ((Finset.univ.filter fun L : G => syn L.val w = 0).card : ℝ) ≤
        (Fintype.card G : ℝ) / ((2 : ℝ) ^ s) := by
    intro w hw
    have hcard := clifford_hit_subspace_card kerPred hker0 hw
    rw [hker_card] at hcard
    have hcard_r : ((Finset.univ.filter fun L : G => syn L.val w = 0).card : ℝ) *
        ((2 : ℝ) ^ (2 * m) - 1) = (Fintype.card G : ℝ) * ((2 : ℝ) ^ (2 * m - s) - 1) := by
      have h1 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow _ 2 (by norm_num)
      have h2 : 1 ≤ 2 ^ (2 * m - s) := Nat.one_le_pow _ 2 (by norm_num)
      have hc := congrArg (Nat.cast : ℕ → ℝ) hcard
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2] at hc
      push_cast at hc
      exact hc
    have hpow : (2 : ℝ) ^ (2 * m - s) * (2 : ℝ) ^ s = (2 : ℝ) ^ (2 * m) := by
      rw [← pow_add]; congr 1; omega
    have h2s_ge : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m) - 1 := by
      have : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
        have hpos_m : 1 ≤ 2 * m := by
          by_contra h; have hm0 : m = 0 := by omega
          have : w = 0 := Prod.ext (funext fun i => Fin.elim0 (hm0 ▸ i)) (funext fun i => Fin.elim0 (hm0 ▸ i))
          exact hw this
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ (2 * m) := pow_le_pow_right₀ (by norm_num) hpos_m
      linarith
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ s)]
    have hmul : ((Finset.univ.filter fun L : G => syn L.val w = 0).card : ℝ) * (2 : ℝ) ^ s *
        ((2 : ℝ) ^ (2 * m) - 1) ≤ (Fintype.card G : ℝ) * ((2 : ℝ) ^ (2 * m) - 1) := by
      calc
        ((Finset.univ.filter fun L : G => syn L.val w = 0).card : ℝ) * (2 : ℝ) ^ s *
            ((2 : ℝ) ^ (2 * m) - 1)
            = ((Finset.univ.filter fun L : G => syn L.val w = 0).card : ℝ) *
                ((2 : ℝ) ^ (2 * m) - 1) * (2 : ℝ) ^ s := by ring
        _ = (Fintype.card G : ℝ) * ((2 : ℝ) ^ (2 * m - s) - 1) * (2 : ℝ) ^ s := by rw [hcard_r]
        _ = (Fintype.card G : ℝ) * ((2 : ℝ) ^ (2 * m) - (2 : ℝ) ^ s) := by rw [mul_assoc, sub_mul, hpow, one_mul]
        _ ≤ (Fintype.card G : ℝ) * ((2 : ℝ) ^ (2 * m) - 1) :=
              mul_le_mul_of_nonneg_left (by linarith) hGpos.le
    exact le_of_mul_le_mul_right hmul hden_pos
  let Ball : Finset (PVec m) := Finset.univ.filter fun v : PVec m => blockWeight (8 * q) k (hm ▸ v) ≤ q
  have hBall_card : (Ball.card : ℝ) =
      ∑ i ∈ Finset.range (q + 1), ((4 : ℝ) ^ k - 1) ^ i * (((8 * q).choose i : ℕ) : ℝ) := by
    rw [← card_blockBall (8 * q) k q]
    congr 1
    have haux : ∀ (a : ℕ) (h : a = k * (8 * q)),
        (Finset.univ.filter fun v : PVec a => blockWeight (8 * q) k (h ▸ v) ≤ q).card =
        (Finset.univ.filter fun u : PVec (k * (8 * q)) => blockWeight (8 * q) k u ≤ q).card := by
      rintro _ rfl; rfl
    exact haux (t + s) hm
  let bad (L : G) (v : PVec m) : Prop := ∃ e ∈ Ball, e ≠ v ∧ syn L.val (e + v) = 0
  have hbad_prob : ∀ v ∈ Ball,
      ((Finset.univ.filter fun L : G => bad L v).card : ℝ) ≤
        (Fintype.card G : ℝ) * ((Ball.card : ℝ) / ((2 : ℝ) ^ s)) := by
    intro v _
    have hsub : Finset.univ.filter (fun L : G => bad L v) ⊆
        (Ball.erase v).biUnion fun e => Finset.univ.filter (fun L : G => syn L.val (e + v) = 0) := by
      intro L hL
      obtain ⟨e, heB, hev, hsyn⟩ := (Finset.mem_filter.mp hL).2
      exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_erase.mpr ⟨hev, heB⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ L, hsyn⟩⟩
    have hle1 : ((Finset.univ.filter fun L : G => bad L v).card : ℝ) ≤
        ∑ e ∈ Ball.erase v, ((Finset.univ.filter fun L : G => syn L.val (e + v) = 0).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hle2 : ∑ e ∈ Ball.erase v, ((Finset.univ.filter fun L : G => syn L.val (e + v) = 0).card : ℝ) ≤
        ∑ _e ∈ Ball.erase v, ((Fintype.card G : ℝ) / ((2 : ℝ) ^ s)) := by
      refine Finset.sum_le_sum fun e he => hsyn_prob (e + v) fun h0 => ?_
      have hev := (Finset.mem_erase.mp he).1
      exact hev (Prod.ext (vec_eq_of_add_eq_zero (congrArg Prod.fst h0))
        (vec_eq_of_add_eq_zero (congrArg Prod.snd h0)))
    have hle3 : ((Ball.erase v).card : ℝ) ≤ (Ball.card : ℝ) := by
      exact_mod_cast Finset.card_erase_le
    calc
      ((Finset.univ.filter fun L : G => bad L v).card : ℝ)
          ≤ ((Ball.erase v).card : ℝ) * ((Fintype.card G : ℝ) / ((2 : ℝ) ^ s)) := by
            simpa [Finset.sum_const, nsmul_eq_mul] using hle1.trans hle2
      _ ≤ (Ball.card : ℝ) * ((Fintype.card G : ℝ) / ((2 : ℝ) ^ s)) :=
            mul_le_mul_of_nonneg_right hle3 (by positivity)
      _ = (Fintype.card G : ℝ) * ((Ball.card : ℝ) / ((2 : ℝ) ^ s)) := by ring
  let err (L : G) : ℝ := ∑ v ∈ Ball, if bad L v then P v else 0
  have hsum_L : ∑ L : G, err L ≤ (Fintype.card G : ℝ) * ((Ball.card : ℝ) / ((2 : ℝ) ^ s)) := by
    calc
      ∑ L : G, err L
          = ∑ v ∈ Ball, ∑ L : G, (if bad L v then P v else 0) := Finset.sum_comm
      _ = ∑ v ∈ Ball, ((Finset.univ.filter fun L : G => bad L v).card : ℝ) * P v := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ Ball, ((Fintype.card G : ℝ) * ((Ball.card : ℝ) / ((2 : ℝ) ^ s))) * P v :=
            Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_right (hbad_prob v hv) (hPnn v)
      _ = ((Fintype.card G : ℝ) * ((Ball.card : ℝ) / ((2 : ℝ) ^ s))) * ∑ v ∈ Ball, P v := by
            rw [Finset.mul_sum]
      _ ≤ ((Fintype.card G : ℝ) * ((Ball.card : ℝ) / ((2 : ℝ) ^ s))) * ∑ v : PVec m, P v :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg hPnn) (by positivity)
      _ = (Fintype.card G : ℝ) * ((Ball.card : ℝ) / ((2 : ℝ) ^ s)) := by rw [hPsum, mul_one]
  have hexL : ∃ L : G, err L ≤ (Ball.card : ℝ) / ((2 : ℝ) ^ s) := by
    by_contra hall
    push Not at hall
    have hgt : (Fintype.card G : ℝ) * ((Ball.card : ℝ) / ((2 : ℝ) ^ s)) < ∑ L : G, err L := by
      have hne : (Finset.univ : Finset G).Nonempty := ⟨⟨1, G.one_mem⟩, Finset.mem_univ _⟩
      have := Finset.sum_lt_sum_of_nonempty hne fun L _ => hall L
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    linarith
  obtain ⟨L, hLerr⟩ := hexL
  obtain ⟨U, hU, hUL⟩ := L.property
  let dec (y : Vec s) : PVec m := if h : ∃ e ∈ Ball, syn L.val e = y then h.choose else 0
  refine ⟨L.val, U, dec, hU, hUL, ?_⟩
  rw [← hBall_card]
  refine le_trans ?_ hLerr
  rw [show (∑ v : PVec m, if blockWeight (8 * q) k (hm ▸ v) ≤ q ∧ dec (syn L.val v) ≠ v then P v else 0) =
      ∑ v ∈ Ball, if dec (syn L.val v) ≠ v then P v else 0 by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => by
      by_cases hv : blockWeight (8 * q) k (hm ▸ v) ≤ q <;> by_cases hd : dec (syn L.val v) ≠ v <;>
        simp [hv, hd]]
  refine Finset.sum_le_sum fun v hv => ?_
  by_cases hne : dec (syn L.val v) ≠ v
  · rw [if_pos hne]
    have hbad : bad L v := by
      have hex : ∃ e ∈ Ball, syn L.val e = syn L.val v := ⟨v, hv, rfl⟩
      let e := hex.choose
      have he : e ∈ Ball ∧ syn L.val e = syn L.val v := hex.choose_spec
      have hdec_eq : dec (syn L.val v) = e := dif_pos hex
      refine ⟨e, he.1, hdec_eq ▸ hne, ?_⟩
      dsimp [syn]
      rw [map_add, Prod.fst_add, show (vecSplit t s ((L.val e).1 + (L.val v).1)).2 =
        (vecSplit t s (L.val e).1).2 + (vecSplit t s (L.val v).1).2 from rfl,
        show (vecSplit t s (L.val e).1).2 = syn L.val e from rfl, he.2, vec_add_self]
    rw [if_pos hbad]
  · rw [if_neg hne]
    split_ifs <;> [exact hPnn v; exact le_rfl]

/-- Tensor an active infinite-mode amplitude `ψ` with an `m`-qubit matrix `χ` on the spectator register. -/
noncomputable def liftAmp {m : ℕ} (ψ : Amplitude) (χ : Matrix (Vec m) (Vec m) ℂ) : Amplitude :=
  fun a b =>
    if (Nat.unpair a).2 < 2 ^ m ∧ (Nat.unpair b).2 < 2 ^ m then
      ψ (Nat.unpair a).1 (Nat.unpair b).1 * χ (finToVec (Nat.unpair a).2) (finToVec (Nat.unpair b).2)
    else 0

lemma liftAmp_initial_zero : liftAmp initial (fun _ _ => (1 : ℂ) : Matrix (Vec 0) (Vec 0) ℂ) = initial := by
  ext a b; unfold liftAmp initial
  by_cases ha : (Nat.unpair a).2 < 1 ∧ (Nat.unpair b).2 < 1
  · have h1 : (Nat.unpair a).2 = 0 := by omega
    have h2 : (Nat.unpair b).2 = 0 := by omega
    have ha0 : (Nat.unpair a).1 = 0 ↔ a = 0 :=
      ⟨fun h => by rw [← Nat.pair_unpair a, h, h1]; rfl,
       fun h => by subst h; simp⟩
    have hb0 : (Nat.unpair b).1 = 0 ↔ b = 0 :=
      ⟨fun h => by rw [← Nat.pair_unpair b, h, h2]; rfl,
       fun h => by subst h; simp⟩
    simp [ha, ha0, hb0]
  · have hne : ¬ (a = 0 ∧ b = 0) := by rintro ⟨rfl, rfl⟩; simp at ha
    simp only [pow_zero] at ha ⊢
    rw [if_neg ha, if_neg hne]

/-- Lift an instrument `K` to act on the active mode `(Nat.unpair a).1`, leaving spectator `(Nat.unpair a).2` fixed. -/
def liftInstrument (K : Instrument) : Instrument where
  entry r a i :=
    if (Nat.unpair a).2 = (Nat.unpair i).2 then K.entry r (Nat.unpair a).1 (Nat.unpair i).1 else 0
  complete i j := by
    let s := (Nat.unpair i).2
    let e : ℕ × ℕ → ℕ × ℕ := fun z => (z.1, Nat.pair z.2 s)
    have he : Function.Injective e := fun ⟨r1, a1⟩ ⟨r2, a2⟩ h => by
      simp only [e, Prod.mk.injEq] at h
      exact Prod.ext h.1 (by have := congrArg (fun x => (Nat.unpair x).1) h.2; simpa using this)
    by_cases hs : (Nat.unpair i).2 = (Nat.unpair j).2
    · have hij : ((Nat.unpair i).1 = (Nat.unpair j).1) ↔ (i = j) :=
        ⟨fun h => by rw [← Nat.pair_unpair i, ← Nat.pair_unpair j, h, hs], fun h => by rw [h]⟩
      have hK := K.complete (Nat.unpair i).1 (Nat.unpair j).1
      rw [if_congr hij rfl rfl] at hK
      refine (he.hasSum_iff
        (f := fun z : ℕ × ℕ =>
          star (if (Nat.unpair z.2).2 = (Nat.unpair i).2 then K.entry z.1 (Nat.unpair z.2).1 (Nat.unpair i).1 else 0) *
          (if (Nat.unpair z.2).2 = (Nat.unpair j).2 then K.entry z.1 (Nat.unpair z.2).1 (Nat.unpair j).1 else 0))
        (fun z hz => by
          have h2ne : (Nat.unpair z.2).2 ≠ s := fun h2 =>
            hz ⟨(z.1, (Nat.unpair z.2).1), by change (z.1, Nat.pair (Nat.unpair z.2).1 s) = z; rw [← h2, Nat.pair_unpair]⟩
          simp [s, h2ne])).mp ?_
      exact hK.congr_fun fun z => by simp [e, s, hs.symm]
    · have h0 : (fun z : ℕ × ℕ =>
          star (if (Nat.unpair z.2).2 = (Nat.unpair i).2 then K.entry z.1 (Nat.unpair z.2).1 (Nat.unpair i).1 else 0) *
          (if (Nat.unpair z.2).2 = (Nat.unpair j).2 then K.entry z.1 (Nat.unpair z.2).1 (Nat.unpair j).1 else 0)) =
          fun _ => 0 := funext fun z => by
        by_cases h2 : (Nat.unpair z.2).2 = (Nat.unpair i).2
        · have hne : (Nat.unpair z.2).2 ≠ (Nat.unpair j).2 := by omega
          rw [if_pos h2, if_neg hne, mul_zero]
        · rw [if_neg h2, star_zero, zero_mul]
      rw [h0, if_neg (show i ≠ j from fun h => hs (by rw [h]))]
      exact hasSum_zero

lemma onAlice_liftInstrument {m : ℕ} (K : Instrument) (r : ℕ) (ψ : Amplitude)
    (χ : Matrix (Vec m) (Vec m) ℂ) :
    onAlice (liftInstrument K) r (liftAmp ψ χ) = liftAmp (onAlice K r ψ) χ := by
  ext a b; unfold onAlice liftInstrument liftAmp
  by_cases hs : (Nat.unpair a).2 < 2 ^ m ∧ (Nat.unpair b).2 < 2 ^ m
  · rw [if_pos hs]
    rw [tsum_pair_snd (Nat.unpair a).2 _ (fun x hx => by simp [hx.symm])]
    simp only [Nat.unpair_pair, ite_true, hs, and_self]
    rw [← tsum_mul_right]
    refine tsum_congr fun i => by ring
  · rw [if_neg hs]
    rw [show (fun i : ℕ => _) = fun _ => (0 : ℂ) from funext fun i => by
      by_cases h2 : (Nat.unpair a).2 = (Nat.unpair i).2
      · have hnot : ¬ ((Nat.unpair i).2 < 2 ^ m ∧ (Nat.unpair b).2 < 2 ^ m) := by omega
        simp [h2, hnot]
      · simp [h2]]
    simp

lemma onBob_liftInstrument {m : ℕ} (K : Instrument) (r : ℕ) (ψ : Amplitude)
    (χ : Matrix (Vec m) (Vec m) ℂ) :
    onBob (liftInstrument K) r (liftAmp ψ χ) = liftAmp (onBob K r ψ) χ := by
  ext a b; unfold onBob liftInstrument liftAmp
  by_cases hs : (Nat.unpair a).2 < 2 ^ m ∧ (Nat.unpair b).2 < 2 ^ m
  · rw [if_pos hs]
    rw [tsum_pair_snd (Nat.unpair b).2 _ (fun x hx => by simp [hx.symm])]
    simp only [Nat.unpair_pair, ite_true, hs, and_self]
    rw [← tsum_mul_right]
    refine tsum_congr fun i => by ring
  · rw [if_neg hs]
    rw [show (fun i : ℕ => _) = fun _ => (0 : ℂ) from funext fun i => by
      by_cases h2 : (Nat.unpair b).2 = (Nat.unpair i).2
      · have hnot : ¬ ((Nat.unpair a).2 < 2 ^ m ∧ (Nat.unpair i).2 < 2 ^ m) := by omega
        simp [h2, hnot]
      · simp [h2]]
    simp

/-- Permutation swapping the photon mode and spectator register: `pair (pair r p) s ↔ pair (pair r s) p`. -/
def swapSpecPhoton : ℕ ≃ ℕ where
  toFun a :=
    let rp := Nat.unpair (Nat.unpair a).1
    let s := (Nat.unpair a).2
    Nat.pair (Nat.pair rp.1 s) rp.2
  invFun a :=
    let rs := Nat.unpair (Nat.unpair a).1
    let p := (Nat.unpair a).2
    Nat.pair (Nat.pair rs.1 p) rs.2
  left_inv a := by simp only [Nat.unpair_pair, Nat.pair_unpair]
  right_inv a := by simp only [Nat.unpair_pair, Nat.pair_unpair]

lemma channel_liftAmp {t : ℝ} {m : ℕ} (l g : ℕ) (ψ : Amplitude) (χ : Matrix (Vec m) (Vec m) ℂ) :
    onBob (equivInstrument swapSpecPhoton) 0
      (throughChannel t l g (onAlice (equivInstrument swapSpecPhoton) 0 (liftAmp ψ χ))) =
      liftAmp (throughChannel t l g ψ) χ := by
  ext a b
  rw [onBob_equivInstrument_zero, onAlice_equivInstrument_zero]
  unfold throughChannel liftAmp
  dsimp only [swapSpecPhoton, Equiv.coe_fn_symm_mk]
  simp only [Nat.unpair_pair]
  by_cases hg : g ≤ (Nat.unpair b).1.unpair.2
  · rw [if_pos hg, if_pos hg]
    by_cases hs : (Nat.unpair a).2 < 2 ^ m ∧ (Nat.unpair b).2 < 2 ^ m
    · rw [if_pos hs, if_pos hs]
      simp only [Nat.unpair_pair, mul_assoc]
    · rw [if_neg hs, if_neg hs, mul_zero]
  · rw [if_neg hg, if_neg hg]
    split_ifs <;> simp

/-- Measure residual active memory `z = a_act / 2^k`, packing `(spec, i)` into `Vec (m + k)`. -/
def measRemInstrument (m k : ℕ) : Instrument :=
  injInstrument
    (fun idx =>
      let act := (Nat.unpair idx).1
      let s := (Nat.unpair idx).2
      if s < 2 ^ m then
        (act / 2 ^ k, vecToFinVal ((vecSplit m k).symm (finToVec s, finToVec (act % 2 ^ k))))
      else (0, 2 ^ (m + k) + idx))
    (fun r a =>
      if a < 2 ^ (m + k) then
        let sp := vecSplit m k (finToVec a)
        some (Nat.pair (r * 2 ^ k + vecToFinVal sp.2) (vecToFinVal sp.1))
      else if r = 0 ∧ 2 ^ (m + k) ≤ a then
        let idx := a - 2 ^ (m + k)
        if 2 ^ m ≤ (Nat.unpair idx).2 then some idx else none
      else none)
    (by
      intro r a idx
      have h2k : 0 < 2 ^ k := by positivity
      by_cases ha : a < 2 ^ (m + k)
      · rw [if_pos ha, Option.some.injEq]
        by_cases hs : (Nat.unpair idx).2 < 2 ^ m
        · rw [if_pos hs, Prod.mk.injEq]
          constructor
          · intro h; subst h
            simp only [Nat.unpair_pair]
            have hrem := vecToFinVal_lt (vecSplit m k (finToVec a)).2
            have hdiv : (r * 2 ^ k + vecToFinVal (vecSplit m k (finToVec a)).2) / 2 ^ k = r := by
              rw [mul_comm r (2 ^ k), Nat.mul_add_div h2k, Nat.div_eq_of_lt hrem, add_zero]
            have hmod : (r * 2 ^ k + vecToFinVal (vecSplit m k (finToVec a)).2) % 2 ^ k =
                vecToFinVal (vecSplit m k (finToVec a)).2 := by
              rw [mul_comm r (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
            rw [hdiv, hmod, finToVec_vecToFinVal, finToVec_vecToFinVal,
              (vecSplit m k).symm_apply_apply, vecToFinVal_finToVec ha]
            exact ⟨rfl, rfl⟩
          · rintro ⟨hr, haeq⟩
            have hsp := congrArg (vecSplit m k ∘ (finToVec : ℕ → Vec (m + k))) haeq
            simp only [Function.comp_apply, finToVec_vecToFinVal, (vecSplit m k).apply_symm_apply] at hsp
            have h1 := congrArg (vecToFinVal ∘ Prod.fst) hsp
            have h2 := congrArg (vecToFinVal ∘ Prod.snd) hsp
            simp only [Function.comp_apply, vecToFinVal_finToVec hs,
              vecToFinVal_finToVec (Nat.mod_lt _ h2k)] at h1 h2
            rw [← Nat.pair_unpair idx, ← h1, ← h2, ← hr, Nat.div_add_mod']
        · rw [if_neg hs, Prod.mk.injEq]
          constructor
          · intro h; subst h
            have hlt := vecToFinVal_lt (vecSplit m k (finToVec a)).1
            have : vecToFinVal (vecSplit m k (finToVec a)).1 =
                (Nat.unpair (Nat.pair (r * 2 ^ k + vecToFinVal (vecSplit m k (finToVec a)).2)
                  (vecToFinVal (vecSplit m k (finToVec a)).1))).2 := by rw [Nat.unpair_pair]
            omega
          · rintro ⟨_, haeq⟩; omega
      · rw [if_neg ha]
        by_cases h2 : r = 0 ∧ 2 ^ (m + k) ≤ a
        · rcases h2 with ⟨hr0, hage⟩
          rw [if_pos ⟨hr0, hage⟩]
          by_cases hs' : 2 ^ m ≤ (Nat.unpair (a - 2 ^ (m + k))).2
          · rw [if_pos hs', Option.some.injEq]
            by_cases hs : (Nat.unpair idx).2 < 2 ^ m
            · rw [if_pos hs, Prod.mk.injEq]
              constructor
              · intro h; exfalso
                have h1 := congrArg (fun x => (Nat.unpair x).2) h
                omega
              · rintro ⟨_, haeq⟩
                have hlt := vecToFinVal_lt ((vecSplit m k).symm (finToVec (Nat.unpair idx).2, finToVec ((Nat.unpair idx).1 % 2 ^ k)))
                omega
            · rw [if_neg hs, Prod.mk.injEq]
              constructor
              · intro h; exact ⟨hr0.symm, by omega⟩
              · rintro ⟨_, haeq⟩; omega
          · rw [if_neg hs']; simp only [reduceCtorEq, false_iff]
            by_cases hs : (Nat.unpair idx).2 < 2 ^ m
            · rw [if_pos hs, Prod.mk.injEq]; rintro ⟨_, haeq⟩
              have hlt := vecToFinVal_lt ((vecSplit m k).symm (finToVec (Nat.unpair idx).2, finToVec ((Nat.unpair idx).1 % 2 ^ k)))
              omega
            · rw [if_neg hs, Prod.mk.injEq]; rintro ⟨_, haeq⟩
              exact hs' (by rw [show a - 2 ^ (m + k) = idx by omega]; exact Nat.le_of_not_lt hs)
        · rw [if_neg h2]; simp only [reduceCtorEq, false_iff]
          by_cases hs : (Nat.unpair idx).2 < 2 ^ m
          · rw [if_pos hs, Prod.mk.injEq]; rintro ⟨_, haeq⟩
            exact ha (haeq ▸ vecToFinVal_lt _)
          · rw [if_neg hs, Prod.mk.injEq]; rintro ⟨hr, haeq⟩
            exact h2 ⟨hr.symm, by omega⟩)

lemma onAlice_bob_measRem (m k r1 r2 : ℕ) (ψ : Amplitude) (χ : Matrix (Vec m) (Vec m) ℂ) :
    onBob (measRemInstrument m k) r2 (onAlice (measRemInstrument m k) r1 (liftAmp ψ χ)) =
      ampOfMat (fun i j : Vec (m + k) =>
        χ (vecSplit m k i).1 (vecSplit m k j).1 *
        ψ (r1 * 2 ^ k + vecToFinVal (vecSplit m k i).2)
          (r2 * 2 ^ k + vecToFinVal (vecSplit m k j).2)) := by
  ext a b
  rw [measRemInstrument, onBob_injInstrument]
  by_cases hb : b < 2 ^ (m + k)
  · rw [if_pos hb]; dsimp only; rw [onAlice_injInstrument]
    by_cases ha : a < 2 ^ (m + k)
    · rw [if_pos ha]
      have h1 := vecToFinVal_lt (vecSplit m k (finToVec a)).1
      have h2 := vecToFinVal_lt (vecSplit m k (finToVec b)).1
      simp only [liftAmp, Nat.unpair_pair, h1, h2, and_self, ite_true, finToVec_vecToFinVal,
        ampOfMat, ha, hb, mul_comm]
    · simp only [ampOfMat, ha, false_and, ite_false]
      by_cases h2 : r1 = 0 ∧ 2 ^ (m + k) ≤ a
      · rw [if_pos h2]
        by_cases hs' : 2 ^ m ≤ (Nat.unpair (a - 2 ^ (m + k))).2
        · rw [if_pos hs']; dsimp only
          simp [liftAmp, show ¬ (Nat.unpair (a - 2 ^ (m + k))).2 < 2 ^ m by omega]
        · rw [if_neg hs']
      · rw [if_neg h2]
  · simp only [ampOfMat, hb, and_false, ite_false]
    by_cases h2 : r2 = 0 ∧ 2 ^ (m + k) ≤ b
    · rw [if_pos h2]
      by_cases hs' : 2 ^ m ≤ (Nat.unpair (b - 2 ^ (m + k))).2
      · rw [if_pos hs']; dsimp only; rw [onAlice_injInstrument]
        cases (if a < 2 ^ (m + k) then
            some (Nat.pair (r1 * 2 ^ k + vecToFinVal (vecSplit m k (finToVec a)).2)
              (vecToFinVal (vecSplit m k (finToVec a)).1))
          else if r1 = 0 ∧ 2 ^ (m + k) ≤ a then
            if 2 ^ m ≤ (Nat.unpair (a - 2 ^ (m + k))).2 then some (a - 2 ^ (m + k)) else none
          else none) <;>
          simp [liftAmp, show ¬ (Nat.unpair (b - 2 ^ (m + k))).2 < 2 ^ m by omega]
      · rw [if_neg hs']
    · rw [if_neg h2]

private def blockAmpEquiv (k : ℕ) : (ℕ × ℕ) × (Vec k × Vec k) ≃ ℕ × ℕ where
  toFun q := (q.1.1 * 2 ^ k + vecToFinVal q.2.1, q.1.2 * 2 ^ k + vecToFinVal q.2.2)
  invFun p := ((p.1 / 2 ^ k, p.2 / 2 ^ k), (finToVec (p.1 % 2 ^ k), finToVec (p.2 % 2 ^ k)))
  left_inv := fun ⟨⟨z1, z2⟩, ⟨i, j⟩⟩ => by
    have h2k : 0 < 2 ^ k := by positivity
    have hi := vecToFinVal_lt i; have hj := vecToFinVal_lt j
    simp only [Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [mul_comm z1 (2 ^ k), Nat.mul_add_div h2k, Nat.div_eq_of_lt hi, add_zero]
    · rw [mul_comm z2 (2 ^ k), Nat.mul_add_div h2k, Nat.div_eq_of_lt hj, add_zero]
    · rw [mul_comm z1 (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt hi, finToVec_vecToFinVal]
    · rw [mul_comm z2 (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt hj, finToVec_vecToFinVal]
  right_inv := fun ⟨a, b⟩ => by
    have h2k : 0 < 2 ^ k := by positivity
    simp only [vecToFinVal_finToVec (Nat.mod_lt _ h2k), Nat.div_add_mod']

private lemma tsum_prod_fintype {α β : Type*} [Fintype β] (g : α × β → ℝ) (hg : Summable g) :
    ∑' a : α, ∑' b : β, g (a, b) = ∑' p : α × β, g p :=
  (hg.tsum_prod' (fun _ => (hasSum_fintype _).summable)).symm

private lemma tsum_finsetSum_swap {α β : Type*} (s : Finset α) (f : α → β → ℝ)
    (hf : ∀ a ∈ s, Summable (f a)) :
    ∑ a ∈ s, ∑' b : β, f a b = ∑' b : β, ∑ a ∈ s, f a b :=
  (Summable.tsum_finsetSum hf).symm

private lemma tsum_block_parseval {α ι : Type*} [Fintype ι] [Fintype α]
    (e : (ℕ × ℕ) × α ≃ ℕ × ℕ) (f : ℕ × ℕ → ℝ) (hnn : ∀ p, 0 ≤ f p) (hf : Summable f)
    (g : ι → ℕ × ℕ → ℝ) (hgnn : ∀ i z, 0 ≤ g i z)
    (hparse : ∀ z : ℕ × ℕ, ∑' a : α, f (e (z, a)) = ∑ i : ι, g i z) :
    (∀ i : ι, Summable (g i)) ∧ ∑ i : ι, ∑' z : ℕ × ℕ, g i z = ∑' p : ℕ × ℕ, f p := by
  have hs_e : Summable (fun q : (ℕ × ℕ) × α => f (e q)) := (e.summable_iff (f := f)).mpr hf
  have hs_z : Summable (fun z : ℕ × ℕ => ∑ i : ι, g i z) := by
    have h := ((summable_prod_of_nonneg (f := fun q : (ℕ × ℕ) × α => f (e q)) (fun q => hnn (e q))).mp hs_e).2
    have heq : (fun z : ℕ × ℕ => ∑' a : α, f (e (z, a))) = fun z => ∑ i : ι, g i z := funext hparse
    rwa [heq] at h
  have hs_i : ∀ i : ι, Summable (g i) := fun i =>
    Summable.of_nonneg_of_le (hgnn i)
      (fun z => Finset.single_le_sum (fun u _ => hgnn u z) (Finset.mem_univ i)) hs_z
  refine ⟨hs_i, ?_⟩
  rw [tsum_finsetSum_swap Finset.univ g (fun i _ => hs_i i)]
  rw [tsum_congr fun z => (hparse z).symm, tsum_prod_fintype (fun q : (ℕ × ℕ) × α => f (e q)) hs_e]
  exact e.tsum_eq f

private lemma seqProto_finish_sum (k : ℕ) (ψ : Amplitude) (hψ : L2 ψ) :
    (∀ v : PVec k, Summable (fun z : ℕ × ℕ =>
      ‖bellCoeff v (fun i j => ψ (z.1 * 2 ^ k + vecToFinVal i) (z.2 * 2 ^ k + vecToFinVal j))‖ ^ 2)) ∧
    ∑ v : PVec k, ∑' z : ℕ × ℕ,
      ‖bellCoeff v (fun i j => ψ (z.1 * 2 ^ k + vecToFinVal i) (z.2 * 2 ^ k + vecToFinVal j))‖ ^ 2 =
      normSq ψ :=
  tsum_block_parseval (blockAmpEquiv k) (fun p => ‖ψ p.1 p.2‖ ^ 2) (fun _ => sq_nonneg _) hψ
    (fun v z => ‖bellCoeff v (fun i j => ψ (z.1 * 2 ^ k + vecToFinVal i) (z.2 * 2 ^ k + vecToFinVal j))‖ ^ 2)
    (fun _ _ => sq_nonneg _)
    (fun z => by
      let M : Matrix (Vec k) (Vec k) ℂ := fun i j => ψ (z.1 * 2 ^ k + vecToFinVal i) (z.2 * 2 ^ k + vecToFinVal j)
      rw [tsum_fintype, Fintype.sum_prod_type]
      exact (bellCoeff_parseval M).symm)

/-- Compose any protocol `f` (outputting `2^k`) before a Pauli-twirled continuation `h` on `m + k` qubits. -/
lemma seqProto {t : ℝ} (ht : 0 < t) {k n d : ℕ}
    {f : Amplitude → ℝ} (hf : Protocol t (2 ^ k) n f) :
    ∃ P : PVec k → Amplitude → ℝ,
      (∀ v ψ, 0 ≤ P v ψ) ∧
      (∀ ψ, L2 ψ → ∑ v : PVec k, P v ψ = normSq ψ) ∧
      (∀ ψ, P 0 ψ = f ψ) ∧
      (∀ (m nRest : ℕ) (h : Amplitude → ℝ) (W : PVec (m + k) → ℝ),
        Protocol t d nRest h →
        (∀ v, 0 ≤ W v ∧ W v ≤ 1) →
        (∀ ξ : Matrix (Vec (m + k)) (Vec (m + k)) ℂ,
          h (ampOfMat ξ) = ∑ v : PVec (m + k), W v * ‖bellCoeff v ξ‖ ^ 2) →
        ∃ g : Amplitude → ℝ, Protocol t d (n + nRest) g ∧
          ∀ (ψ : Amplitude) (χ : Matrix (Vec m) (Vec m) ℂ), L2 ψ →
            g (liftAmp ψ χ) =
              ∑ v : PVec (m + k),
                W v * ‖bellCoeff ((vecSplit m k v.1).1, (vecSplit m k v.2).1) χ‖ ^ 2 *
                  P ((vecSplit m k v.1).2, (vecSplit m k v.2).2) ψ) := by
  induction hf with
  | finish =>
    let P : PVec k → Amplitude → ℝ := fun v ψ =>
      ∑' z : ℕ × ℕ, ‖bellCoeff v (fun i j => ψ (z.1 * 2 ^ k + vecToFinVal i) (z.2 * 2 ^ k + vecToFinVal j))‖ ^ 2
    have hP_sum := seqProto_finish_sum k
    refine ⟨P, fun _ _ => tsum_nonneg fun _ => sq_nonneg _, fun ψ hψ => (hP_sum ψ hψ).2, ?_, ?_⟩
    · intro ψ; dsimp [P]; unfold bellOverlap
      refine tsum_congr fun z => ?_
      let M : Matrix (Vec k) (Vec k) ℂ :=
        fun i j => ψ (z.1 * 2 ^ k + vecToFinVal i) (z.2 * 2 ^ k + vecToFinVal j)
      change ‖bellCoeff 0 M‖ ^ 2 = _
      rw [bellCoeff_zero M, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
        Real.sq_sqrt (by positivity), inv_mul_eq_div]
      congr 2
      · have h1 : ∑ i : Vec k, M i i = ∑ i : Fin (2 ^ k), ψ (z.1 * 2 ^ k + i.val) (z.2 * 2 ^ k + i.val) := by
          rw [← (vecEquivFin k).sum_comp]
          rfl
        rw [h1, Fin.sum_univ_eq_sum_range (fun i => ψ (z.1 * 2 ^ k + i) (z.2 * 2 ^ k + i)) (2 ^ k)]
      · push_cast; rfl
    · intro m nRest h W hh hW hh_eval
      let g : Amplitude → ℝ := fun ψ =>
        ∑' r1 : ℕ, ∑' r2 : ℕ, h (onBob (measRemInstrument m k) r2 (onAlice (measRemInstrument m k) r1 ψ))
      have hg_proto : Protocol t d (0 + nRest) g := by
        simpa only [zero_add] using
          (Protocol.alice (measRemInstrument m k) _ fun r1 =>
            Protocol.bob (measRemInstrument m k) _ fun r2 => hh)
      refine ⟨g, hg_proto, ?_⟩
      intro ψ χ hψ
      dsimp [g]
      have hterm : ∀ z : ℕ × ℕ,
          h (onBob (measRemInstrument m k) z.2 (onAlice (measRemInstrument m k) z.1 (liftAmp ψ χ))) =
          ∑ v : PVec (m + k), W v * ‖bellCoeff ((vecSplit m k v.1).1, (vecSplit m k v.2).1) χ‖ ^ 2 *
            ‖bellCoeff ((vecSplit m k v.1).2, (vecSplit m k v.2).2)
              (fun i j => ψ (z.1 * 2 ^ k + vecToFinVal i) (z.2 * 2 ^ k + vecToFinVal j))‖ ^ 2 := by
        intro z
        let ξ : Matrix (Vec (m + k)) (Vec (m + k)) ℂ := fun i j =>
          χ (vecSplit m k i).1 (vecSplit m k j).1 *
          ψ (z.1 * 2 ^ k + vecToFinVal (vecSplit m k i).2)
            (z.2 * 2 ^ k + vecToFinVal (vecSplit m k j).2)
        rw [onAlice_bob_measRem]
        change h (ampOfMat ξ) = _
        rw [hh_eval ξ]
        refine Finset.sum_congr rfl fun v _ => ?_
        let M2 : Matrix (Vec k) (Vec k) ℂ :=
          fun i j => ψ (z.1 * 2 ^ k + vecToFinVal i) (z.2 * 2 ^ k + vecToFinVal j)
        change W v * ‖bellCoeff (v.1, v.2)
          (fun i j => χ (vecSplit m k i).1 (vecSplit m k j).1 * M2 (vecSplit m k i).2 (vecSplit m k j).2)‖ ^ 2 = _
        rw [bellCoeff_split v.1 v.2 χ M2, norm_mul, mul_pow, mul_assoc]
      have hs_v := (hP_sum ψ hψ).1
      have hs_term : ∀ v : PVec (m + k),
          Summable (fun z : ℕ × ℕ =>
            W v * ‖bellCoeff ((vecSplit m k v.1).1, (vecSplit m k v.2).1) χ‖ ^ 2 *
              ‖bellCoeff ((vecSplit m k v.1).2, (vecSplit m k v.2).2)
                (fun i j => ψ (z.1 * 2 ^ k + vecToFinVal i) (z.2 * 2 ^ k + vecToFinVal j))‖ ^ 2) :=
        fun v => (hs_v _).mul_left _
      have hs_z : Summable (fun z : ℕ × ℕ =>
          h (onBob (measRemInstrument m k) z.2 (onAlice (measRemInstrument m k) z.1 (liftAmp ψ χ)))) := by
        simp_rw [hterm]
        exact summable_sum fun v _ => hs_term v
      rw [← hs_z.tsum_prod' (fun r1 => Summable.comp_injective hs_z (i := fun r2 => (r1, r2))
        (fun _ _ heq => congrArg Prod.snd heq))]
      simp_rw [hterm]
      rw [Summable.tsum_finsetSum fun v _ => hs_term v]
      refine Finset.sum_congr rfl fun v _ => by rw [tsum_mul_left]
  | @alice n' K f_r hnext ih =>
    choose P_r hPnn hPsum hP0 hseq using ih
    let P : PVec k → Amplitude → ℝ := fun v ψ => ∑' r : ℕ, P_r r v (onAlice K r ψ)
    have hP_tot : ∀ ψ, L2 ψ → ∑ v : PVec k, P v ψ = normSq ψ := by
      intro ψ hψ
      obtain ⟨hL2, hs, heq⟩ := onAlice_L2_normSq K ψ hψ
      have hs_r : ∀ v : PVec k, Summable (fun r : ℕ => P_r r v (onAlice K r ψ)) :=
        fun v => Summable.of_nonneg_of_le (fun r => hPnn r v _)
          (fun r => (Finset.single_le_sum (fun u _ => hPnn r u _) (Finset.mem_univ v)).trans_eq
            (hPsum r _ (hL2 r))) hs
      calc
        ∑ v : PVec k, P v ψ
            = ∑' r : ℕ, ∑ v : PVec k, P_r r v (onAlice K r ψ) :=
              (Summable.tsum_finsetSum fun v _ => hs_r v).symm
        _ = ∑' r : ℕ, normSq (onAlice K r ψ) := tsum_congr fun r => hPsum r _ (hL2 r)
        _ = normSq ψ := heq
    refine ⟨P, fun v ψ => tsum_nonneg fun r => hPnn r v _, hP_tot,
      fun ψ => tsum_congr fun r => hP0 r _, ?_⟩
    intro m nRest h W hh hW hh_eval
    choose g_r hg_proto hg_eval using fun r => hseq r m nRest h W hh hW hh_eval
    refine ⟨fun ψ => ∑' r : ℕ, g_r r (onAlice (liftInstrument K) r ψ),
      .alice (liftInstrument K) g_r hg_proto, ?_⟩
    intro ψ χ hψ
    obtain ⟨hL2, hs, _⟩ := onAlice_L2_normSq K ψ hψ
    have hs_r : ∀ v : PVec (m + k), Summable (fun r : ℕ =>
        W v * ‖bellCoeff ((vecSplit m k v.1).1, (vecSplit m k v.2).1) χ‖ ^ 2 *
          P_r r ((vecSplit m k v.1).2, (vecSplit m k v.2).2) (onAlice K r ψ)) := fun v => by
      have hle : ∀ r : ℕ, P_r r ((vecSplit m k v.1).2, (vecSplit m k v.2).2) (onAlice K r ψ) ≤
          normSq (onAlice K r ψ) := fun r =>
        (Finset.single_le_sum (fun u _ => hPnn r u _)
          (Finset.mem_univ ((vecSplit m k v.1).2, (vecSplit m k v.2).2))).trans_eq
          (hPsum r _ (hL2 r))
      exact (Summable.of_nonneg_of_le (fun r => hPnn r _ _) hle hs).mul_left _
    simp_rw [onAlice_liftInstrument, hg_eval _ _ _ (hL2 _)]
    rw [Summable.tsum_finsetSum fun v _ => hs_r v]
    refine Finset.sum_congr rfl fun v _ => by rw [tsum_mul_left]
  | @bob n' K f_r hnext ih =>
    choose P_r hPnn hPsum hP0 hseq using ih
    let P : PVec k → Amplitude → ℝ := fun v ψ => ∑' r : ℕ, P_r r v (onBob K r ψ)
    have hP_tot : ∀ ψ, L2 ψ → ∑ v : PVec k, P v ψ = normSq ψ := by
      intro ψ hψ
      obtain ⟨hL2, hs, heq⟩ := onBob_L2_normSq K ψ hψ
      have hs_r : ∀ v : PVec k, Summable (fun r : ℕ => P_r r v (onBob K r ψ)) :=
        fun v => Summable.of_nonneg_of_le (fun r => hPnn r v _)
          (fun r => (Finset.single_le_sum (fun u _ => hPnn r u _) (Finset.mem_univ v)).trans_eq
            (hPsum r _ (hL2 r))) hs
      calc
        ∑ v : PVec k, P v ψ
            = ∑' r : ℕ, ∑ v : PVec k, P_r r v (onBob K r ψ) :=
              (Summable.tsum_finsetSum fun v _ => hs_r v).symm
        _ = ∑' r : ℕ, normSq (onBob K r ψ) := tsum_congr fun r => hPsum r _ (hL2 r)
        _ = normSq ψ := heq
    refine ⟨P, fun v ψ => tsum_nonneg fun r => hPnn r v _, hP_tot,
      fun ψ => tsum_congr fun r => hP0 r _, ?_⟩
    intro m nRest h W hh hW hh_eval
    choose g_r hg_proto hg_eval using fun r => hseq r m nRest h W hh hW hh_eval
    refine ⟨fun ψ => ∑' r : ℕ, g_r r (onBob (liftInstrument K) r ψ),
      .bob (liftInstrument K) g_r hg_proto, ?_⟩
    intro ψ χ hψ
    obtain ⟨hL2, hs, _⟩ := onBob_L2_normSq K ψ hψ
    have hs_r : ∀ v : PVec (m + k), Summable (fun r : ℕ =>
        W v * ‖bellCoeff ((vecSplit m k v.1).1, (vecSplit m k v.2).1) χ‖ ^ 2 *
          P_r r ((vecSplit m k v.1).2, (vecSplit m k v.2).2) (onBob K r ψ)) := fun v => by
      have hle : ∀ r : ℕ, P_r r ((vecSplit m k v.1).2, (vecSplit m k v.2).2) (onBob K r ψ) ≤
          normSq (onBob K r ψ) := fun r =>
        (Finset.single_le_sum (fun u _ => hPnn r u _)
          (Finset.mem_univ ((vecSplit m k v.1).2, (vecSplit m k v.2).2))).trans_eq
          (hPsum r _ (hL2 r))
      exact (Summable.of_nonneg_of_le (fun r => hPnn r _ _) hle hs).mul_left _
    simp_rw [onBob_liftInstrument, hg_eval _ _ _ (hL2 _)]
    rw [Summable.tsum_finsetSum fun v _ => hs_r v]
    refine Finset.sum_congr rfl fun v _ => by rw [tsum_mul_left]
  | @transmit n' f' hnext ih =>
    obtain ⟨P', hPnn, hPsum, hP0, hseq⟩ := ih
    let P : PVec k → Amplitude → ℝ := fun v ψ => ∑' z : ℕ × ℕ, P' v (throughChannel t z.1 z.2 ψ)
    have hP_tot : ∀ ψ, L2 ψ → ∑ v : PVec k, P v ψ = normSq ψ := by
      intro ψ hψ
      obtain ⟨hL2, hs, heq⟩ := throughChannel_normSq ht ψ hψ
      have hs_z : ∀ v : PVec k, Summable (fun z : ℕ × ℕ => P' v (throughChannel t z.1 z.2 ψ)) :=
        fun v => Summable.of_nonneg_of_le (fun z => hPnn v _)
          (fun z => (Finset.single_le_sum (fun u _ => hPnn u _) (Finset.mem_univ v)).trans_eq
            (hPsum _ (hL2 z))) hs
      calc
        ∑ v : PVec k, P v ψ
            = ∑' z : ℕ × ℕ, ∑ v : PVec k, P' v (throughChannel t z.1 z.2 ψ) :=
              (Summable.tsum_finsetSum fun v _ => hs_z v).symm
        _ = ∑' z : ℕ × ℕ, normSq (throughChannel t z.1 z.2 ψ) := tsum_congr fun z => hPsum _ (hL2 z)
        _ = normSq ψ := heq
    refine ⟨P, fun v ψ => tsum_nonneg fun z => hPnn v _, hP_tot,
      fun ψ => tsum_congr fun z => hP0 _, ?_⟩
    intro m nRest h W hh hW hh_eval
    obtain ⟨g', hg_proto, hg_eval⟩ := hseq m nRest h W hh hW hh_eval
    let Ksw := equivInstrument swapSpecPhoton
    let gMid : Amplitude → ℝ := fun ψ =>
      ∑' z : ℕ × ℕ, ∑' r : ℕ, g' (onBob Ksw r (throughChannel t z.1 z.2 ψ))
    let g : Amplitude → ℝ := fun ψ => ∑' r : ℕ, gMid (onAlice Ksw r ψ)
    have hgMid_proto : Protocol t d (n' + 1 + nRest) gMid := by
      have : n' + 1 + nRest = (n' + nRest) + 1 := by omega
      rw [this]
      exact .transmit _ (.bob Ksw _ fun _ => hg_proto)
    have hg_proto_full : Protocol t d (n' + 1 + nRest) g := .alice Ksw _ fun _ => hgMid_proto
    refine ⟨g, hg_proto_full, ?_⟩
    intro ψ χ hψ
    obtain ⟨hL2, hs, _⟩ := throughChannel_normSq ht ψ hψ
    have hg_zero : g' (fun _ _ => 0) = 0 := proto_zero hg_proto
    have hg_eq : g (liftAmp ψ χ) = ∑' z : ℕ × ℕ, g' (liftAmp (throughChannel t z.1 z.2 ψ) χ) := by
      dsimp [g, gMid]
      rw [tsum_eq_single 0]
      · refine tsum_congr fun z => ?_
        rw [tsum_eq_single 0]
        · rw [channel_liftAmp]
        · intro r hr; rw [onBob_equivInstrument_ne _ hr, hg_zero]
      · intro r hr
        rw [onAlice_equivInstrument_ne _ hr]
        rw [show (fun z : ℕ × ℕ => ∑' r2 : ℕ, g' (onBob Ksw r2 (throughChannel t z.1 z.2 (fun _ _ => 0)))) = fun _ => 0 from
          funext fun z => by
            rw [show (fun r2 : ℕ => g' (onBob Ksw r2 (throughChannel t z.1 z.2 (fun _ _ => 0)))) = fun _ => 0 from
              funext fun r2 => by
                have h0 : throughChannel t z.1 z.2 (fun _ _ => 0) = fun _ _ => 0 := by
                  ext a b; unfold throughChannel; simp
                have h1 : onBob Ksw r2 (fun _ _ => 0) = fun _ _ => 0 := by
                  ext a b; unfold onBob; simp
                rw [h0, h1, hg_zero]]; simp]; simp
    rw [hg_eq]
    have hs_z : ∀ v : PVec (m + k), Summable (fun z : ℕ × ℕ =>
        W v * ‖bellCoeff ((vecSplit m k v.1).1, (vecSplit m k v.2).1) χ‖ ^ 2 *
          P' ((vecSplit m k v.1).2, (vecSplit m k v.2).2) (throughChannel t z.1 z.2 ψ)) := fun v => by
      have hle : ∀ z : ℕ × ℕ, P' ((vecSplit m k v.1).2, (vecSplit m k v.2).2) (throughChannel t z.1 z.2 ψ) ≤
          normSq (throughChannel t z.1 z.2 ψ) := fun z =>
        (Finset.single_le_sum (fun u _ => hPnn u _)
          (Finset.mem_univ ((vecSplit m k v.1).2, (vecSplit m k v.2).2))).trans_eq
          (hPsum _ (hL2 z))
      exact (Summable.of_nonneg_of_le (fun z => hPnn _ _) hle hs).mul_left _
    simp_rw [hg_eval _ _ (hL2 _)]
    rw [Summable.tsum_finsetSum fun v _ => hs_z v]
    refine Finset.sum_congr rfl fun v _ => by rw [tsum_mul_left]

/-- Single-outcome isometry embedding `s` into `Nat.pair 0 s` (initializing active mode to `|0⟩`). -/
def initCopyInstrument : Instrument :=
  injInstrument
    (fun s => (0, Nat.pair 0 s))
    (fun r a => if r = 0 ∧ (Nat.unpair a).1 = 0 then some (Nat.unpair a).2 else none)
    (fun r a s => by
      by_cases h : r = 0 ∧ (Nat.unpair a).1 = 0
      · rw [if_pos h, Option.some.injEq, Prod.mk.injEq]
        exact ⟨fun hs => ⟨h.1.symm, by rw [← hs, ← h.2, Nat.pair_unpair]⟩,
          fun ⟨_, ha⟩ => by rw [← ha, Nat.unpair_pair]⟩
      · rw [if_neg h]; simp only [reduceCtorEq, false_iff]
        intro hpair
        have hr : 0 = r := congrArg Prod.fst hpair
        have ha : Nat.pair 0 s = a := congrArg Prod.snd hpair
        exact h ⟨hr.symm, by rw [← ha, Nat.unpair_pair]⟩)

lemma onAlice_bob_initCopy {m : ℕ} (χ : Matrix (Vec m) (Vec m) ℂ) :
    onBob initCopyInstrument 0 (onAlice initCopyInstrument 0 (ampOfMat χ)) = liftAmp initial χ := by
  ext a b
  rw [initCopyInstrument, onBob_injInstrument]
  by_cases hb : (Nat.unpair b).1 = 0
  · rw [if_pos ⟨rfl, hb⟩]; dsimp only; rw [onAlice_injInstrument]
    by_cases ha : (Nat.unpair a).1 = 0
    · rw [if_pos ⟨rfl, ha⟩]
      simp [ampOfMat, liftAmp, initial, ha, hb]
    · rw [if_neg (by tauto)]; simp [liftAmp, initial, ha]
  · rw [if_neg (by tauto)]; simp [liftAmp, initial, hb]

/-- Run `L` sequential copies of a `(2^k, n)`-protocol before a Pauli-twirled continuation `h` on `k * L` qubits. -/
lemma run_copies_full {t : ℝ} (ht : 0 < t) {k n d : ℕ}
    (P : PVec k → Amplitude → ℝ)
    (hPnn : ∀ v ψ, 0 ≤ P v ψ)
    (hPsum : ∀ ψ, L2 ψ → ∑ v : PVec k, P v ψ = normSq ψ)
    (hseq : ∀ (m nRest : ℕ) (h : Amplitude → ℝ) (W : PVec (m + k) → ℝ),
      Protocol t d nRest h →
      (∀ v, 0 ≤ W v ∧ W v ≤ 1) →
      (∀ ξ : Matrix (Vec (m + k)) (Vec (m + k)) ℂ,
        h (ampOfMat ξ) = ∑ v : PVec (m + k), W v * ‖bellCoeff v ξ‖ ^ 2) →
      ∃ g : Amplitude → ℝ, Protocol t d (n + nRest) g ∧
        ∀ (ψ : Amplitude) (χ : Matrix (Vec m) (Vec m) ℂ), L2 ψ →
          g (liftAmp ψ χ) =
            ∑ v : PVec (m + k),
              W v * ‖bellCoeff ((vecSplit m k v.1).1, (vecSplit m k v.2).1) χ‖ ^ 2 *
                P ((vecSplit m k v.1).2, (vecSplit m k v.2).2) ψ) :
    ∀ (L nRest : ℕ) (h : Amplitude → ℝ) (W : PVec (k * L) → ℝ),
      Protocol t d nRest h → (∀ v, 0 ≤ W v ∧ W v ≤ 1) →
      (∀ ξ : Matrix (Vec (k * L)) (Vec (k * L)) ℂ,
        h (ampOfMat ξ) = ∑ v : PVec (k * L), W v * ‖bellCoeff v ξ‖ ^ 2) →
      ∃ g : Amplitude → ℝ, Protocol t d (L * n + nRest) g ∧
        g initial = ∑ v : PVec (k * L), W v * ∏ j : Fin L, P (pvecBlockEquiv L k v j) initial := by
  intro L
  induction L with
  | zero =>
    intro nRest h W hh _ hh_eval
    refine ⟨h, by simpa using hh, ?_⟩
    let one0 : Matrix (Vec (k * 0)) (Vec (k * 0)) ℂ := fun _ _ => 1
    have hinit : initial = ampOfMat one0 := by
      ext a b; unfold initial ampOfMat one0; simp
    rw [hinit, hh_eval one0]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hv0 : v = 0 := Prod.ext (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i)
    subst hv0
    have hbc : bellCoeff (0 : PVec (k * 0)) one0 = 1 := by
      rw [bellCoeff_zero one0]; simp [one0, Vec]
    rw [hbc]; simp
  | succ L ih =>
    intro nRest h W hh hW hh_eval
    let W' : PVec (k * L + k) → ℝ := W
    obtain ⟨g1, hg1_proto, hg1_eval⟩ := hseq (k * L) nRest h W' hh hW hh_eval
    let hOld : Amplitude → ℝ := fun ψ =>
      ∑' r1 : ℕ, ∑' r2 : ℕ, g1 (onBob initCopyInstrument r2 (onAlice initCopyInstrument r1 ψ))
    have hhOld_proto : Protocol t d (n + nRest) hOld :=
      .alice initCopyInstrument _ fun _ => .bob initCopyInstrument _ fun _ => hg1_proto
    have hinit_zero_A : ∀ r1, r1 ≠ 0 → ∀ ψ, onAlice initCopyInstrument r1 ψ = fun _ _ => 0 := by
      intro r1 hr1 ψ; ext a b; rw [initCopyInstrument, onAlice_injInstrument, if_neg (by tauto)]
    have hinit_zero_B : ∀ r2, r2 ≠ 0 → ∀ ψ, onBob initCopyInstrument r2 ψ = fun _ _ => 0 := by
      intro r2 hr2 ψ; ext a b; rw [initCopyInstrument, onBob_injInstrument, if_neg (by tauto)]
    let ePair : PVec (k * L) × PVec k ≃ PVec (k * L + k) :=
      { toFun := fun ⟨u, w⟩ => ((vecSplit (k * L) k).symm (u.1, w.1), (vecSplit (k * L) k).symm (u.2, w.2))
        invFun := fun v => (((vecSplit (k * L) k v.1).1, (vecSplit (k * L) k v.2).1),
                            ((vecSplit (k * L) k v.1).2, (vecSplit (k * L) k v.2).2))
        left_inv := fun ⟨⟨u1, u2⟩, ⟨w1, w2⟩⟩ => by simp
        right_inv := fun ⟨v1, v2⟩ => by simp }
    let W_old : PVec (k * L) → ℝ := fun u => ∑ w : PVec k, W' (ePair (u, w)) * P w initial
    have hPtot : ∑ w : PVec k, P w initial = 1 := by
      rw [hPsum initial L2_initial, normSq_initial]
    have hW_old : ∀ u, 0 ≤ W_old u ∧ W_old u ≤ 1 := fun u =>
      ⟨Finset.sum_nonneg fun w _ => mul_nonneg (hW _).1 (hPnn w _),
       (Finset.sum_le_sum fun w _ => mul_le_of_le_one_left (hPnn w _) (hW _).2).trans_eq hPtot⟩
    have hhOld_eval : ∀ χ : Matrix (Vec (k * L)) (Vec (k * L)) ℂ,
        hOld (ampOfMat χ) = ∑ u : PVec (k * L), W_old u * ‖bellCoeff u χ‖ ^ 2 := by
      intro χ; dsimp [hOld]
      rw [tsum_eq_single 0]
      · rw [tsum_eq_single 0]
        · rw [onAlice_bob_initCopy, hg1_eval initial χ L2_initial, ← ePair.sum_comp,
            Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u _ => ?_
          dsimp [W_old]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w _ => ?_
          simp only [ePair, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
          ring
        · intro r2 hr2; rw [hinit_zero_B r2 hr2, proto_zero hg1_proto]
      · intro r1 hr1
        rw [show (fun r2 : ℕ => g1 (onBob initCopyInstrument r2 (onAlice initCopyInstrument r1 (ampOfMat χ)))) = fun _ => 0 from
          funext fun r2 => by
            rw [hinit_zero_A r1 hr1]
            have h0 : onBob initCopyInstrument r2 (fun _ _ => 0) = fun _ _ => 0 := by
              ext a b; unfold onBob; simp
            rw [h0, proto_zero hg1_proto]]; simp
    obtain ⟨g, hg_proto, hg_val⟩ := ih (n + nRest) hOld W_old hhOld_proto hW_old hhOld_eval
    refine ⟨g, by rwa [show (L + 1) * n + nRest = L * n + (n + nRest) by ring], ?_⟩
    rw [hg_val]
    change ∑ u : PVec (k * L), W_old u * ∏ j : Fin L, P (pvecBlockEquiv L k u j) initial =
      ∑ v : PVec (k * L + k), W' v * ∏ j : Fin (L + 1), P (pvecBlockEquiv (L + 1) k v j) initial
    conv_rhs => rw [← ePair.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp [W_old]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Fin.prod_univ_castSucc]
    simp only [pvecBlockEquiv_succ_castSucc, pvecBlockEquiv_succ_last, ePair, Equiv.coe_fn_mk,
      Equiv.apply_symm_apply]
    ring

/-- Pad a protocol with `extra` dummy forward transmissions (sending vacuum `|0⟩`, discarding Bob's mode). -/
lemma pad_proto {t : ℝ} (ht : 0 < t) {d n : ℕ} {f : Amplitude → ℝ} (hf : Protocol t d n f)
    (extra : ℕ) :
    ∃ g : Amplitude → ℝ, Protocol t d (n + extra) g ∧ g initial = f initial := by
  induction extra with
  | zero => exact ⟨f, by simpa using hf, rfl⟩
  | succ extra ih =>
    obtain ⟨g, hg, hval⟩ := ih
    let Kdisc : Instrument :=
      injInstrument (fun b => ((Nat.unpair b).2, (Nat.unpair b).1))
        (fun p r => some (Nat.pair r p))
        (fun p r b => ⟨fun h => by rw [← Option.some.inj h, Nat.unpair_pair],
          fun h => by
            have := congrArg (fun z => Nat.pair z.2 z.1) h
            simp only [Nat.pair_unpair] at this
            exact congrArg some this.symm⟩)
    let gNext : Amplitude → ℝ := fun ψ =>
      ∑' z : ℕ × ℕ, ∑' p : ℕ, g (onBob Kdisc p (throughChannel t z.1 z.2 ψ))
    refine ⟨gNext, by
      rw [show n + (extra + 1) = (n + extra) + 1 by omega]
      exact .transmit _ (.bob Kdisc _ fun _ => hg), ?_⟩
    have hch : ∀ z : ℕ × ℕ, ∀ p : ℕ,
        onBob Kdisc p (throughChannel t z.1 z.2 initial) =
          fun a b => (if z.1 = 0 ∧ p = z.2 then (coefficient t 0 z.2 0 : ℂ) else 0) * initial a b := by
      intro z p; ext a b
      rw [onBob_injInstrument]
      unfold throughChannel; dsimp only
      rw [Nat.unpair_pair]
      simp only [initial]
      by_cases h0 : a = 0 ∧ b = 0
      · rcases h0 with ⟨rfl, rfl⟩
        simp only [and_self, ite_true, mul_one]
        by_cases hzp : z.1 = 0 ∧ p = z.2
        · rw [if_pos hzp, hzp.1, hzp.2]
          simp [pair_eq_zero_iff]
        · rw [if_neg hzp]
          by_cases hge : z.2 ≤ p
          · rw [if_pos hge]
            have hne : Nat.pair 0 (p - z.2 + z.1) ≠ 0 := by
              intro h; have h2 := ((pair_eq_zero_iff _ _).mp h).2; omega
            simp [hne]
          · rw [if_neg hge]
      · by_cases hge : z.2 ≤ p
        · rw [if_pos hge]
          have hne : ¬ (Nat.pair a (p - z.2 + z.1) = 0 ∧ b = 0) := fun ⟨hp0, hb0⟩ =>
            h0 ⟨((pair_eq_zero_iff _ _).mp hp0).1, hb0⟩
          simp [hne, h0]
        · simp [hge, h0]
    have hg_term : ∀ z : ℕ × ℕ,
        ∑' p : ℕ, g (onBob Kdisc p (throughChannel t z.1 z.2 initial)) =
          (if z.1 ≤ 0 then coefficient t z.1 z.2 (0 - z.1) ^ 2 else 0) * g initial := by
      intro z
      simp_rw [hch z, proto_smul hg]
      rw [tsum_eq_single z.2]
      · by_cases hz1 : z.1 = 0
        · rw [hz1]
          simp only [and_self, ite_true, Nat.le_refl, Nat.sub_zero, Complex.norm_real,
            Real.norm_eq_abs, sq_abs]
        · have hnot : ¬ z.1 ≤ 0 := by omega
          simp [hz1, hnot]
      · intro p hp; simp [hp]
    dsimp [gNext]
    simp_rw [hg_term, tsum_mul_right, (channel_loss_gain_hasSum ht 0).tsum_eq, one_mul, hval]

end OMA_QuadH3

/-- Proof of `H3` in `R_quadratic_two_way_capacity_additive_gaussian_noise_R2`. -/
theorem OMA.solution :
    OMA.R_quadratic_two_way_capacity_additive_gaussian_noise_R2.H3 := by
  intro δ n k hδ hδ1 _hn hk ⟨f, hf, hfid⟩ q N r hq hN hr
  have ht : 0 < 1 - δ := by linarith
  obtain ⟨P, hPnn, hPsum, hP0, hseq⟩ := OMA_QuadH3.seqProto ht hf
  have hPtot : ∑ w : OMA_QuadH3.PVec k, P w OMA.S_quadratic_two_way_capacity_additive_gaussian_noise.initial = 1 := by
    rw [hPsum _ OMA_QuadH3.L2_initial, OMA_QuadH3.normSq_initial]
  let p : ℝ := 1 - f OMA.S_quadratic_two_way_capacity_additive_gaussian_noise.initial
  have hp0 : 0 ≤ p := by
    have hle := OMA_QuadH3.proto_le_normSq ht hf _ OMA_QuadH3.L2_initial
    rw [OMA_QuadH3.normSq_initial] at hle
    dsimp [p]; linarith
  have hp1 : p ≤ 1 / 10 := by dsimp [p]; linarith
  have hP0_val : P 0 OMA.S_quadratic_two_way_capacity_additive_gaussian_noise.initial = 1 - p := by
    rw [hP0]; dsimp [p]; ring
  let tQ : ℕ := 2 * k * q
  let sQ : ℕ := 6 * k * q
  have hm : tQ + sQ = k * (8 * q) := by dsimp [tQ, sQ]; ring
  have h2s : (2 : ℝ) ^ sQ = ((64 : ℝ) ^ k) ^ q := by
    dsimp [sQ]
    rw [← pow_mul, show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, ← pow_mul]
    congr 1; ring
  let Pprod : OMA_QuadH3.PVec (tQ + sQ) → ℝ := fun v =>
    ∏ j : Fin (8 * q), P (OMA_QuadH3.pvecBlockEquiv (8 * q) k (hm ▸ v) j)
      OMA.S_quadratic_two_way_capacity_additive_gaussian_noise.initial
  have hPprod_nn : ∀ v, 0 ≤ Pprod v := fun v => Finset.prod_nonneg fun j _ => hPnn _ _
  have hPprod_sum : ∑ v : OMA_QuadH3.PVec (tQ + sQ), Pprod v = 1 := by
    have haux : ∀ (a : ℕ) (h : a = k * (8 * q)),
        ∑ v : OMA_QuadH3.PVec a, ∏ j : Fin (8 * q),
          P (OMA_QuadH3.pvecBlockEquiv (8 * q) k (h ▸ v) j)
            OMA.S_quadratic_two_way_capacity_additive_gaussian_noise.initial =
        ∑ u : OMA_QuadH3.PVec (k * (8 * q)), ∏ j : Fin (8 * q),
          P (OMA_QuadH3.pvecBlockEquiv (8 * q) k u j)
            OMA.S_quadratic_two_way_capacity_additive_gaussian_noise.initial := by
      rintro _ rfl; rfl
    rw [haux (tQ + sQ) hm, ← (OMA_QuadH3.pvecBlockEquiv (8 * q) k).symm.sum_comp]
    simp_rw [Equiv.apply_symm_apply]
    rw [← Fintype.prod_sum (fun (_ : Fin (8 * q)) (e : OMA_QuadH3.PVec k) =>
      P e OMA.S_quadratic_two_way_capacity_additive_gaussian_noise.initial),
      hPtot, Finset.prod_const_one]
  obtain ⟨L, U, dec, hU, hUL, hcoll⟩ := OMA_QuadH3.clifford_exists_good hm Pprod hPprod_nn hPprod_sum
  obtain ⟨hDist, W, hDistProto, hDistEval, hWbounds, hWgood⟩ :=
    OMA_QuadH3.distill_final ht hr L U hU hUL dec
  -- Cast `tQ + sQ = k * (8 * q)` cleanly by generalizing!
  have hrun : ∃ g0 : OMA.S_quadratic_two_way_capacity_additive_gaussian_noise.Amplitude → ℝ,
      OMA.S_quadratic_two_way_capacity_additive_gaussian_noise.Protocol (1 - δ) (2 ^ r) ((8 * q) * n) g0 ∧
      g0 OMA.S_quadratic_two_way_capacity_additive_gaussian_noise.initial =
        ∑ v : OMA_QuadH3.PVec (tQ + sQ), W v * Pprod v := by
    have haux : ∀ (m : ℕ) (h : OMA.S_quadratic_two_way_capacity_additive_gaussian_noise.Amplitude → ℝ)
        (Wm : OMA_QuadH3.PVec m → ℝ) (hm' : m = k * (8 * q)),
        OMA.S_quadratic_two_way_capacity_additive_gaussian_noise.Protocol (1 - δ) (2 ^ r) 0 h →
        (∀ v, 0 ≤ Wm v ∧ Wm v ≤ 1) →
        (∀ ξ : Matrix (OMA_QuadH3.Vec m) (OMA_QuadH3.Vec m) ℂ,
          h (OMA_QuadH3.ampOfMat ξ) = ∑ v : OMA_QuadH3.PVec m, Wm v * ‖OMA_QuadH3.bellCoeff v ξ‖ ^ 2) →
        ∃ g0, OMA.S_quadratic_two_way_capacity_additive_gaussian_noise.Protocol (1 - δ) (2 ^ r) ((8 * q) * n) g0 ∧
          g0 OMA.S_quadratic_two_way_capacity_additive_gaussian_noise.initial =
            ∑ v : OMA_QuadH3.PVec m, Wm v *
              ∏ j : Fin (8 * q), P (OMA_QuadH3.pvecBlockEquiv (8 * q) k (hm' ▸ v) j)
                OMA.S_quadratic_two_way_capacity_additive_gaussian_noise.initial := by
      intro m h Wm hm' hh hWm hheval
      subst hm'
      exact OMA_QuadH3.run_copies_full ht P hPnn hPsum hseq (8 * q) 0 h Wm hh hWm hheval
    exact haux (tQ + sQ) hDist W hm hDistProto hWbounds hDistEval
  obtain ⟨g0, hg0_proto, hg0_val⟩ := hrun
  obtain ⟨g, hg_proto, hg_val⟩ := OMA_QuadH3.pad_proto ht hg0_proto (N - 8 * q * n)
  have hN_eq : 8 * q * n + (N - 8 * q * n) = N := Nat.add_sub_of_le hN
  rw [hN_eq] at hg_proto
  refine ⟨g, p, hg_proto, hp0, hp1, ?_, ?_⟩
  · exact (OMA_QuadH3.proto_le_normSq ht hg_proto _ OMA_QuadH3.L2_initial).trans_eq
      OMA_QuadH3.normSq_initial
  · rw [hg_val, hg0_val]
    have htail : ∑ v : OMA_QuadH3.PVec (tQ + sQ),
          (if q < OMA_QuadH3.blockWeight (8 * q) k (hm ▸ v) then Pprod v else 0) =
        ∑ i ∈ Finset.range (8 * q + 1), if q < i then
          p ^ i * (1 - p) ^ (8 * q - i) * ((8 * q).choose i : ℝ) else 0 := by
      rw [← OMA_QuadH3.tail_eq_sum_blockWeight (8 * q) k q
        (fun e => P e OMA.S_quadratic_two_way_capacity_additive_gaussian_noise.initial) p hPtot hP0_val]
      have haux : ∀ (a : ℕ) (h : a = k * (8 * q)),
          ∑ v : OMA_QuadH3.PVec a,
            (if q < OMA_QuadH3.blockWeight (8 * q) k (h ▸ v) then
              ∏ j : Fin (8 * q), P (OMA_QuadH3.pvecBlockEquiv (8 * q) k (h ▸ v) j)
                OMA.S_quadratic_two_way_capacity_additive_gaussian_noise.initial else 0) =
          ∑ u : OMA_QuadH3.PVec (k * (8 * q)),
            (if q < OMA_QuadH3.blockWeight (8 * q) k u then
              ∏ j : Fin (8 * q), P (OMA_QuadH3.pvecBlockEquiv (8 * q) k u j)
                OMA.S_quadratic_two_way_capacity_additive_gaussian_noise.initial else 0) := by
        rintro _ rfl; rfl
      exact haux (tQ + sQ) hm
    rw [← htail, ← h2s]
    have hbound : ∑ v : OMA_QuadH3.PVec (tQ + sQ),
          (Pprod v - (if q < OMA_QuadH3.blockWeight (8 * q) k (hm ▸ v) then Pprod v else 0) -
            (if OMA_QuadH3.blockWeight (8 * q) k (hm ▸ v) ≤ q ∧
                dec (OMA_QuadH3.vecSplit tQ sQ (L v).1).2 ≠ v then Pprod v else 0)) ≤
        ∑ v : OMA_QuadH3.PVec (tQ + sQ), W v * Pprod v := by
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases hgt : q < OMA_QuadH3.blockWeight (8 * q) k (hm ▸ v)
      · have hle : ¬ OMA_QuadH3.blockWeight (8 * q) k (hm ▸ v) ≤ q := by omega
        simp only [if_pos hgt, hle, false_and, if_false, sub_self]
        exact mul_nonneg (hWbounds v).1 (hPprod_nn v)
      · have hle : OMA_QuadH3.blockWeight (8 * q) k (hm ▸ v) ≤ q := by omega
        by_cases hdec : dec (OMA_QuadH3.vecSplit tQ sQ (L v).1).2 = v
        · simp only [if_neg hgt, hle, true_and, hdec, ne_eq, not_true_eq_false, if_false, sub_zero]
          rw [hWgood v hdec, one_mul]
        · simp only [if_neg hgt, hle, true_and, hdec, ne_eq, not_false_eq_true, if_true, sub_zero,
            sub_self]
          exact mul_nonneg (hWbounds v).1 (hPprod_nn v)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hPprod_sum] at hbound
    linarith

