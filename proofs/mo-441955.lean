import OMAStatements.S_mo_441955
import Mathlib

universe u

namespace OMA.P_mo_441955

open OMA.S_mo_441955

private lemma koszulSign_sq {d : ℕ} (i : Fin d) (S : Finset (Fin d)) :
    koszulSign i S * koszulSign i S = 1 := by
  unfold koszulSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma koszulSign_erase_eq {d : ℕ} (i : Fin d) (S : Finset (Fin d)) :
    koszulSign i (S.erase i) = koszulSign i S := by
  unfold koszulSign
  congr 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hx⟩, hlt⟩; exact ⟨hx, hlt⟩
  · rintro ⟨hx, hlt⟩; exact ⟨⟨ne_of_lt hlt, hx⟩, hlt⟩

private lemma koszulSign_insert_eq {d : ℕ} (i : Fin d) (S : Finset (Fin d)) :
    koszulSign i (insert i S) = koszulSign i S := by
  unfold koszulSign
  congr 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hx, hlt⟩
    · exact (lt_irrefl _ hlt).elim
    · exact ⟨hx, hlt⟩
  · rintro ⟨hx, hlt⟩; exact ⟨Or.inr hx, hlt⟩

private lemma koszulSign_insert_gt {d : ℕ} {i j : Fin d} (hlt : i < j)
    (S : Finset (Fin d)) (hi : i ∉ S) :
    koszulSign j (insert i S) = -koszulSign j S := by
  unfold koszulSign
  have hfilt : (insert i S).filter (· < j) = insert i (S.filter (· < j)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hx, hxj⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hx, hxj⟩
    · rintro (rfl | ⟨hx, hxj⟩)
      · exact ⟨Or.inl rfl, hlt⟩
      · exact ⟨Or.inr hx, hxj⟩
  have hni : i ∉ S.filter (· < j) := fun h => hi (Finset.mem_filter.mp h).1
  rw [hfilt, Finset.card_insert_of_notMem hni, pow_succ]
  ring

private lemma koszulSign_insert_lt {d : ℕ} {i j : Fin d} (hlt : j < i)
    (S : Finset (Fin d)) :
    koszulSign j (insert i S) = koszulSign j S := by
  unfold koszulSign
  congr 2
  ext x; simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hx, hxj⟩
    · exact (not_lt.mpr (le_of_lt hlt) hxj).elim
    · exact ⟨hx, hxj⟩
  · rintro ⟨hx, hxj⟩; exact ⟨Or.inr hx, hxj⟩

private lemma koszulSign_erase_gt {d : ℕ} {i j : Fin d} (hlt : i < j)
    (S : Finset (Fin d)) (hi : i ∈ S) :
    koszulSign j (S.erase i) = -koszulSign j S := by
  have h := koszulSign_insert_gt hlt (S.erase i) (Finset.notMem_erase i S)
  rw [Finset.insert_erase hi] at h
  linarith

private lemma koszulSign_erase_lt {d : ℕ} {i j : Fin d} (hlt : j < i)
    (S : Finset (Fin d)) :
    koszulSign j (S.erase i) = koszulSign j S := by
  have h := koszulSign_insert_lt hlt (S.erase i)
  by_cases hi : i ∈ S
  · rw [Finset.insert_erase hi] at h; exact h.symm
  · rw [Finset.erase_eq_of_notMem hi]

private lemma bOp_anticomm {d : ℕ} {k R : Type u} [Field k] [Ring R] [Algebra k R]
    (i j : Fin d) :
    bOp (k := k) (R := R) i * bOp j + bOp j * bOp i = 0 := by
  apply LinearMap.ext; intro f; funext S
  change (if i ∈ S then koszulSign i S • (if j ∈ S.erase i then koszulSign j (S.erase i) • f ((S.erase i).erase j) else 0) else 0) +
         (if j ∈ S then koszulSign j S • (if i ∈ S.erase j then koszulSign i (S.erase j) • f ((S.erase j).erase i) else 0) else 0) = 0
  by_cases hij : i = j
  · subst hij; by_cases hi : i ∈ S <;> simp [hi]
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · have hji : j ∈ S.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩
      have hij' : i ∈ S.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
      rw [if_pos hi, if_pos hji, if_pos hj, if_pos hij', Finset.erase_right_comm, smul_smul, smul_smul, ← add_smul]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [koszulSign_erase_gt hlt S hi, koszulSign_erase_lt hlt S]
        rw [show koszulSign i S * -koszulSign j S + koszulSign j S * koszulSign i S = 0 by ring, zero_smul]
      · rw [koszulSign_erase_lt hgt S, koszulSign_erase_gt hgt S hj]
        rw [show koszulSign i S * koszulSign j S + koszulSign j S * -koszulSign i S = 0 by ring, zero_smul]
    · simp [hi, hj, Ne.symm hij]
    · simp [hi, hj]
    · simp [hi, hj]

private lemma cOp_anticomm {d : ℕ} {k R : Type u} [Field k] [Ring R] [Algebra k R]
    (i j : Fin d) :
    cOp (k := k) (R := R) i * cOp j + cOp j * cOp i = 0 := by
  apply LinearMap.ext; intro f; funext S
  change (if i ∉ S then koszulSign i S • (if j ∉ insert i S then koszulSign j (insert i S) • f (insert j (insert i S)) else 0) else 0) +
         (if j ∉ S then koszulSign j S • (if i ∉ insert j S then koszulSign i (insert j S) • f (insert i (insert j S)) else 0) else 0) = 0
  by_cases hij : i = j
  · subst hij; by_cases hi : i ∈ S <;> simp [hi]
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
    · have hji : j ∉ insert i S := by simp [Ne.symm hij, hj]
      have hij' : i ∉ insert j S := by simp [hij, hi]
      rw [if_pos hi, if_pos hji, if_pos hj, if_pos hij', Finset.insert_comm j i S, smul_smul, smul_smul, ← add_smul]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [koszulSign_insert_gt hlt S hi, koszulSign_insert_lt hlt S]
        rw [show koszulSign i S * -koszulSign j S + koszulSign j S * koszulSign i S = 0 by ring, zero_smul]
      · rw [koszulSign_insert_lt hgt S, koszulSign_insert_gt hgt S hj]
        rw [show koszulSign i S * koszulSign j S + koszulSign j S * -koszulSign i S = 0 by ring, zero_smul]

private lemma bc_anticomm {d : ℕ} {k R : Type u} [Field k] [Ring R] [Algebra k R]
    (i j : Fin d) :
    bOp (k := k) (R := R) i * cOp j + cOp j * bOp i = if i = j then 1 else 0 := by
  apply LinearMap.ext; intro f; funext S
  have hrhs : ((if i = j then (1 : Module.End k (Fock d R)) else 0) f S) = if i = j then f S else 0 := by
    by_cases hij : i = j <;> simp [hij]
  rw [hrhs, LinearMap.add_apply, Pi.add_apply, Module.End.mul_apply, Module.End.mul_apply]
  change (if i ∈ S then koszulSign i S • (if j ∉ S.erase i then koszulSign j (S.erase i) • f (insert j (S.erase i)) else 0) else 0) +
         (if j ∉ S then koszulSign j S • (if i ∈ insert j S then koszulSign i (insert j S) • f ((insert j S).erase i) else 0) else 0) =
         (if i = j then f S else 0)
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, not_true_eq_false, add_zero, Finset.notMem_erase,
        not_false_eq_true, Finset.insert_erase hi, smul_smul, koszulSign_erase_eq,
        koszulSign_sq, one_smul]
    · simp only [hi, ↓reduceIte, not_false_eq_true, zero_add, Finset.mem_insert_self,
        Finset.erase_insert hi, smul_smul, koszulSign_insert_eq, koszulSign_sq, one_smul]
  · rw [if_neg hij]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp [hi, hj]; intro hji; exact (hij hji.symm).elim
    · have hje : j ∉ S.erase i := fun h => hj (Finset.mem_erase.mp h).2
      have hie : i ∈ insert j S := Finset.mem_insert_of_mem hi
      have heq_set : (insert j S).erase i = insert j (S.erase i) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_insert]
        by_cases hxi : x = i <;> by_cases hxj : x = j <;> simp_all
      simp only [hi, hje, hj, hie, not_false_eq_true, ↓reduceIte, heq_set, smul_smul, ← add_smul]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [koszulSign_erase_gt hlt S hi, koszulSign_insert_lt hlt S]
        rw [show koszulSign i S * -koszulSign j S + koszulSign j S * koszulSign i S = 0 by ring, zero_smul]
      · rw [koszulSign_erase_lt hgt S, koszulSign_insert_gt hgt S hj]
        rw [show koszulSign i S * koszulSign j S + koszulSign j S * -koszulSign i S = 0 by ring, zero_smul]
    · simp [hi, hj]
    · simp [hi, hj]; intro hij'; exact (hij hij').elim

private lemma bOp_comm_leftMul {d : ℕ} {k R : Type u} [Field k] [Ring R] [Algebra k R]
    (i : Fin d) (r : R) :
    bOp (k := k) (R := R) i * leftMul r = leftMul r * bOp i := by
  apply LinearMap.ext; intro f; funext S
  by_cases hi : i ∈ S
  · simp only [bOp, leftMul, LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply, hi, ↓reduceIte, mul_smul_comm]
  · simp [bOp, leftMul, Module.End.mul_apply, hi]

private lemma cOp_comm_leftMul {d : ℕ} {k R : Type u} [Field k] [Ring R] [Algebra k R]
    (i : Fin d) (r : R) :
    cOp (k := k) (R := R) i * leftMul r = leftMul r * cOp i := by
  apply LinearMap.ext; intro f; funext S
  by_cases hi : i ∈ S
  · simp [cOp, leftMul, Module.End.mul_apply, hi]
  · simp only [cOp, leftMul, LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply, hi, ↓reduceIte, not_false_eq_true, mul_smul_comm]

private lemma leftMul_mul {d : ℕ} {k R : Type u} [Field k] [Ring R] [Algebra k R]
    (r s : R) :
    leftMul (d := d) (k := k) (r * s) = leftMul r * leftMul s := by
  apply LinearMap.ext; intro f; funext S
  simp [leftMul, Module.End.mul_apply, mul_assoc]

private lemma leftMul_sub {d : ℕ} {k R : Type u} [Field k] [Ring R] [Algebra k R]
    (r s : R) :
    leftMul (d := d) (k := k) (r - s) = leftMul r - leftMul s := by
  apply LinearMap.ext; intro f; funext S
  simp [leftMul, sub_mul]

private lemma leftMul_sum {d : ℕ} {k R : Type u} [Field k] [Ring R] [Algebra k R]
    {α : Type*} (s : Finset α) (g : α → R) :
    leftMul (d := d) (k := k) (∑ a ∈ s, g a) = ∑ a ∈ s, leftMul (g a) := by
  apply LinearMap.ext; intro f; funext S
  simp [leftMul, Finset.sum_mul]

private lemma leftMul_smul {d : ℕ} {k R : Type u} [Field k] [Ring R] [Algebra k R]
    (a : k) (r : R) :
    leftMul (d := d) (k := k) (a • r) = a • leftMul r := by
  apply LinearMap.ext; intro f; funext S
  simp [leftMul, Algebra.smul_def, mul_assoc]

private lemma bb_swap {d : ℕ} {k R : Type u} [Field k] [Ring R] [Algebra k R]
    (i j : Fin d) :
    bOp (k := k) (R := R) i * bOp j = -(bOp j * bOp i) :=
  eq_neg_of_add_eq_zero_left (bOp_anticomm i j)

private lemma cc_swap {d : ℕ} {k R : Type u} [Field k] [Ring R] [Algebra k R]
    (i j : Fin d) :
    cOp (k := k) (R := R) i * cOp j = -(cOp j * cOp i) :=
  eq_neg_of_add_eq_zero_left (cOp_anticomm i j)

private lemma cb_swap {d : ℕ} {k R : Type u} [Field k] [Ring R] [Algebra k R]
    (i j : Fin d) :
    cOp (k := k) (R := R) j * bOp i = (if i = j then 1 else 0) - bOp i * cOp j :=
  eq_sub_of_add_eq' (bc_anticomm i j)

private lemma bbb_cycle {d : ℕ} {k R : Type u} [Field k] [Ring R] [Algebra k R]
    (i j q : Fin d) :
    bOp (k := k) (R := R) j * bOp q * bOp i = bOp i * bOp j * bOp q := by
  calc bOp (k := k) (R := R) j * bOp q * bOp i
      = bOp j * (bOp q * bOp i) := mul_assoc _ _ _
    _ = bOp j * (-(bOp i * bOp q)) := by rw [bb_swap q i]
    _ = -(bOp j * bOp i) * bOp q := by apply LinearMap.ext; intro f; funext S; simp [Module.End.mul_apply, mul_assoc]
    _ = bOp i * bOp j * bOp q := by rw [bb_swap j i, neg_neg]

set_option maxHeartbeats 800000 in
private lemma brst_sq_zero {d : ℕ} {k R : Type u} [Field k] [CharZero k]
    [Ring R] [Algebra k R]
    (c : Fin d → Fin d → Fin d → k) (ρ : Fin d → R)
    (hskew : ∀ i j l, c i j l = -c j i l)
    (hjac : ∀ i j m r, ∑ l : Fin d, (c i j l * c l m r + c j m l * c l i r + c m i l * c l j r) = 0)
    (hρ : ∀ i j, ρ i * ρ j - ρ j * ρ i = ∑ l : Fin d, c i j l • ρ l) :
    brstDiff c ρ * brstDiff c ρ = 0 := by
  let Q1 : Module.End k (Fock d R) := ∑ i : Fin d, bOp i * leftMul (ρ i)
  let T : Module.End k (Fock d R) :=
    ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, c i j l • (bOp i * bOp j * cOp l)
  let Q2 : Module.End k (Fock d R) := (-(2 : k)⁻¹) • T
  have hbrst_eq : brstDiff c ρ = Q1 + Q2 := by
    apply LinearMap.ext; intro f; funext S
    simp only [brstDiff, Q1, Q2, T, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, sub_eq_add_neg, neg_smul, Pi.neg_apply, LinearMap.neg_apply]
  have h2ne : (2 : k) ≠ 0 := by norm_num
  have h3ne : (3 : k) ≠ 0 := by norm_num
  -- 1. Q1^2 = (1/2) ∑_{i,j,l} c_{ij}^l b_i b_j ρ_l
  let M : Module.End k (Fock d R) :=
    ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, c i j l • (bOp i * bOp j * leftMul (ρ l))
  have hQ1_sq : Q1 * Q1 = (2 : k)⁻¹ • M := by
    have h2Q1 : (2 : k) • (Q1 * Q1) = M := by
      have hexp : Q1 * Q1 = ∑ i : Fin d, ∑ j : Fin d, bOp i * bOp j * leftMul (ρ i * ρ j) := by
        simp only [Q1, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        rw [leftMul_mul]
        calc bOp i * leftMul (ρ i) * (bOp j * leftMul (ρ j))
            = bOp i * (leftMul (ρ i) * bOp j) * leftMul (ρ j) := by simp [mul_assoc]
          _ = bOp i * (bOp j * leftMul (ρ i)) * leftMul (ρ j) := by rw [← bOp_comm_leftMul]
          _ = bOp i * bOp j * (leftMul (ρ i) * leftMul (ρ j)) := by simp [mul_assoc]
      have hswap : Q1 * Q1 = -(∑ i : Fin d, ∑ j : Fin d, bOp i * bOp j * leftMul (ρ j * ρ i)) := by
        rw [hexp, Finset.sum_comm, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro j _
        rw [bb_swap j i]; apply LinearMap.ext; intro f; funext S; simp [Module.End.mul_apply]
      calc (2 : k) • (Q1 * Q1) = Q1 * Q1 + Q1 * Q1 := two_smul k _
        _ = (∑ i : Fin d, ∑ j : Fin d, bOp i * bOp j * leftMul (ρ i * ρ j)) -
            (∑ i : Fin d, ∑ j : Fin d, bOp i * bOp j * leftMul (ρ j * ρ i)) := by
              conv_lhs => arg 1; rw [hexp]
              conv_lhs => arg 2; rw [hswap]
              rw [sub_eq_add_neg]
        _ = ∑ i : Fin d, ∑ j : Fin d, bOp i * bOp j * leftMul (ρ i * ρ j - ρ j * ρ i) := by
              simp only [← Finset.sum_sub_distrib, leftMul_sub, mul_sub]
        _ = M := by
              apply Finset.sum_congr rfl; intro i _
              apply Finset.sum_congr rfl; intro j _
              rw [hρ i j, leftMul_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro l _
              rw [leftMul_smul, mul_smul_comm]
    rw [← h2Q1, smul_smul, inv_mul_cancel₀ h2ne, one_smul]
  -- 2. Q1 * T + T * Q1 = M
  have hQ1T : Q1 * T + T * Q1 = M := by
    simp only [Q1, T, M, Finset.sum_mul, Finset.mul_sum]
    have hswap_sum :
        (∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, ∑ r : Fin d,
          bOp (k := k) r * leftMul (k := k) (ρ r) * (c i j l • (bOp i * bOp j * cOp l))) +
        (∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, ∑ r : Fin d,
          c i j l • (bOp i * bOp j * cOp l) * (bOp r * leftMul (ρ r))) =
        ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, ∑ r : Fin d,
          c i j l • ((bOp r * bOp i * bOp j * cOp l + bOp i * bOp j * cOp l * bOp r) * leftMul (ρ r)) := by
      have h1 : (∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, ∑ r : Fin d,
          bOp (k := k) r * leftMul (k := k) (ρ r) * (c i j l • (bOp i * bOp j * cOp l))) =
          ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, ∑ r : Fin d,
            c i j l • (bOp r * bOp i * bOp j * cOp l * leftMul (ρ r)) := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro l _
        apply Finset.sum_congr rfl; intro r _
        rw [mul_smul_comm]
        congr 1
        calc bOp r * leftMul (ρ r) * (bOp i * bOp j * cOp l)
            = bOp r * (leftMul (ρ r) * bOp i) * bOp j * cOp l := by simp [mul_assoc]
          _ = bOp r * (bOp i * leftMul (ρ r)) * bOp j * cOp l := by rw [← bOp_comm_leftMul]
          _ = bOp r * bOp i * (leftMul (ρ r) * bOp j) * cOp l := by simp [mul_assoc]
          _ = bOp r * bOp i * (bOp j * leftMul (ρ r)) * cOp l := by rw [← bOp_comm_leftMul]
          _ = bOp r * bOp i * bOp j * (leftMul (ρ r) * cOp l) := by simp [mul_assoc]
          _ = bOp r * bOp i * bOp j * (cOp l * leftMul (ρ r)) := by rw [← cOp_comm_leftMul]
          _ = bOp r * bOp i * bOp j * cOp l * leftMul (ρ r) := by simp [mul_assoc]
      rw [h1]
      simp only [← Finset.sum_add_distrib, smul_mul_assoc, ← smul_add, add_mul, mul_assoc]
    have h2_sw :
        (∑ r : Fin d, ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
          c i j l • (bOp (k := k) (R := R) i * bOp j * cOp l) * (bOp r * leftMul (ρ r))) =
        ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, ∑ r : Fin d,
          c i j l • (bOp i * bOp j * cOp l) * (bOp r * leftMul (ρ r)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_comm]
    rw [h2_sw, hswap_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro l _
    have hinner : ∀ r : Fin d,
        bOp (k := k) (R := R) r * bOp i * bOp j * cOp l + bOp i * bOp j * cOp l * bOp r =
          if r = l then bOp i * bOp j else 0 := by
      intro r
      have hcb : cOp (k := k) (R := R) l * bOp r = (if r = l then 1 else 0) - bOp r * cOp l :=
        cb_swap r l
      have hbr : bOp (k := k) (R := R) i * bOp j * bOp r = bOp r * bOp i * bOp j :=
        bbb_cycle r i j
      rw [mul_assoc (bOp i * bOp j), hcb, mul_sub, ← mul_assoc (bOp i * bOp j) (bOp r), hbr]
      rw [add_comm, sub_add_cancel]
      split_ifs <;> simp
    simp_rw [hinner]
    rw [Finset.sum_eq_single l]
    · simp
    · intro r _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- 3. T * T = 0
  have hT_sq : T * T = 0 := by
    let S1 : Module.End k (Fock d R) :=
      ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, ∑ q : Fin d, ∑ r : Fin d,
        (c i j l * c l q r) • (bOp i * bOp j * bOp q * cOp r)
    let S2 : Module.End k (Fock d R) :=
      ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, ∑ p : Fin d, ∑ q : Fin d, ∑ r : Fin d,
        (c i j l * c p q r) • (bOp i * bOp j * bOp p * bOp q * cOp l * cOp r)
    have hT_exp : T * T = (2 : k) • S1 + S2 := by
      have hcomm_cl : ∀ (l p q : Fin d),
          cOp (k := k) (R := R) l * (bOp p * bOp q) =
          (if p = l then bOp q else 0) - (if q = l then bOp p else 0) + bOp p * bOp q * cOp l := by
        intro l p q
        rw [← mul_assoc, cb_swap p l, sub_mul, mul_assoc (bOp p), cb_swap q l, mul_sub]
        split_ifs <;> simp [mul_assoc, sub_eq_add_neg, add_assoc] <;> abel
      have hraw : T * T =
          (∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, ∑ q : Fin d, ∑ r : Fin d,
            (c i j l * c l q r) • (bOp i * bOp j * bOp q * cOp r)) -
          (∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, ∑ p : Fin d, ∑ r : Fin d,
            (c i j l * c p l r) • (bOp i * bOp j * bOp p * cOp r)) + S2 := by
        simp only [T, S2]; simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
        have hterm : ∀ i j l p q r : Fin d,
            c i j l • (bOp (k := k) (R := R) i * bOp j * cOp l) *
              (c p q r • (bOp p * bOp q * cOp r)) =
            (c i j l * c p q r) • (bOp i * bOp j * (if p = l then bOp q else 0) * cOp r) -
            (c i j l * c p q r) • (bOp i * bOp j * (if q = l then bOp p else 0) * cOp r) +
            (c i j l * c p q r) • (bOp i * bOp j * bOp p * bOp q * cOp l * cOp r) := by
          intro i j l p q r
          rw [smul_mul_smul_comm]
          have hmid : bOp (k := k) (R := R) i * bOp j * cOp l * (bOp p * bOp q * cOp r) =
              bOp i * bOp j * (cOp l * (bOp p * bOp q)) * cOp r := by simp [mul_assoc]
          rw [hmid, hcomm_cl l p q]
          simp only [mul_add, mul_sub, add_mul, sub_mul, smul_add, smul_sub, mul_assoc]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        refine congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) ?_
        · apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro l _
          rw [Finset.sum_eq_single l]
          · simp [mul_assoc]
          · intro p _ hp; simp [hp]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro l _
          apply Finset.sum_congr rfl; intro p _
          rw [Finset.sum_eq_single l]
          · simp [mul_assoc]
          · intro q _ hq; simp [hq]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [mul_assoc]
      have hneg_eq :
          -(∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, ∑ p : Fin d, ∑ r : Fin d,
            (c i j l * c p l r) • (bOp (k := k) (R := R) i * bOp j * bOp p * cOp r)) = S1 := by
        simp only [S1, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro l _
        apply Finset.sum_congr rfl; intro q _
        apply Finset.sum_congr rfl; intro r _
        rw [hskew q l r, mul_neg]; apply LinearMap.ext; intro f; funext S; simp
      rw [hraw, sub_eq_add_neg, hneg_eq, ← two_smul k S1]
    have hS1_zero : S1 = 0 := by
      have h3S1 : (3 : k) • S1 = 0 := by
        let G : Fin d → Fin d × Fin d × Fin d → Module.End k (Fock d R) := fun r t =>
          (∑ l : Fin d, c t.1 t.2.1 l * c l t.2.2 r) •
            (bOp t.1 * bOp t.2.1 * bOp t.2.2 * cOp r)
        have hS1_re : S1 = ∑ r : Fin d, ∑ t : Fin d × Fin d × Fin d, G r t := by
          have h1 : S1 = ∑ r : Fin d, ∑ i : Fin d, ∑ j : Fin d, ∑ q : Fin d,
              (∑ l : Fin d, c i j l * c l q r) • (bOp i * bOp j * bOp q * cOp r) := by
            simp only [S1]
            have hsw : ∀ i j : Fin d,
                (∑ l : Fin d, ∑ q : Fin d, ∑ r : Fin d,
                  (c i j l * c l q r) • (bOp (k := k) (R := R) i * bOp j * bOp q * cOp r)) =
                ∑ r : Fin d, ∑ q : Fin d,
                  (∑ l : Fin d, c i j l * c l q r) • (bOp i * bOp j * bOp q * cOp r) := by
              intro i j
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext q; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro r _
              apply Finset.sum_congr rfl; intro q _
              rw [Finset.sum_smul]
            simp_rw [hsw]
            conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
          rw [h1]
          apply Finset.sum_congr rfl; intro r _
          simp only [Fintype.sum_prod_type, G]
        let cyc : (Fin d × Fin d × Fin d) ≃ (Fin d × Fin d × Fin d) :=
          { toFun := fun t => (t.2.1, t.2.2, t.1)
            invFun := fun t => (t.2.2, t.1, t.2.1)
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
        have hcyc1 : ∀ r : Fin d, (∑ t : Fin d × Fin d × Fin d, G r t) =
            ∑ t : Fin d × Fin d × Fin d,
              (∑ l : Fin d, c t.2.1 t.2.2 l * c l t.1 r) •
                (bOp t.1 * bOp t.2.1 * bOp t.2.2 * cOp r) := by
          intro r
          rw [← Equiv.sum_comp cyc]
          apply Finset.sum_congr rfl; intro ⟨i, j, q⟩ _
          simp only [G, cyc, Equiv.coe_fn_mk, bbb_cycle i j q]
        have hcyc2 : ∀ r : Fin d, (∑ t : Fin d × Fin d × Fin d, G r t) =
            ∑ t : Fin d × Fin d × Fin d,
              (∑ l : Fin d, c t.2.2 t.1 l * c l t.2.1 r) •
                (bOp t.1 * bOp t.2.1 * bOp t.2.2 * cOp r) := by
          intro r
          rw [← Equiv.sum_comp (cyc.trans cyc)]
          apply Finset.sum_congr rfl; intro ⟨i, j, q⟩ _
          simp only [G, cyc, Equiv.trans_apply, Equiv.coe_fn_mk]
          rw [← bbb_cycle q i j]
        rw [hS1_re, show (3 : k) • (∑ r : Fin d, ∑ t : Fin d × Fin d × Fin d, G r t) =
            (∑ r, ∑ t, G r t) + (∑ r, ∑ t, G r t) + (∑ r, ∑ t, G r t) by
              rw [show (3 : k) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]]
        simp only [← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero; intro r _
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        nth_rw 2 [hcyc1 r]; nth_rw 2 [hcyc2 r]
        simp only [← Finset.sum_add_distrib, G, ← add_smul, ← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero; intro ⟨i, j, q⟩ _
        rw [hjac i j q r, zero_smul]
      exact (smul_eq_zero.mp h3S1).resolve_left h3ne
    have hS2_zero : S2 = 0 := by
      have h2S2 : S2 = -S2 := by
        have hbb : ∀ i j p q : Fin d,
            bOp (k := k) (R := R) p * bOp q * bOp i * bOp j =
              bOp i * bOp j * bOp p * bOp q := by
          intro i j p q
          calc bOp (k := k) (R := R) p * bOp q * bOp i * bOp j
              = (bOp p * bOp q * bOp i) * bOp j := rfl
            _ = (bOp i * bOp p * bOp q) * bOp j := by rw [bbb_cycle i p q]
            _ = bOp i * (bOp p * bOp q * bOp j) := by simp [mul_assoc]
            _ = bOp i * (bOp j * bOp p * bOp q) := by rw [bbb_cycle j p q]
            _ = bOp i * bOp j * bOp p * bOp q := by simp [mul_assoc]
        let H : (Fin d × Fin d × Fin d) × (Fin d × Fin d × Fin d) → Module.End k (Fock d R) :=
          fun u => (c u.1.1 u.1.2.1 u.1.2.2 * c u.2.1 u.2.2.1 u.2.2.2) •
            (bOp u.1.1 * bOp u.1.2.1 * bOp u.2.1 * bOp u.2.2.1 * cOp u.1.2.2 * cOp u.2.2.2)
        have hS2_re : S2 = ∑ u : (Fin d × Fin d × Fin d) × (Fin d × Fin d × Fin d), H u := by
          simp only [S2, Fintype.sum_prod_type, H]
        rw [hS2_re]
        conv_lhs => rw [← Equiv.sum_comp (Equiv.prodComm _ _)]
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro ⟨⟨i, j, l⟩, ⟨p, q, r⟩⟩ _
        simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, H]
        rw [mul_comm (c p q r) (c i j l),
            show bOp (k := k) (R := R) p * bOp q * bOp i * bOp j * cOp r * cOp l =
              (bOp p * bOp q * bOp i * bOp j) * (cOp r * cOp l) by simp [mul_assoc],
            hbb i j p q, cc_swap r l]
        have hmn : ∀ A B : Module.End k (Fock d R), A * (-B) = -(A * B) := fun A B => by
          apply LinearMap.ext; intro f; funext S; simp [Module.End.mul_apply]
        rw [hmn, smul_neg]; simp only [mul_assoc]
      have h2 : (2 : k) • S2 = 0 := by
        rw [two_smul]; conv_lhs => arg 1; rw [h2S2]
        exact neg_add_cancel S2
      exact (smul_eq_zero.mp h2).resolve_left h2ne
    rw [hT_exp, hS1_zero, hS2_zero]; simp
  rw [hbrst_eq, add_mul, mul_add, mul_add]
  have hQ1Q2 : Q1 * Q2 + Q2 * Q1 = (-(2 : k)⁻¹) • M := by
    simp only [Q2, mul_smul_comm, smul_mul_assoc, ← smul_add, hQ1T]
  have hQ2sq : Q2 * Q2 = 0 := by
    simp only [Q2, smul_mul_smul_comm, hT_sq, smul_zero]
  rw [show Q1 * Q1 + Q1 * Q2 + (Q2 * Q1 + Q2 * Q2) =
      Q1 * Q1 + (Q1 * Q2 + Q2 * Q1) + Q2 * Q2 by abel,
    hQ1_sq, hQ1Q2, hQ2sq, ← add_smul]
  simp

private lemma eps3_skew (k : Type u) [Field k] (i j l : Fin 3) :
    eps3 k i j l = -eps3 k j i l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [eps3]

private lemma eps3_jacobi (k : Type u) [Field k] (i j m r : Fin 3) :
    ∑ l : Fin 3, (eps3 k i j l * eps3 k l m r + eps3 k j m l * eps3 k l i r +
      eps3 k m i l * eps3 k l j r) = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases m <;> fin_cases r <;>
    simp [Fin.sum_univ_three, eps3]

end OMA.P_mo_441955

open OMA.P_mo_441955 OMA.S_mo_441955 in
theorem OMA.solution : type_of% @OMA.S_mo_441955.main := by
  intro k _ _ R _ _ d
  refine ⟨fun i j => ⟨bOp_anticomm i j, cOp_anticomm i j, bc_anticomm i j⟩, ?_, ?_, ?_⟩
  · intro v φ w ψ
    simp only [cliffAct, add_mul, mul_add]
    have hcc : (∑ i : Fin d, v i • cOp (k := k) (R := R) i) * (∑ j : Fin d, w j • cOp j) +
        (∑ j : Fin d, w j • cOp (k := k) (R := R) j) * (∑ i : Fin d, v i • cOp i) = 0 := by
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro j _
      rw [mul_comm (v j) (w i), ← smul_add, cOp_anticomm j i, smul_zero]
    have hbb : (∑ i : Fin d, φ i • bOp (k := k) (R := R) i) * (∑ j : Fin d, ψ j • bOp j) +
        (∑ j : Fin d, ψ j • bOp (k := k) (R := R) j) * (∑ i : Fin d, φ i • bOp i) = 0 := by
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro j _
      rw [mul_comm (φ j) (ψ i), ← smul_add, bOp_anticomm j i, smul_zero]
    have hbc1 : (∑ i : Fin d, φ i • bOp (k := k) (R := R) i) * (∑ j : Fin d, w j • cOp j) +
        (∑ j : Fin d, w j • cOp (k := k) (R := R) j) * (∑ i : Fin d, φ i • bOp i) =
        (∑ i : Fin d, φ i * w i) • (1 : Module.End k (Fock d R)) := by
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
      conv_lhs => arg 1; rw [Finset.sum_comm]
      simp only [← Finset.sum_add_distrib, Finset.sum_smul]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_eq_single i]
      · rw [mul_comm (w i) (φ i), ← smul_add, bc_anticomm i i]; simp
      · intro j _ hne
        rw [mul_comm (w j) (φ i), ← smul_add, bc_anticomm i j, if_neg (Ne.symm hne), smul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hbc2 : (∑ i : Fin d, v i • cOp (k := k) (R := R) i) * (∑ j : Fin d, ψ j • bOp j) +
        (∑ j : Fin d, ψ j • bOp (k := k) (R := R) j) * (∑ i : Fin d, v i • cOp i) =
        (∑ i : Fin d, ψ i * v i) • (1 : Module.End k (Fock d R)) := by
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      simp only [← Finset.sum_add_distrib, Finset.sum_smul]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_eq_single j]
      · rw [mul_comm (v j) (ψ j), ← smul_add, add_comm, bc_anticomm j j]; simp
      · intro i _ hne
        rw [mul_comm (v i) (ψ j), ← smul_add, add_comm, bc_anticomm j i, if_neg (Ne.symm hne), smul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hregroup : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : Module.End k (Fock d R),
        (a1 + a2 + (a3 + a4)) + (b1 + b2 + (b3 + b4)) =
          (a1 + b1) + (a4 + b4) + (a3 + b2) + (a2 + b3) := fun _ _ _ _ _ _ _ _ => by abel
    rw [hregroup, hcc, hbb, hbc1, hbc2, zero_add, zero_add, ← add_smul, ← Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl; intro i _; exact add_comm _ _
  · intro c ρ hskew hjac hρ
    refine ⟨?_, brst_sq_zero c ρ hskew hjac hρ, ?_⟩
    · intro f p hf S hS
      simp only [brstDiff, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
        Pi.sub_apply, Pi.smul_apply, Finset.sum_apply]
      have h1 : ∀ i : Fin d, bOp (k := k) (R := R) i (leftMul (k := k) (d := d) (ρ i) f) S = 0 := by
        intro i
        change (if i ∈ S then koszulSign i S • (ρ i * f (S.erase i)) else 0) = 0
        split_ifs with hi
        · rw [hf (S.erase i) (by have h1 := Finset.card_erase_of_mem hi; have h2 := Finset.card_pos.mpr ⟨i, hi⟩; omega)]; simp
        · rfl
      have h2 : ∀ i j l : Fin d, bOp (k := k) (R := R) i (bOp (k := k) j (cOp (k := k) l f)) S = 0 := by
        intro i j l
        change (if i ∈ S then koszulSign i S • (if j ∈ S.erase i then koszulSign j (S.erase i) •
          (if l ∉ (S.erase i).erase j then koszulSign l ((S.erase i).erase j) •
            f (insert l ((S.erase i).erase j)) else 0) else 0) else 0) = 0
        split_ifs with hi hj hl
        · simp
        · have hc1 : (S.erase i).card = S.card - 1 := Finset.card_erase_of_mem hi
          have hc2 : ((S.erase i).erase j).card = (S.erase i).card - 1 := Finset.card_erase_of_mem hj
          have hc3 : (insert l ((S.erase i).erase j)).card = ((S.erase i).erase j).card + 1 :=
            Finset.card_insert_of_notMem hl
          have hpos1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hi⟩
          have hpos2 : 1 ≤ (S.erase i).card := Finset.card_pos.mpr ⟨j, hj⟩
          rw [hf _ (by omega)]; simp
        · simp
        · rfl
      simp [h1, h2]
    · intro r
      have hdeg : brstDiff c ρ (deg0 r) = fun S =>
          ∑ i : Fin d, if S = {i} then ρ i * r else 0 := by
        funext S
        simp only [brstDiff, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
          Pi.sub_apply, Pi.smul_apply, Finset.sum_apply]
        have h2 : ∀ i j l : Fin d, bOp (k := k) (R := R) i (bOp (k := k) j (cOp (k := k) l (deg0 r))) S = 0 := by
          intro i j l
          change (if i ∈ S then koszulSign i S • (if j ∈ S.erase i then koszulSign j (S.erase i) •
            (if l ∉ (S.erase i).erase j then koszulSign l ((S.erase i).erase j) •
              deg0 r (insert l ((S.erase i).erase j)) else 0) else 0) else 0) = 0
          split_ifs with hi hj hl
          · simp
          · simp [deg0, Finset.insert_ne_empty]
          · simp
          · rfl
        simp [h2]
        apply Finset.sum_congr rfl; intro i _
        change (if i ∈ S then koszulSign i S • (ρ i * deg0 r (S.erase i)) else 0) =
          if S = {i} then ρ i * r else 0
        by_cases hSi : S = {i}
        · subst hSi; simp [deg0, koszulSign, Finset.filter_singleton]
        · rw [if_neg hSi]
          split_ifs with hi
          · have hne : S.erase i ≠ ∅ := fun he => hSi (by
              rw [← Finset.insert_erase hi, he]; simp)
            simp [deg0, hne]
          · rfl
      rw [hdeg]
      constructor
      · intro h i
        have := congrFun h {i}
        simpa [Finset.singleton_inj] using this
      · intro h
        funext S
        apply Finset.sum_eq_zero; intro i _
        split_ifs
        · exact h i
        · rfl
  · let ρ : Fin 3 → Matrix (Fin 3) (Fin 3) k := fun i =>
      Matrix.of fun a b => eps3 k i b a
    have hρ : ∀ i j : Fin 3, ρ i * ρ j - ρ j * ρ i = ∑ l : Fin 3, eps3 k i j l • ρ l := by
      intro i j
      apply Matrix.ext; intro a b
      let eZ : Fin 3 → Fin 3 → Fin 3 → ℤ := fun p q r =>
        if (p, q, r) = (0, 1, 2) ∨ (p, q, r) = (1, 2, 0) ∨ (p, q, r) = (2, 0, 1) then 1
        else if (p, q, r) = (0, 2, 1) ∨ (p, q, r) = (2, 1, 0) ∨ (p, q, r) = (1, 0, 2) then -1
        else 0
      have he : ∀ p q r : Fin 3, eps3 k p q r = (eZ p q r : k) := fun p q r => by
        fin_cases p <;> fin_cases q <;> fin_cases r <;> simp [eps3, eZ]
      have hz : ∀ p q r s : Fin 3,
          (∑ t : Fin 3, eZ p t r * eZ q s t - ∑ t : Fin 3, eZ q t r * eZ p s t) =
            ∑ l : Fin 3, eZ p q l * eZ l s r := by decide
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, ρ, Matrix.of_apply, he]
      exact_mod_cast hz i j a b
    refine ⟨ρ, eps3_skew k, eps3_jacobi k, hρ, ?_⟩
    intro h0
    have hval := congrFun (congrArg (fun f : Module.End k (Fock 3 (Matrix (Fin 3) (Fin 3) k)) =>
      f (deg0 1)) h0) {0}
    have h2 : ∀ i j l : Fin 3, bOp (k := k) (R := Matrix (Fin 3) (Fin 3) k) i (bOp (k := k) j (cOp (k := k) l (deg0 1))) {0} = 0 := by
      intro i j l
      change (if i ∈ ({0} : Finset (Fin 3)) then koszulSign i {0} • (if j ∈ ({0} : Finset (Fin 3)).erase i then koszulSign j (({0} : Finset (Fin 3)).erase i) • (if l ∉ (({0} : Finset (Fin 3)).erase i).erase j then koszulSign l ((({0} : Finset (Fin 3)).erase i).erase j) • deg0 (1 : Matrix (Fin 3) (Fin 3) k) (insert l ((({0} : Finset (Fin 3)).erase i).erase j)) else 0) else 0) else 0) = 0
      by_cases hi : i ∈ ({0} : Finset (Fin 3))
      · simp at hi; subst hi; simp
      · simp [hi]
    simp only [brstDiff, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      LinearMap.zero_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, Finset.sum_apply,
      Module.End.mul_apply, h2, smul_zero, Finset.sum_const_zero, sub_zero] at hval
    have hsum : (∑ i : Fin 3, bOp (k := k) (R := Matrix (Fin 3) (Fin 3) k) i
        (leftMul (k := k) (d := 3) (ρ i) (deg0 1)) {0}) = ρ 0 := by
      rw [Finset.sum_eq_single 0]
      · change (if (0 : Fin 3) ∈ ({0} : Finset (Fin 3)) then koszulSign 0 {0} • (ρ 0 * deg0 1 (({0} : Finset (Fin 3)).erase 0)) else 0) = ρ 0
        simp [koszulSign, deg0, Finset.filter_singleton]
      · intro i _ hne
        change (if i ∈ ({0} : Finset (Fin 3)) then _ else 0) = 0
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum] at hval
    have hent := congrFun (congrFun hval 2) 1
    simp [ρ, eps3] at hent
