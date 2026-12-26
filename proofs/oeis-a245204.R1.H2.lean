import OMAReductions.R_oeis_a245204_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace OMA.R_oeis_a245204_R1.H2_aux

open Finset BigOperators

private lemma choose_prod_neg {p r : ℕ} (hr : r ≤ p - 1) :
    (-1 : ℤ) ^ r * (r.factorial : ℤ) * ((p - 1).choose r : ℤ) =
      ∏ j ∈ Icc 1 r, ((j : ℤ) - (p : ℤ)) := by
  induction r with
  | zero => simp
  | succ k ih =>
    have hk : k ≤ p - 1 := Nat.le_of_succ_le hr
    rw [Finset.prod_Icc_succ_top (by omega)]
    rw [← ih hk]
    have hch : (p - 1).choose (k + 1) * (k + 1) = (p - 1).choose k * (p - 1 - k) := by
      have h := Nat.choose_succ_right_eq (p - 1) k
      linarith
    have hchZ : ((p - 1).choose (k + 1) : ℤ) * ((k + 1 : ℕ) : ℤ) =
        ((p - 1).choose k : ℤ) * ((p - 1 - k : ℕ) : ℤ) := by exact_mod_cast hch
    have hsub : ((p - 1 - k : ℕ) : ℤ) = (p : ℤ) - (k + 1 : ℕ) := by omega
    rw [Nat.factorial_succ, pow_succ]
    calc
      (-1 : ℤ) ^ k * -1 * (((k + 1) * k.factorial : ℕ) : ℤ) * ((p - 1).choose (k + 1) : ℤ)
          = (-1 : ℤ) ^ k * (k.factorial : ℤ) * (-(((p - 1).choose (k + 1) : ℤ) * ((k + 1 : ℕ) : ℤ))) := by
              push_cast; ring
      _ = (-1 : ℤ) ^ k * (k.factorial : ℤ) * (-(((p - 1).choose k : ℤ) * ((p - 1 - k : ℕ) : ℤ))) := by
              rw [hchZ]
      _ = (-1 : ℤ) ^ k * (k.factorial : ℤ) * ((p - 1).choose k : ℤ) * (((k + 1 : ℕ) : ℤ) - (p : ℤ)) := by
              rw [hsub]; push_cast; ring

private lemma choose_prod_pos (p r : ℕ) :
    (r.factorial : ℤ) * ((p + r).choose r : ℤ) =
      ∏ j ∈ Icc 1 r, ((j : ℤ) + (p : ℤ)) := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega)]
    rw [← ih]
    have hch : (p + (k + 1)).choose (k + 1) * (k + 1) = (p + k).choose k * (p + (k + 1)) := by
      have h := Nat.add_one_mul_choose_eq (p + k) k
      have heq : p + (k + 1) = p + k + 1 := by omega
      rw [heq]
      linarith
    have hchZ : ((p + (k + 1)).choose (k + 1) : ℤ) * ((k + 1 : ℕ) : ℤ) =
        ((p + k).choose k : ℤ) * ((p + (k + 1) : ℕ) : ℤ) := by exact_mod_cast hch
    rw [Nat.factorial_succ]
    calc
      (((k + 1) * k.factorial : ℕ) : ℤ) * ((p + (k + 1)).choose (k + 1) : ℤ)
          = (k.factorial : ℤ) * (((p + (k + 1)).choose (k + 1) : ℤ) * ((k + 1 : ℕ) : ℤ)) := by
              push_cast; ring
      _ = (k.factorial : ℤ) * (((p + k).choose k : ℤ) * ((p + (k + 1) : ℕ) : ℤ)) := by
              rw [hchZ]
      _ = (k.factorial : ℤ) * ((p + k).choose k : ℤ) * (((k + 1 : ℕ) : ℤ) + (p : ℤ)) := by
              push_cast; ring

private lemma prod_Icc_eq_factorial (r : ℕ) :
    ∏ j ∈ Icc 1 r, j = r.factorial := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, mul_comm]

private lemma prod_one_sub_sq_zero {R ι : Type*} [CommRing R] {c : R} (hc : c ^ 2 = 0)
    (s : Finset ι) (f : ι → R) :
    ∏ i ∈ s, (1 - c * f i) = 1 - c * ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    have hmul : c * c = 0 := by simpa [sq] using hc
    calc
      (1 - c * f a) * (1 - c * ∑ i ∈ s, f i)
          = 1 - c * (f a + ∑ i ∈ s, f i) + (c * c) * (f a * ∑ i ∈ s, f i) := by ring
      _ = 1 - c * (f a + ∑ i ∈ s, f i) := by rw [hmul]; ring

private lemma zmod_mul_inv_of_coprime {n a : ℕ} (h : Nat.Coprime a n) :
    (a : ZMod n) * (a : ZMod n)⁻¹ = 1 := by
  have hu : IsUnit (a : ZMod n) := (ZMod.isUnit_iff_coprime a n).2 h
  exact ZMod.mul_inv_of_unit _ hu

private lemma coprime_factorial_of_lt {p r : ℕ} (hp : p.Prime) (hr : r < p) :
    Nat.Coprime r.factorial p := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ]
    refine Nat.Coprime.mul_left ?_ (ih (by omega))
    exact (hp.coprime_iff_not_dvd.2 (fun h => by
      have := Nat.le_of_dvd (by omega) h
      omega)).symm

private lemma B_zmod_eq {p r : ℕ} (hp : p.Prime) (hr : r < p) :
    let B : ℤ := (-1 : ℤ) ^ r * ((p - 1).choose r : ℤ) * ((p + r).choose r : ℤ)
    (B : ZMod (p ^ 3)) =
      1 - (p : ZMod (p ^ 3)) ^ 2 * ∑ j ∈ Icc 1 r, ((j : ZMod (p ^ 3))⁻¹) ^ 2 := by
  intro B
  have hB_Z : (r.factorial : ℤ) ^ 2 * B =
      ∏ j ∈ Icc 1 r, ((j : ℤ) ^ 2 - (p : ℤ) ^ 2) := by
    have h1 := choose_prod_neg (by omega : r ≤ p - 1)
    have h2 := choose_prod_pos p r
    calc
      (r.factorial : ℤ) ^ 2 * B
          = ((-1 : ℤ) ^ r * (r.factorial : ℤ) * ((p - 1).choose r : ℤ)) *
              ((r.factorial : ℤ) * ((p + r).choose r : ℤ)) := by
                dsimp [B]; ring
      _ = (∏ j ∈ Icc 1 r, ((j : ℤ) - (p : ℤ))) * (∏ j ∈ Icc 1 r, ((j : ℤ) + (p : ℤ))) := by
            rw [h1, h2]
      _ = ∏ j ∈ Icc 1 r, (((j : ℤ) - (p : ℤ)) * ((j : ℤ) + (p : ℤ))) := by
            rw [← Finset.prod_mul_distrib]
      _ = ∏ j ∈ Icc 1 r, ((j : ℤ) ^ 2 - (p : ℤ) ^ 2) := by
            apply Finset.prod_congr rfl; intro j _; ring
  have hB_M : ((r.factorial : ZMod (p ^ 3))) ^ 2 * (B : ZMod (p ^ 3)) =
      ∏ j ∈ Icc 1 r, ((j : ZMod (p ^ 3)) ^ 2 - (p : ZMod (p ^ 3)) ^ 2) := by
    have := congrArg (fun x : ℤ => (x : ZMod (p ^ 3))) hB_Z
    push_cast at this
    exact this
  have hfactor : ∏ j ∈ Icc 1 r, ((j : ZMod (p ^ 3)) ^ 2 - (p : ZMod (p ^ 3)) ^ 2) =
      ((r.factorial : ZMod (p ^ 3))) ^ 2 *
        ∏ j ∈ Icc 1 r, (1 - (p : ZMod (p ^ 3)) ^ 2 * ((j : ZMod (p ^ 3))⁻¹) ^ 2) := by
    have hterm : ∀ j ∈ Icc 1 r,
        ((j : ZMod (p ^ 3)) ^ 2 - (p : ZMod (p ^ 3)) ^ 2) =
          (j : ZMod (p ^ 3)) ^ 2 * (1 - (p : ZMod (p ^ 3)) ^ 2 * ((j : ZMod (p ^ 3))⁻¹) ^ 2) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hcop : Nat.Coprime j (p ^ 3) :=
        ((hp.coprime_iff_not_dvd.2 (fun h => by
          have := Nat.le_of_dvd (by omega) h
          omega)).symm).pow_right 3
      have hinv : (j : ZMod (p ^ 3)) * (j : ZMod (p ^ 3))⁻¹ = 1 := zmod_mul_inv_of_coprime hcop
      have hinv2 : (j : ZMod (p ^ 3)) ^ 2 * ((j : ZMod (p ^ 3))⁻¹) ^ 2 = 1 := by
        rw [← mul_pow, hinv, one_pow]
      calc
        (j : ZMod (p ^ 3)) ^ 2 - (p : ZMod (p ^ 3)) ^ 2
            = (j : ZMod (p ^ 3)) ^ 2 - (p : ZMod (p ^ 3)) ^ 2 * ((j : ZMod (p ^ 3)) ^ 2 * ((j : ZMod (p ^ 3))⁻¹) ^ 2) := by
                rw [hinv2, mul_one]
        _ = (j : ZMod (p ^ 3)) ^ 2 * (1 - (p : ZMod (p ^ 3)) ^ 2 * ((j : ZMod (p ^ 3))⁻¹) ^ 2) := by ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow]
    congr 1
    have hfact := congrArg (fun k : ℕ => (k : ZMod (p ^ 3))) (prod_Icc_eq_factorial r)
    push_cast at hfact
    rw [hfact]
  have hp4 : ((p : ZMod (p ^ 3)) ^ 2) ^ 2 = 0 := by
    have hp3 : (p : ZMod (p ^ 3)) ^ 3 = 0 := by
      exact_mod_cast (ZMod.natCast_self (p ^ 3))
    calc
      ((p : ZMod (p ^ 3)) ^ 2) ^ 2 = (p : ZMod (p ^ 3)) ^ 3 * (p : ZMod (p ^ 3)) := by ring
      _ = 0 := by rw [hp3, zero_mul]
  rw [hfactor, prod_one_sub_sq_zero hp4] at hB_M
  have hcopf : Nat.Coprime r.factorial (p ^ 3) := (coprime_factorial_of_lt hp hr).pow_right 3
  have hinvf : (r.factorial : ZMod (p ^ 3)) * (r.factorial : ZMod (p ^ 3))⁻¹ = 1 :=
    zmod_mul_inv_of_coprime hcopf
  have hinvf2 : ((r.factorial : ZMod (p ^ 3))⁻¹) ^ 2 * ((r.factorial : ZMod (p ^ 3))) ^ 2 = 1 := by
    rw [← mul_pow, mul_comm, hinvf, one_pow]
  calc
    (B : ZMod (p ^ 3))
        = (((r.factorial : ZMod (p ^ 3))⁻¹) ^ 2 * ((r.factorial : ZMod (p ^ 3))) ^ 2) * (B : ZMod (p ^ 3)) := by
            rw [hinvf2, one_mul]
    _ = ((r.factorial : ZMod (p ^ 3))⁻¹) ^ 2 * (((r.factorial : ZMod (p ^ 3))) ^ 2 * (B : ZMod (p ^ 3))) := by ring
    _ = ((r.factorial : ZMod (p ^ 3))⁻¹) ^ 2 * (((r.factorial : ZMod (p ^ 3))) ^ 2 *
          (1 - (p : ZMod (p ^ 3)) ^ 2 * ∑ j ∈ Icc 1 r, ((j : ZMod (p ^ 3))⁻¹) ^ 2)) := by rw [hB_M]
    _ = (((r.factorial : ZMod (p ^ 3))⁻¹) ^ 2 * ((r.factorial : ZMod (p ^ 3))) ^ 2) *
          (1 - (p : ZMod (p ^ 3)) ^ 2 * ∑ j ∈ Icc 1 r, ((j : ZMod (p ^ 3))⁻¹) ^ 2) := by ring
    _ = 1 - (p : ZMod (p ^ 3)) ^ 2 * ∑ j ∈ Icc 1 r, ((j : ZMod (p ^ 3))⁻¹) ^ 2 := by
          rw [hinvf2, one_mul]

private lemma alt_sum_split {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    let H := fun r : ℕ => ∑ j ∈ Icc 1 r, ((j : ZMod (p ^ 3))⁻¹) ^ 2
    2 * ∑ j ∈ Icc 1 (p / 4), (-1 : ZMod (p ^ 3)) ^ j * ((j : ZMod (p ^ 3))⁻¹) ^ 2 =
      H (p / 8) - 2 * H (p / 4) := by
  intro H
  have h2cop : Nat.Coprime 2 (p ^ 3) := by
    have h2ne : p ≠ 2 := by omega
    have h2 : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.2 (fun h => by
      have := Nat.le_of_dvd (by norm_num) h
      omega)).symm
    exact h2.pow_right 3
  have h2inv : (2 : ZMod (p ^ 3)) * (2 : ZMod (p ^ 3))⁻¹ = 1 := zmod_mul_inv_of_coprime h2cop
  have hsplit : ∑ j ∈ Icc 1 (p / 4), (-1 : ZMod (p ^ 3)) ^ j * ((j : ZMod (p ^ 3))⁻¹) ^ 2 =
      2 * ∑ j ∈ (Icc 1 (p / 4)).filter Even, ((j : ZMod (p ^ 3))⁻¹) ^ 2 - H (p / 4) := by
    have h := Finset.sum_filter_add_sum_filter_not (Icc 1 (p / 4)) Even
      (fun j => ((j : ZMod (p ^ 3))⁻¹) ^ 2)
    have h' := Finset.sum_filter_add_sum_filter_not (Icc 1 (p / 4)) Even
      (fun j => (-1 : ZMod (p ^ 3)) ^ j * ((j : ZMod (p ^ 3))⁻¹) ^ 2)
    have heven : ∑ j ∈ (Icc 1 (p / 4)).filter Even, (-1 : ZMod (p ^ 3)) ^ j * ((j : ZMod (p ^ 3))⁻¹) ^ 2 =
        ∑ j ∈ (Icc 1 (p / 4)).filter Even, ((j : ZMod (p ^ 3))⁻¹) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨_, hjE⟩ := Finset.mem_filter.1 hj
      rw [hjE.neg_one_pow, one_mul]
    have hodd : ∑ j ∈ (Icc 1 (p / 4)).filter (fun j => ¬Even j),
          (-1 : ZMod (p ^ 3)) ^ j * ((j : ZMod (p ^ 3))⁻¹) ^ 2 =
        - ∑ j ∈ (Icc 1 (p / 4)).filter (fun j => ¬Even j), ((j : ZMod (p ^ 3))⁻¹) ^ 2 := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨_, hjO⟩ := Finset.mem_filter.1 hj
      have ho : Odd j := Nat.not_even_iff_odd.1 hjO
      rw [ho.neg_one_pow, neg_one_mul]
    dsimp [H]
    rw [← h', heven, hodd, ← h]
    ring
  have heven_eq : ∑ j ∈ (Icc 1 (p / 4)).filter Even, ((j : ZMod (p ^ 3))⁻¹) ^ 2 =
      ((2 : ZMod (p ^ 3))⁻¹) ^ 2 * H (p / 8) := by
    dsimp [H]
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => j / 2) ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨hjI, hjE⟩ := Finset.mem_filter.1 hj
      rw [Finset.mem_Icc] at hjI ⊢
      obtain ⟨k, rfl⟩ := hjE
      omega
    · intro j1 hj1 j2 hj2 heq
      obtain ⟨_, hj1E⟩ := Finset.mem_filter.1 hj1
      obtain ⟨_, hj2E⟩ := Finset.mem_filter.1 hj2
      obtain ⟨k1, rfl⟩ := hj1E
      obtain ⟨k2, rfl⟩ := hj2E
      omega
    · intro k hk
      refine ⟨2 * k, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      rw [Finset.mem_Icc] at hk
      exact ⟨by omega, even_two_mul k⟩
    · intro j hj
      obtain ⟨hjI, hjE⟩ := Finset.mem_filter.1 hj
      rw [Finset.mem_Icc] at hjI
      obtain ⟨k, hk⟩ := hjE
      have hj2 : j = 2 * (j / 2) := by omega
      have hcast : (j : ZMod (p ^ 3)) = (2 : ZMod (p ^ 3)) * ((j / 2 : ℕ) : ZMod (p ^ 3)) := by
        conv_lhs => rw [hj2]
        push_cast; rfl
      have hkj_cop : Nat.Coprime (j / 2) (p ^ 3) :=
        ((hp.coprime_iff_not_dvd.2 (fun h => by
          have := Nat.le_of_dvd (by omega) h
          omega)).symm).pow_right 3
      have hkj_inv : ((j / 2 : ℕ) : ZMod (p ^ 3)) * ((j / 2 : ℕ) : ZMod (p ^ 3))⁻¹ = 1 :=
        zmod_mul_inv_of_coprime hkj_cop
      have hj_cop : Nat.Coprime j (p ^ 3) :=
        ((hp.coprime_iff_not_dvd.2 (fun h => by
          have := Nat.le_of_dvd (by omega) h
          omega)).symm).pow_right 3
      have hj_inv : (j : ZMod (p ^ 3)) * (j : ZMod (p ^ 3))⁻¹ = 1 := zmod_mul_inv_of_coprime hj_cop
      have hinv_eq : (j : ZMod (p ^ 3))⁻¹ = (2 : ZMod (p ^ 3))⁻¹ * ((j / 2 : ℕ) : ZMod (p ^ 3))⁻¹ := by
        calc
          (j : ZMod (p ^ 3))⁻¹
              = (j : ZMod (p ^ 3))⁻¹ * (((2 : ZMod (p ^ 3)) * (2 : ZMod (p ^ 3))⁻¹) *
                  (((j / 2 : ℕ) : ZMod (p ^ 3)) * ((j / 2 : ℕ) : ZMod (p ^ 3))⁻¹)) := by
                    rw [h2inv, hkj_inv, one_mul, mul_one]
          _ = ((j : ZMod (p ^ 3))⁻¹ * ((2 : ZMod (p ^ 3)) * ((j / 2 : ℕ) : ZMod (p ^ 3)))) *
                ((2 : ZMod (p ^ 3))⁻¹ * ((j / 2 : ℕ) : ZMod (p ^ 3))⁻¹) := by ring
          _ = ((j : ZMod (p ^ 3)) * (j : ZMod (p ^ 3))⁻¹) *
                ((2 : ZMod (p ^ 3))⁻¹ * ((j / 2 : ℕ) : ZMod (p ^ 3))⁻¹) := by rw [← hcast, mul_comm (j : ZMod (p ^ 3))⁻¹]
          _ = (2 : ZMod (p ^ 3))⁻¹ * ((j / 2 : ℕ) : ZMod (p ^ 3))⁻¹ := by rw [hj_inv, one_mul]
      rw [hinv_eq, mul_pow]
  rw [hsplit, heven_eq]
  have h4inv : (4 : ZMod (p ^ 3)) * ((2 : ZMod (p ^ 3))⁻¹) ^ 2 = 1 := by
    calc
      (4 : ZMod (p ^ 3)) * ((2 : ZMod (p ^ 3))⁻¹) ^ 2
          = ((2 : ZMod (p ^ 3)) * (2 : ZMod (p ^ 3))⁻¹) ^ 2 := by ring
      _ = 1 := by rw [h2inv, one_pow]
  calc
    2 * (2 * (((2 : ZMod (p ^ 3))⁻¹) ^ 2 * H (p / 8)) - H (p / 4))
        = ((4 : ZMod (p ^ 3)) * ((2 : ZMod (p ^ 3))⁻¹) ^ 2) * H (p / 8) - 2 * H (p / 4) := by ring
    _ = H (p / 8) - 2 * H (p / 4) := by rw [h4inv, one_mul]

private lemma rat_sum_zmod_eq {p : ℕ} (hp : p.Prime) :
    let A : ℚ := ∑ j ∈ Icc 1 (p / 4), (-1 : ℚ) ^ j / (j : ℚ) ^ 2
    (A.num : ZMod (p ^ 3)) =
      (A.den : ZMod (p ^ 3)) *
        ∑ j ∈ Icc 1 (p / 4), (-1 : ZMod (p ^ 3)) ^ j * ((j : ZMod (p ^ 3))⁻¹) ^ 2 := by
  intro A
  let D : ℕ := (p / 4).factorial ^ 2
  have hD_ne : D ≠ 0 := pow_ne_zero 2 (Nat.factorial_ne_zero _)
  let N : ℤ := ∑ j ∈ Icc 1 (p / 4),
    (-1 : ℤ) ^ j * (∏ k ∈ (Icc 1 (p / 4)).erase j, (k : ℤ)) ^ 2
  have hAQ : A * (D : ℚ) = (N : ℚ) := by
    dsimp [A, D, N]
    rw [Finset.sum_mul]
    push_cast
    apply Finset.sum_congr rfl
    intro j hj
    have hprod_eq : (∏ k ∈ (Icc 1 (p / 4)).erase j, (k : ℚ)) * (j : ℚ) = ((p / 4).factorial : ℚ) := by
      rw [Finset.prod_erase_mul _ _ hj]
      have h := congrArg (fun m : ℕ => (m : ℚ)) (prod_Icc_eq_factorial (p / 4))
      push_cast at h
      exact h
    have hj_ne : (j : ℚ) ≠ 0 := by
      rw [Finset.mem_Icc] at hj
      exact_mod_cast (by omega : j ≠ 0)
    rw [← hprod_eq, mul_pow, div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero 2 hj_ne)]
  have hnum_Q : (A.num : ℚ) * (D : ℚ) = (N : ℚ) * (A.den : ℚ) := by
    have hden_ne : (A.den : ℚ) ≠ 0 := by exact_mod_cast A.pos.ne'
    have hrat : A = (A.num : ℚ) / (A.den : ℚ) := (Rat.num_div_den A).symm
    rw [hrat] at hAQ
    calc
      (A.num : ℚ) * (D : ℚ) = ((A.num : ℚ) / (A.den : ℚ) * (D : ℚ)) * (A.den : ℚ) := by
        field_simp
      _ = (N : ℚ) * (A.den : ℚ) := by rw [hAQ]
  have hnum_Z : A.num * (D : ℤ) = N * (A.den : ℤ) := by exact_mod_cast hnum_Q
  have hnum_M : (A.num : ZMod (p ^ 3)) * (D : ZMod (p ^ 3)) =
      (N : ZMod (p ^ 3)) * (A.den : ZMod (p ^ 3)) := by
    have := congrArg (fun x : ℤ => (x : ZMod (p ^ 3))) hnum_Z
    push_cast at this
    exact this
  have hcopD : Nat.Coprime (p / 4).factorial (p ^ 3) :=
    (coprime_factorial_of_lt hp (by have := hp.pos; omega)).pow_right 3
  have hinvf : ((p / 4).factorial : ZMod (p ^ 3)) * ((p / 4).factorial : ZMod (p ^ 3))⁻¹ = 1 :=
    zmod_mul_inv_of_coprime hcopD
  have hD_inv : (D : ZMod (p ^ 3)) * (((p / 4).factorial : ZMod (p ^ 3))⁻¹) ^ 2 = 1 := by
    dsimp [D]
    push_cast
    rw [← mul_pow, hinvf, one_pow]
  have hN_eq : (N : ZMod (p ^ 3)) * (((p / 4).factorial : ZMod (p ^ 3))⁻¹) ^ 2 =
      ∑ j ∈ Icc 1 (p / 4), (-1 : ZMod (p ^ 3)) ^ j * ((j : ZMod (p ^ 3))⁻¹) ^ 2 := by
    dsimp [N]
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    have hprod_eq : (∏ k ∈ (Icc 1 (p / 4)).erase j, (k : ZMod (p ^ 3))) * (j : ZMod (p ^ 3)) =
        ((p / 4).factorial : ZMod (p ^ 3)) := by
      rw [Finset.prod_erase_mul _ _ hj]
      have h := congrArg (fun m : ℕ => (m : ZMod (p ^ 3))) (prod_Icc_eq_factorial (p / 4))
      push_cast at h
      exact h
    have hj_cop : Nat.Coprime j (p ^ 3) := by
      rw [Finset.mem_Icc] at hj
      exact ((hp.coprime_iff_not_dvd.2 (fun h => by
        have := Nat.le_of_dvd (by omega) h
        omega)).symm).pow_right 3
    have hj_inv : (j : ZMod (p ^ 3)) * (j : ZMod (p ^ 3))⁻¹ = 1 := zmod_mul_inv_of_coprime hj_cop
    have hterm_inv : (∏ k ∈ (Icc 1 (p / 4)).erase j, (k : ZMod (p ^ 3))) *
        ((p / 4).factorial : ZMod (p ^ 3))⁻¹ = (j : ZMod (p ^ 3))⁻¹ := by
      calc
        (∏ k ∈ (Icc 1 (p / 4)).erase j, (k : ZMod (p ^ 3))) * ((p / 4).factorial : ZMod (p ^ 3))⁻¹
            = (∏ k ∈ (Icc 1 (p / 4)).erase j, (k : ZMod (p ^ 3))) * ((p / 4).factorial : ZMod (p ^ 3))⁻¹ *
                ((j : ZMod (p ^ 3)) * (j : ZMod (p ^ 3))⁻¹) := by rw [hj_inv, mul_one]
        _ = ((∏ k ∈ (Icc 1 (p / 4)).erase j, (k : ZMod (p ^ 3))) * (j : ZMod (p ^ 3))) *
              ((p / 4).factorial : ZMod (p ^ 3))⁻¹ * (j : ZMod (p ^ 3))⁻¹ := by ring
        _ = (((p / 4).factorial : ZMod (p ^ 3)) * ((p / 4).factorial : ZMod (p ^ 3))⁻¹) *
              (j : ZMod (p ^ 3))⁻¹ := by rw [hprod_eq]
        _ = (j : ZMod (p ^ 3))⁻¹ := by rw [hinvf, one_mul]
    calc
      (-1 : ZMod (p ^ 3)) ^ j * (∏ k ∈ (Icc 1 (p / 4)).erase j, (k : ZMod (p ^ 3))) ^ 2 *
          (((p / 4).factorial : ZMod (p ^ 3))⁻¹) ^ 2
          = (-1 : ZMod (p ^ 3)) ^ j *
              ((∏ k ∈ (Icc 1 (p / 4)).erase j, (k : ZMod (p ^ 3))) *
                ((p / 4).factorial : ZMod (p ^ 3))⁻¹) ^ 2 := by ring
      _ = (-1 : ZMod (p ^ 3)) ^ j * ((j : ZMod (p ^ 3))⁻¹) ^ 2 := by rw [hterm_inv]
  calc
    (A.num : ZMod (p ^ 3))
        = (A.num : ZMod (p ^ 3)) * ((D : ZMod (p ^ 3)) * (((p / 4).factorial : ZMod (p ^ 3))⁻¹) ^ 2) := by
            rw [hD_inv, mul_one]
    _ = ((A.num : ZMod (p ^ 3)) * (D : ZMod (p ^ 3))) * (((p / 4).factorial : ZMod (p ^ 3))⁻¹) ^ 2 := by ring
    _ = ((N : ZMod (p ^ 3)) * (A.den : ZMod (p ^ 3))) * (((p / 4).factorial : ZMod (p ^ 3))⁻¹) ^ 2 := by rw [hnum_M]
    _ = (A.den : ZMod (p ^ 3)) * ((N : ZMod (p ^ 3)) * (((p / 4).factorial : ZMod (p ^ 3))⁻¹) ^ 2) := by ring
    _ = (A.den : ZMod (p ^ 3)) *
          ∑ j ∈ Icc 1 (p / 4), (-1 : ZMod (p ^ 3)) ^ j * ((j : ZMod (p ^ 3))⁻¹) ^ 2 := by rw [hN_eq]

end OMA.R_oeis_a245204_R1.H2_aux

theorem OMA.solution : OMA.R_oeis_a245204_R1.H2 := by
  intro p hp hp5
  dsimp only
  let A : ℚ := ∑ j ∈ Finset.Icc 1 (p / 4), (-1 : ℚ) ^ j / (j : ℚ) ^ 2
  let B : ℕ → ℤ := fun r => (-1 : ℤ) ^ r * ((p - 1).choose r : ℤ) * ((p + r).choose r : ℤ)
  change (p : ℤ) ^ 3 ∣ (B (p / 8) - B (p / 4) ^ 2) * (A.den : ℤ) + (p : ℤ) ^ 2 * (2 * A.num)
  rw [show ((p : ℤ) ^ 3) = (((p ^ 3 : ℕ) : ℤ)) by push_cast; rfl]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have hB8 := OMA.R_oeis_a245204_R1.H2_aux.B_zmod_eq hp (by omega : p / 8 < p)
  have hB4 := OMA.R_oeis_a245204_R1.H2_aux.B_zmod_eq hp (by omega : p / 4 < p)
  have hA := OMA.R_oeis_a245204_R1.H2_aux.rat_sum_zmod_eq hp
  have hsplit := OMA.R_oeis_a245204_R1.H2_aux.alt_sum_split hp hp5
  have hp4 : ((p : ZMod (p ^ 3)) ^ 2) ^ 2 = 0 := by
    have hp3 : (p : ZMod (p ^ 3)) ^ 3 = 0 := by
      exact_mod_cast (ZMod.natCast_self (p ^ 3))
    calc
      ((p : ZMod (p ^ 3)) ^ 2) ^ 2 = (p : ZMod (p ^ 3)) ^ 3 * (p : ZMod (p ^ 3)) := by ring
      _ = 0 := by rw [hp3, zero_mul]
  change ((B (p / 8) : ZMod (p ^ 3)) - (B (p / 4) : ZMod (p ^ 3)) ^ 2) * (A.den : ZMod (p ^ 3)) +
    (p : ZMod (p ^ 3)) ^ 2 * (2 * (A.num : ZMod (p ^ 3))) = 0
  rw [hB8, hB4, hA]
  set H8 : ZMod (p ^ 3) := ∑ j ∈ Finset.Icc 1 (p / 8), ((j : ZMod (p ^ 3))⁻¹) ^ 2
  set H4 : ZMod (p ^ 3) := ∑ j ∈ Finset.Icc 1 (p / 4), ((j : ZMod (p ^ 3))⁻¹) ^ 2
  set S : ZMod (p ^ 3) := ∑ j ∈ Finset.Icc 1 (p / 4), (-1 : ZMod (p ^ 3)) ^ j * ((j : ZMod (p ^ 3))⁻¹) ^ 2
  have h2S : 2 * S = H8 - 2 * H4 := hsplit
  calc
    (1 - (p : ZMod (p ^ 3)) ^ 2 * H8 - (1 - (p : ZMod (p ^ 3)) ^ 2 * H4) ^ 2) * (A.den : ZMod (p ^ 3)) +
        (p : ZMod (p ^ 3)) ^ 2 * (2 * ((A.den : ZMod (p ^ 3)) * S))
        = (A.den : ZMod (p ^ 3)) *
            ((p : ZMod (p ^ 3)) ^ 2 * (2 * H4 - H8 + 2 * S) - ((p : ZMod (p ^ 3)) ^ 2) ^ 2 * H4 ^ 2) := by
          ring
    _ = (A.den : ZMod (p ^ 3)) *
          ((p : ZMod (p ^ 3)) ^ 2 * (2 * H4 - H8 + (H8 - 2 * H4)) - 0 * H4 ^ 2) := by
          rw [h2S, hp4]
    _ = 0 := by ring
