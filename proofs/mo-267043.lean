import OMAStatements.S_mo_267043
import Mathlib

open OMA.S_mo_267043

namespace Aux267043

/-- The ring of virtual characters of the two dimensional torus. -/
abbrev R : Type := FreeAbelianGroup (Multiplicative (ℤ × ℤ))

/-- the character with weight (a, b) -/
def e (a b : ℤ) : R := FreeAbelianGroup.of (Multiplicative.ofAdd (a, b))

theorem e_mul (a b c d : ℤ) : e a b * e c d = e (a + c) (b + d) := by
  unfold e
  rw [FreeAbelianGroup.of_mul_of]
  rfl

theorem e_zero : e 0 0 = 1 := rfl

theorem e_congr {a b c d : ℤ} (h1 : a = c) (h2 : b = d) : e a b = e c d := by rw [h1, h2]

/-- telescoping sum in the x direction -/
theorem tel_x (m : ℕ) : (1 - e 1 0) * ∑ i ∈ Finset.range m, e i 0 = 1 - e m 0 := by
  induction m with
  | zero => simp [e_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, e_mul, e_congr (add_comm 1 (m : ℤ)) (add_zero 0)]
    push_cast
    ring

theorem tel_x' (m : ℕ) : (1 - e 1 0) * e (-1) 0 * ∑ i ∈ Finset.range m, e (-(i : ℤ)) 0 = e (-(m : ℤ)) 0 - 1 := by
  induction m with
  | zero => simp [e_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, e_mul, sub_mul, e_mul, e_mul,
      e_congr (show (1 : ℤ) + -1 + -(m : ℤ) = -(m : ℤ) by ring) (show (0 : ℤ) + 0 + 0 = 0 by ring),
      e_congr (show (-1 : ℤ) + -(m : ℤ) = -((m + 1 : ℕ) : ℤ) by push_cast; ring) (add_zero 0)]
    ring

theorem tel_y (m : ℕ) : (1 - e 0 1) * ∑ i ∈ Finset.range m, e 0 i = 1 - e 0 m := by
  induction m with
  | zero => simp [e_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, e_mul, e_congr (add_zero 0) (add_comm 1 (m : ℤ))]
    push_cast
    ring

theorem tel_y' (m : ℕ) : (1 - e 0 1) * ∑ i ∈ Finset.range m, e 0 (-(i : ℤ)) = e 0 1 * e 0 (-(m : ℤ)) - e 0 1 := by
  induction m with
  | zero => simp [e_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, e_mul, e_mul,
      e_congr (add_zero 0) (show (1 : ℤ) + -((m + 1 : ℕ) : ℤ) = -(m : ℤ) by push_cast; ring)]
    ring

theorem refl_y (n : ℕ) :
    ∑ j ∈ Finset.range n, e 0 (-(j : ℤ)) = e 0 1 * e 0 (-(n : ℤ)) * ∑ j ∈ Finset.range n, e 0 j := by
  rw [Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [e_mul, e_mul]
  apply e_congr rfl
  omega

section diagram

variable (lam : YoungDiagram)

/-- rows with index at least k, moved up by k -/
def V (k K : ℕ) : R := ∑ i ∈ Finset.Ico k K, ∑ j ∈ Finset.range (lam.rowLen i), e ((i : ℤ) - k) j
def W (k K : ℕ) : R := ∑ i ∈ Finset.Ico k K, ∑ j ∈ Finset.range (lam.rowLen i), e (-((i : ℤ) - k)) (-(j : ℤ))
def T (k K : ℕ) : R := ∑ i ∈ Finset.Ico k K, ∑ j ∈ Finset.range (lam.rowLen i),
  (e (leg lam (i, j) + 1) (-arm lam (i, j)) + e (-leg lam (i, j)) (arm lam (i, j) + 1))

theorem swap {K : ℕ} (hK : K = lam.colLen 0) (k : ℕ) (f : ℕ → ℕ → R) :
    ∑ i ∈ Finset.Ico (k + 1) K, ∑ j ∈ Finset.range (lam.rowLen i), f i j =
      ∑ j ∈ Finset.range (lam.rowLen k), ∑ i ∈ Finset.Ico (k + 1) (lam.colLen j), f i j := by
  apply Finset.sum_comm'
  intro i j
  simp only [Finset.mem_Ico, Finset.mem_range]
  rw [← YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.mem_iff_lt_colLen]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, h3⟩, lam.up_left_mem (by omega) le_rfl h3⟩
  · rintro ⟨⟨h1, h3⟩, h4⟩
    refine ⟨⟨h1, ?_⟩, h3⟩
    rw [hK, ← YoungDiagram.mem_iff_lt_colLen]
    exact lam.up_left_mem le_rfl (Nat.zero_le _) h3

theorem f1 {K : ℕ} (hK : K = lam.colLen 0) (k : ℕ) : (1 - e 1 0) * V lam (k + 1) K =
    ∑ j ∈ Finset.range (lam.rowLen k), e 0 j -
      ∑ j ∈ Finset.range (lam.rowLen k), e 0 j * e ((lam.colLen j : ℤ) - (k + 1)) 0 := by
  unfold V
  rw [swap lam hK, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : k + 1 ≤ lam.colLen j := by
    rw [Finset.mem_range, ← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen] at hj
    exact hj
  rw [Finset.sum_Ico_eq_sum_range]
  have h1 : ∑ i ∈ Finset.range (lam.colLen j - (k + 1)), e (((k + 1 + i : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)) j =
      e 0 j * ∑ i ∈ Finset.range (lam.colLen j - (k + 1)), e i 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e_mul]
    apply e_congr <;> push_cast <;> ring
  rw [h1, mul_left_comm, tel_x, mul_sub, mul_one]
  congr 3
  push_cast [Nat.cast_sub hj']
  ring

theorem f1' {K : ℕ} (hK : K = lam.colLen 0) (k : ℕ) : (1 - e 1 0) * e (-1) 0 * W lam (k + 1) K =
    ∑ j ∈ Finset.range (lam.rowLen k), e 0 (-(j : ℤ)) * e (-((lam.colLen j : ℤ) - (k + 1))) 0 -
      ∑ j ∈ Finset.range (lam.rowLen k), e 0 (-(j : ℤ)) := by
  unfold W
  rw [swap lam hK, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : k + 1 ≤ lam.colLen j := by
    rw [Finset.mem_range, ← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen] at hj
    exact hj
  rw [Finset.sum_Ico_eq_sum_range]
  have h1 : ∑ i ∈ Finset.range (lam.colLen j - (k + 1)),
      e (-(((k + 1 + i : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ))) (-(j : ℤ)) =
      e 0 (-(j : ℤ)) * ∑ i ∈ Finset.range (lam.colLen j - (k + 1)), e (-(i : ℤ)) 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e_mul]
    apply e_congr <;> push_cast <;> ring
  rw [h1, mul_left_comm, tel_x', mul_sub, mul_one]
  congr 3
  push_cast [Nat.cast_sub hj']
  ring

theorem step {K : ℕ} (hK : K = lam.colLen 0) {k : ℕ} (hk : k < K)
    (ih : T lam (k + 1) K = W lam (k + 1) K + e 1 0 * e 0 1 * V lam (k + 1) K -
      V lam (k + 1) K * W lam (k + 1) K * (1 - e 1 0) * (1 - e 0 1)) :
    T lam k K = W lam k K + e 1 0 * e 0 1 * V lam k K - V lam k K * W lam k K * (1 - e 1 0) * (1 - e 0 1) := by
  have r1 : e 1 0 * e (-1) 0 = 1 := by rw [e_mul]; rfl
  have r2 : e 0 (lam.rowLen k) * e 0 (-(lam.rowLen k : ℤ)) = 1 := by
    rw [e_mul, e_congr (add_zero 0) (add_neg_cancel _)]; rfl
  have r3 := f1 lam hK k
  have r4 := f1' lam hK k
  have r5 := tel_y (lam.rowLen k)
  have r6 := tel_y' (lam.rowLen k)
  have r7 := refl_y (lam.rowLen k)
  have hV : V lam k K = ∑ j ∈ Finset.range (lam.rowLen k), e 0 j + e 1 0 * V lam (k + 1) K := by
    unfold V
    rw [Finset.sum_eq_sum_Ico_succ_bot hk, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [sub_self]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [e_mul]
      apply e_congr <;> push_cast <;> ring
  have hW : W lam k K = ∑ j ∈ Finset.range (lam.rowLen k), e 0 (-(j : ℤ)) + e (-1) 0 * W lam (k + 1) K := by
    unfold W
    rw [Finset.sum_eq_sum_Ico_succ_bot hk, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [sub_self, neg_zero]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [e_mul]
      apply e_congr <;> push_cast <;> ring
  have hT : T lam k K = e 1 0 * e 0 1 * e 0 (-(lam.rowLen k : ℤ)) *
        ∑ j ∈ Finset.range (lam.rowLen k), e 0 j * e ((lam.colLen j : ℤ) - (k + 1)) 0 +
      e 0 (lam.rowLen k) * ∑ j ∈ Finset.range (lam.rowLen k), e 0 (-(j : ℤ)) * e (-((lam.colLen j : ℤ) - (k + 1))) 0 +
      T lam (k + 1) K := by
    unfold T
    rw [Finset.sum_eq_sum_Ico_succ_bot hk]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [e_mul, arm, leg]
    congr 1 <;> apply e_congr <;> ring
  rw [hT, hV, hW, ih]
  generalize V lam (k + 1) K = M at *
  generalize W lam (k + 1) K = Ms at *
  generalize ∑ j ∈ Finset.range (lam.rowLen k), e 0 j * e ((lam.colLen j : ℤ) - (k + 1)) 0 = P at *
  generalize ∑ j ∈ Finset.range (lam.rowLen k), e 0 (-(j : ℤ)) * e (-((lam.colLen j : ℤ) - (k + 1))) 0 = Q at *
  generalize ∑ j ∈ Finset.range (lam.rowLen k), e 0 (-(j : ℤ)) = Ns at *
  generalize ∑ j ∈ Finset.range (lam.rowLen k), e 0 (j : ℤ) = N at *
  generalize e 0 (-(lam.rowLen k : ℤ)) = Yi at *
  generalize e 0 (lam.rowLen k : ℤ) = Y at *
  generalize e 1 0 = x at *
  generalize e (-1) 0 = xi at *
  generalize e 0 1 = y at *
  linear_combination (-(Ms - M * Ms * (1 - x) * (1 - y))) * r1 + (x * y * N) * r2 + (x * y * Yi) * r3 - Y * r4 +
    ((1 - x) * Ns + (1 - x) * xi * Ms) * r5 + (x * (1 - x) * M) * r6 - x * (1 - Y) * r7

theorem character (k : ℕ) (hk : k ≤ lam.colLen 0) :
    T lam k (lam.colLen 0) = W lam k (lam.colLen 0) + e 1 0 * e 0 1 * V lam k (lam.colLen 0) -
      V lam k (lam.colLen 0) * W lam k (lam.colLen 0) * (1 - e 1 0) * (1 - e 0 1) := by
  induction hd : lam.colLen 0 - k generalizing k with
  | zero =>
    have : k = lam.colLen 0 := by omega
    subst this
    simp [T, V, W]
  | succ d ih => exact step lam rfl (by omega) (ih (k + 1) (by omega) (by omega))

theorem sum_cells (f : ℕ × ℕ → R) : ∑ i ∈ Finset.Ico 0 (lam.colLen 0), ∑ j ∈ Finset.range (lam.rowLen i), f (i, j) =
    ∑ c ∈ lam.cells, f c := by
  rw [Finset.sum_sigma']
  apply Finset.sum_nbij' (fun s => (s.1, s.2)) (fun c => ⟨c.1, c.2⟩)
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    exact (YoungDiagram.mem_cells _).2 (YoungDiagram.mem_iff_lt_rowLen.2 h.2)
  · rintro ⟨i, j⟩ h
    have h1 := (YoungDiagram.mem_cells _).1 h
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]
    exact ⟨⟨Nat.zero_le _, YoungDiagram.mem_iff_lt_colLen.1 (lam.up_left_mem le_rfl (Nat.zero_le _) h1)⟩,
      YoungDiagram.mem_iff_lt_rowLen.1 h1⟩
  · rintro ⟨i, j⟩ _; rfl
  · rintro ⟨i, j⟩ _; rfl
  · rintro ⟨i, j⟩ _; rfl

/-- the arm-leg formula and the tautological formula for the tangent character agree -/
theorem character_cells : ∑ c ∈ lam.cells, (e (leg lam c + 1) (-arm lam c) + e (-leg lam c) (arm lam c + 1)) =
    ∑ c ∈ lam.cells, (e (-(c.1 : ℤ)) (-(c.2 : ℤ)) + e (c.1 + 1) (c.2 + 1)) +
      ∑ b ∈ lam.cells, ∑ c ∈ lam.cells, (e ((c.1 : ℤ) - b.1 + 1) ((c.2 : ℤ) - b.2) +
        e ((c.1 : ℤ) - b.1) ((c.2 : ℤ) - b.2 + 1) -
        (e ((c.1 : ℤ) - b.1) ((c.2 : ℤ) - b.2) + e ((c.1 : ℤ) - b.1 + 1) ((c.2 : ℤ) - b.2 + 1))) := by
  have h := character lam 0 (Nat.zero_le _)
  have hT : T lam 0 (lam.colLen 0) =
      ∑ c ∈ lam.cells, (e (leg lam c + 1) (-arm lam c) + e (-leg lam c) (arm lam c + 1)) := by
    rw [← sum_cells]; rfl
  have hV : V lam 0 (lam.colLen 0) = ∑ c ∈ lam.cells, e c.1 c.2 := by
    rw [← sum_cells]
    unfold V
    simp only [Nat.cast_zero, sub_zero]
  have hW : W lam 0 (lam.colLen 0) = ∑ c ∈ lam.cells, e (-(c.1 : ℤ)) (-(c.2 : ℤ)) := by
    rw [← sum_cells]
    unfold W
    simp only [Nat.cast_zero, sub_zero]
  rw [hT, hV, hW] at h
  rw [h, Finset.sum_add_distrib, add_sub_assoc, add_assoc]
  congr 1
  rw [sub_eq_add_neg]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [e_mul, e_mul]
    apply e_congr <;> ring
  · rw [mul_comm (∑ c ∈ lam.cells, e c.1 c.2), Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [e_mul]
    have h1 : e (-(b.1 : ℤ) + c.1) (-(b.2 : ℤ) + c.2) = e ((c.1 : ℤ) - b.1) ((c.2 : ℤ) - b.2) := by
      apply e_congr <;> ring
    have h2 : e ((c.1 : ℤ) - b.1 + 1) ((c.2 : ℤ) - b.2) = e ((c.1 : ℤ) - b.1) ((c.2 : ℤ) - b.2) * e 1 0 := by
      rw [e_mul, add_zero]
    have h3 : e ((c.1 : ℤ) - b.1) ((c.2 : ℤ) - b.2 + 1) = e ((c.1 : ℤ) - b.1) ((c.2 : ℤ) - b.2) * e 0 1 := by
      rw [e_mul, add_zero]
    have h4 : e ((c.1 : ℤ) - b.1 + 1) ((c.2 : ℤ) - b.2 + 1) =
        e ((c.1 : ℤ) - b.1) ((c.2 : ℤ) - b.2) * e 1 0 * e 0 1 := by
      rw [e_mul, e_mul, add_zero, add_zero]
    rw [h1, h2, h3, h4]
    ring

end diagram

/-! ### Multiplicative classes -/

section mult

variable (φ : ℝ → ℝ) (hφ : ∀ x, φ x ≠ 0) (e₁ e₂ : ℝ)

/-- the multiplicative class of a virtual character -/
noncomputable def Phi : R →+ Additive ℝˣ :=
  FreeAbelianGroup.lift fun w => Additive.ofMul (Units.mk0 (φ ((Multiplicative.toAdd w).1 * e₁ +
    (Multiplicative.toAdd w).2 * e₂)) (hφ _))

noncomputable def Psi (z : R) : ℝ := ((Phi φ hφ e₁ e₂ z).toMul : ℝˣ)

theorem Psi_e (a b : ℤ) : Psi φ hφ e₁ e₂ (e a b) = φ (a * e₁ + b * e₂) := by
  unfold Psi Phi e
  rw [FreeAbelianGroup.lift_apply_of]
  rfl

theorem Psi_add (y z : R) : Psi φ hφ e₁ e₂ (y + z) = Psi φ hφ e₁ e₂ y * Psi φ hφ e₁ e₂ z := by
  unfold Psi
  rw [map_add, toMul_add, Units.val_mul]

theorem Psi_sub (y z : R) : Psi φ hφ e₁ e₂ (y - z) = Psi φ hφ e₁ e₂ y / Psi φ hφ e₁ e₂ z := by
  unfold Psi
  rw [map_sub, toMul_sub, Units.val_div_eq_div_val]

theorem Psi_sum {ι : Type} (s : Finset ι) (f : ι → R) :
    Psi φ hφ e₁ e₂ (∑ i ∈ s, f i) = ∏ i ∈ s, Psi φ hφ e₁ e₂ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Psi]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, Psi_add, ih]

include hφ in
theorem tangent_eq (lam : YoungDiagram) : tangentClass φ e₁ e₂ lam =
        (∏ c ∈ lam.cells, φ (taut e₁ e₂ c) * φ (e₁ + e₂ - taut e₁ e₂ c)) *
          ∏ b ∈ lam.cells, ∏ c ∈ lam.cells, G φ e₁ e₂ (taut e₁ e₂ b - taut e₁ e₂ c) := by
  have h := congrArg (Psi φ hφ e₁ e₂) (character_cells lam)
  simp only [Psi_add, Psi_sub, Psi_sum, Psi_e] at h
  unfold tangentClass
  have h1 : ∏ c ∈ lam.cells, φ ((leg lam c + 1) * e₁ - arm lam c * e₂) * φ (-(leg lam c) * e₁ + (arm lam c + 1) * e₂) =
      ∏ c ∈ lam.cells, φ (((leg lam c + 1 : ℤ) : ℝ) * e₁ + ((-arm lam c : ℤ) : ℝ) * e₂) *
        φ (((-leg lam c : ℤ) : ℝ) * e₁ + ((arm lam c + 1 : ℤ) : ℝ) * e₂) := by
    refine Finset.prod_congr rfl fun c _ => ?_
    congr 2 <;> push_cast <;> ring
  rw [h1, h]
  congr 1
  · refine Finset.prod_congr rfl fun c _ => ?_
    unfold taut
    congr 2 <;> push_cast <;> ring
  · refine Finset.prod_congr rfl fun b _ => Finset.prod_congr rfl fun c _ => ?_
    unfold G taut
    congr 1 <;> congr 2 <;> push_cast <;> ring

include hφ in
theorem tangent_ne (lam : YoungDiagram) : tangentClass φ e₁ e₂ lam ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => mul_ne_zero (hφ _) (hφ _)

include hφ in
theorem tangent_add {lam mu : YoungDiagram} {c : ℕ × ℕ} (h : AddsBox lam mu c) :
    tangentClass φ e₁ e₂ mu = (φ (taut e₁ e₂ c) * φ (e₁ + e₂ - taut e₁ e₂ c) * G φ e₁ e₂ 0 *
      ∏ b ∈ lam.cells, G φ e₁ e₂ (taut e₁ e₂ b - taut e₁ e₂ c) * G φ e₁ e₂ (taut e₁ e₂ c - taut e₁ e₂ b)) *
        tangentClass φ e₁ e₂ lam := by
  rw [tangent_eq φ hφ, tangent_eq φ hφ, h.2, Finset.prod_insert h.1, Finset.prod_insert h.1, Finset.prod_insert h.1]
  have h1 : ∏ b ∈ lam.cells, ∏ c' ∈ insert c lam.cells, G φ e₁ e₂ (taut e₁ e₂ b - taut e₁ e₂ c') =
      (∏ b ∈ lam.cells, G φ e₁ e₂ (taut e₁ e₂ b - taut e₁ e₂ c)) *
        ∏ b ∈ lam.cells, ∏ c' ∈ lam.cells, G φ e₁ e₂ (taut e₁ e₂ b - taut e₁ e₂ c') := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun b _ => Finset.prod_insert h.1
  rw [h1, sub_self, Finset.prod_mul_distrib (f := fun b => G φ e₁ e₂ (taut e₁ e₂ b - taut e₁ e₂ c))]
  ring

end mult

theorem diag_single (w : YoungDiagram → ℝ) (lam : YoungDiagram) (r : ℝ) :
    diagonal w (Finsupp.single lam r) = Finsupp.single lam (w lam * r) := by
  simp [diagonal]

theorem diag_apply (w : YoungDiagram → ℝ) (v : Fock) (mu : YoungDiagram) : diagonal w v mu = w mu * v mu := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply, mul_add]
  | single a b =>
    rw [diag_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : a = mu
    · subst h; simp
    · simp [h]

theorem diag_comp (v w : YoungDiagram → ℝ) (h : ∀ lam, v lam * w lam = 1) : diagonal v ∘ₗ diagonal w = LinearMap.id := by
  apply LinearMap.ext
  intro f
  ext mu
  rw [LinearMap.comp_apply, diag_apply, diag_apply, ← mul_assoc, h, one_mul, LinearMap.id_apply]

theorem conj_apply (w : YoungDiagram → ℝ) (q : Fock →ₗ[ℝ] Fock) (lam mu : YoungDiagram) :
    (diagonal w ∘ₗ q ∘ₗ diagonal (fun lam => (w lam)⁻¹)) (Finsupp.single lam 1) mu =
      w mu * ((w lam)⁻¹ * q (Finsupp.single lam 1) mu) := by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, diag_apply, diag_single]
  have : Finsupp.single lam ((w lam)⁻¹ * 1) = (w lam)⁻¹ • Finsupp.single lam (1 : ℝ) := by
    rw [Finsupp.smul_single, smul_eq_mul]
  rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul]

theorem todd_ne (x : ℝ) : todd x ≠ 0 := by
  unfold todd
  by_cases h : x = 0
  · rw [if_pos h]; exact one_ne_zero
  · rw [if_neg h]
    apply div_ne_zero h
    rw [sub_ne_zero]
    intro h1
    have h2 := Real.exp_eq_one_iff (-x) |>.1 h1.symm
    exact h (neg_eq_zero.1 h2)

end Aux267043

open Aux267043 in
theorem OMA.solution : type_of% @OMA.S_mo_267043.main := by
  refine ⟨?_, todd_ne⟩
  intro φ hφ e₁ e₂
  have hne := tangent_ne φ hφ e₁ e₂
  refine ⟨tangent_eq φ hφ e₁ e₂, ⟨diag_comp _ _ fun lam => mul_inv_cancel₀ (hne lam),
    diag_comp _ _ fun lam => inv_mul_cancel₀ (hne lam)⟩, ?_⟩
  intro q hq lam mu
  constructor
  · intro c hc
    rw [conj_apply, tangent_add φ hφ e₁ e₂ hc]
    have := hne lam
    field_simp
  · intro hno
    rw [conj_apply]
    have : q (Finsupp.single lam 1) mu = 0 := by
      by_contra h
      obtain ⟨c, hc⟩ := hq lam mu h
      exact hno c hc
    rw [this, mul_zero, mul_zero]
