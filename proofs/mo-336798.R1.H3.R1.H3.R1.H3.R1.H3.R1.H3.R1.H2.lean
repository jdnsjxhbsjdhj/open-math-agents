import OMAReductions.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

end OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro n m H hm hn hpm hdiag hsym hst hasym
  have hsq : ∀ x y : Fin n, H x y * H x y = 1 := by
    intro x y
    rcases hpm x y with h | h <;> rw [h] <;> norm_num
  have hrow : ∀ x : Fin n, ∑ v : Fin n, H x v = 4 * m := by
    intro x
    have h := hst x x x
    rw [hdiag x] at h
    have h1 : ∑ v : Fin n, H x v * H x v * H x v = ∑ v : Fin n, H x v := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hsq x v, one_mul]
    rw [h1] at h
    linarith
  let S : Fin n → Fin n → ℤ := fun x y => ∑ v : Fin n, H x v * H y v
  have hSdiag : ∀ x : Fin n, S x x = (n : ℤ) := by
    intro x
    dsimp [S]
    calc
      ∑ v : Fin n, H x v * H x v = ∑ _v : Fin n, (1 : ℤ) :=
        Finset.sum_congr rfl fun v _ => hsq x v
      _ = (n : ℤ) := by simp
  have hH2u : ∀ x a b : Fin n,
      ∑ v : Fin n, S x v * H a v * H b v = (n : ℤ) * H a x * H b x := by
    intro x a b
    calc
      ∑ v : Fin n, S x v * H a v * H b v
          = ∑ v : Fin n, ∑ u : Fin n, H x u * H v u * H a v * H b v := by
            refine Finset.sum_congr rfl fun v _ => ?_
            dsimp [S]
            rw [Finset.sum_mul, Finset.sum_mul]
      _ = ∑ u : Fin n, ∑ v : Fin n, H x u * (H u v * H a v * H b v) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            rw [hsym v u]
            ring
      _ = ∑ u : Fin n, H x u * (4 * m * H u a * H a b * H b u) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.mul_sum, hst u a b]
      _ = 4 * m * H a b * ∑ u : Fin n, H x u * H a u * H b u := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [hsym u a, hsym b u]
            ring
      _ = 4 * m * H a b * (4 * m * H x a * H a b * H b x) := by
            rw [hst x a b]
      _ = 16 * m ^ 2 * (H a b * H a b) * H a x * H b x := by
            rw [hsym x a]
            ring
      _ = (n : ℤ) * H a x * H b x := by
            rw [hsq a b, ← hn]
            ring
  have hH3 : ∀ x a : Fin n, ∑ v : Fin n, S x v * H a v = (n : ℤ) * H a x := by
    intro x a
    have hsum : ∑ b : Fin n, ∑ v : Fin n, S x v * H a v * H b v =
        ∑ b : Fin n, (n : ℤ) * H a x * H b x :=
      Finset.sum_congr rfl fun b _ => hH2u x a b
    have hlhs : ∑ b : Fin n, ∑ v : Fin n, S x v * H a v * H b v =
        (4 * m) * ∑ v : Fin n, S x v * H a v := by
      calc
        ∑ b : Fin n, ∑ v : Fin n, S x v * H a v * H b v
            = ∑ v : Fin n, ∑ b : Fin n, S x v * H a v * H v b := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun b _ => ?_
              rw [hsym b v]
        _ = ∑ v : Fin n, S x v * H a v * ∑ b : Fin n, H v b := by
              refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ v : Fin n, S x v * H a v * (4 * m) := by
              refine Finset.sum_congr rfl fun v _ => by rw [hrow v]
        _ = (4 * m) * ∑ v : Fin n, S x v * H a v := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => by ring
    have hrhs : ∑ b : Fin n, (n : ℤ) * H a x * H b x = (4 * m) * ((n : ℤ) * H a x) := by
      calc
        ∑ b : Fin n, (n : ℤ) * H a x * H b x
            = (n : ℤ) * H a x * ∑ b : Fin n, H x b := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => by rw [hsym b x]
        _ = (n : ℤ) * H a x * (4 * m) := by rw [hrow x]
        _ = (4 * m) * ((n : ℤ) * H a x) := by ring
    rw [hlhs, hrhs] at hsum
    have h4m : (4 : ℤ) * m ≠ 0 := mul_ne_zero (by norm_num) hm
    exact mul_left_cancel₀ h4m hsum
  have hSsq : ∀ x : Fin n, ∑ y : Fin n, S x y * S x y = (n : ℤ) * (n : ℤ) := by
    intro x
    calc
      ∑ y : Fin n, S x y * S x y
          = ∑ y : Fin n, ∑ v : Fin n, S x y * (H x v * H y v) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            dsimp [S]
            rw [Finset.mul_sum]
      _ = ∑ v : Fin n, H x v * ∑ y : Fin n, S x y * H v y := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [hsym y v]
            ring
      _ = ∑ v : Fin n, H x v * ((n : ℤ) * H v x) := by
            refine Finset.sum_congr rfl fun v _ => by rw [hH3 x v]
      _ = (n : ℤ) * ∑ v : Fin n, H x v * H x v := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => by rw [hsym v x]; ring
      _ = (n : ℤ) * (n : ℤ) := by
            have h1 : ∑ v : Fin n, H x v * H x v = (n : ℤ) := hSdiag x
            rw [h1]
  have horth : ∀ x y : Fin n, x ≠ y → ∑ v : Fin n, H x v * H y v = 0 := by
    intro x y hxy
    have hsplit : S x x * S x x + ∑ z ∈ Finset.univ.erase x, S x z * S x z =
        (n : ℤ) * (n : ℤ) := by
      have h1 : S x x * S x x + ∑ z ∈ Finset.univ.erase x, S x z * S x z =
          ∑ z : Fin n, S x z * S x z :=
        Finset.add_sum_erase Finset.univ (fun z => S x z * S x z) (Finset.mem_univ x)
      exact h1.trans (hSsq x)
    rw [hSdiag x] at hsplit
    have herase : ∑ z ∈ Finset.univ.erase x, S x z * S x z = 0 := by linarith
    have hnonneg : ∀ z ∈ Finset.univ.erase x, (0 : ℤ) ≤ S x z * S x z := fun z _ =>
      mul_self_nonneg (S x z)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp herase y
      (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩)
    exact mul_self_eq_zero.mp hzero
  have hadj : ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z →
      H x y = -1 → H y z = -1 →
      ∑ v : Fin n, H x v * H y v * H z v = 4 * m * H x z := by
    intro x y z _ _ _ hxy hyz
    rw [hst x y z, hxy, hyz, hsym z x]
    ring
  exact ⟨hm, hn, hpm, hdiag, hsym, hrow, horth, hadj, hasym⟩
