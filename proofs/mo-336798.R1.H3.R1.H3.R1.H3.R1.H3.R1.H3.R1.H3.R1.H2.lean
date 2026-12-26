import OMAReductions.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

lemma tetrahedron_star_triangle
    {n : ℕ} (m : ℤ) (H : Fin n → Fin n → ℤ)
    (hm : m ≠ 0)
    (hn : (n : ℤ) = 16 * m ^ 2)
    (hpm : ∀ x y : Fin n, H x y = 1 ∨ H x y = -1)
    (hdiag : ∀ x : Fin n, H x x = 1)
    (hsym : ∀ x y : Fin n, H x y = H y x)
    (horth : ∀ x y : Fin n, x ≠ y → ∑ v : Fin n, H x v * H y v = 0)
    (htet : (n : ℤ) ^ 4 ≤ 4 * m *
      ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, ∑ v : Fin n,
        H x y * H y z * H z x * H x v * H y v * H z v)
    (hasym : ∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, H (σ x) (σ y) = H x y) → ∀ x : Fin n, σ x = x) :
    m ≠ 0 ∧
    (n : ℤ) = 16 * m ^ 2 ∧
    (∀ x y : Fin n, H x y = 1 ∨ H x y = -1) ∧
    (∀ x : Fin n, H x x = 1) ∧
    (∀ x y : Fin n, H x y = H y x) ∧
    (∀ x y z : Fin n,
      ∑ v : Fin n, H x v * H y v * H z v = 4 * m * H x y * H y z * H z x) ∧
    (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, H (σ x) (σ y) = H x y) → ∀ x : Fin n, σ x = x) := by
  have hsq : ∀ x y : Fin n, H x y * H x y = 1 := by
    intro x y
    rcases hpm x y with h | h <;> simp [h]
  have hH2 : ∀ v w : Fin n, ∑ x : Fin n, H x v * H x w = if v = w then (n : ℤ) else 0 := by
    intro v w
    by_cases hvw : v = w
    · subst hvw
      simp [hsq]
    · rw [if_neg hvw]
      have hrew : ∀ x : Fin n, H x v * H x w = H v x * H w x := by
        intro x
        rw [hsym x v, hsym x w]
      simp_rw [hrew]
      exact horth v w hvw
  let f : Fin n → Fin n → Fin n → ℤ := fun x y z => ∑ v : Fin n, H x v * H y v * H z v
  let g : Fin n → Fin n → Fin n → ℤ := fun x y z => 4 * m * H x y * H y z * H z x
  have hT1 : ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, (f x y z) ^ 2 = (n : ℤ) ^ 4 := by
    have hinner : ∀ x y z : Fin n,
        (f x y z) ^ 2 =
          ∑ v : Fin n, ∑ w : Fin n,
            (H x v * H x w) * (H y v * H y w) * (H z v * H z w) := by
      intro x y z
      dsimp only [f]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => by ring
    simp_rw [hinner]
    have hswap1 :
        ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, ∑ v : Fin n, ∑ w : Fin n,
            (H x v * H x w) * (H y v * H y w) * (H z v * H z w) =
          ∑ v : Fin n, ∑ w : Fin n,
            (∑ x : Fin n, H x v * H x w) *
            (∑ y : Fin n, H y v * H y w) *
            (∑ z : Fin n, H z v * H z w) := by
      trans ∑ x : Fin n, ∑ y : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
          (H x v * H x w) * (H y v * H y w) * (H z v * H z w)
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_comm
      trans ∑ x : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ y : Fin n, ∑ z : Fin n,
          (H x v * H x w) * (H y v * H y w) * (H z v * H z w)
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_comm
      trans ∑ v : Fin n, ∑ w : Fin n, ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
          (H x v * H x w) * (H y v * H y w) * (H z v * H z w)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_comm
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hswap1]
    simp_rw [hH2]
    have hdiag_term : ∀ v : Fin n,
        ∑ w : Fin n,
          (if v = w then (n : ℤ) else 0) *
          (if v = w then (n : ℤ) else 0) *
          (if v = w then (n : ℤ) else 0) = (n : ℤ) ^ 3 := by
      intro v
      have : ∀ w : Fin n,
          (if v = w then (n : ℤ) else 0) *
          (if v = w then (n : ℤ) else 0) *
          (if v = w then (n : ℤ) else 0) =
          if v = w then (n : ℤ) ^ 3 else 0 := by
        intro w
        split_ifs <;> ring
      simp_rw [this]
      simp
    simp_rw [hdiag_term]
    simp [Finset.sum_const]
    ring
  have hT2 : ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, (g x y z) ^ 2 = (n : ℤ) ^ 4 := by
    have hgsq : ∀ x y z : Fin n, (g x y z) ^ 2 = (n : ℤ) := by
      intro x y z
      dsimp only [g]
      calc (4 * m * H x y * H y z * H z x) ^ 2
          = 16 * m ^ 2 * (H x y * H x y) * (H y z * H y z) * (H z x * H z x) := by ring
        _ = 16 * m ^ 2 := by rw [hsq x y, hsq y z, hsq z x]; ring
        _ = (n : ℤ) := hn.symm
    simp_rw [hgsq]
    simp [Finset.sum_const]
    ring
  have hT3 : ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, 2 * f x y z * g x y z =
      8 * m * ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, ∑ v : Fin n,
        H x y * H y z * H z x * H x v * H y v * H z v := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun z _ => ?_
    dsimp only [f, g]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => by ring
  have hsos_eq :
      ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, (f x y z - g x y z) ^ 2 =
        2 * (n : ℤ) ^ 4 - 8 * m *
          ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, ∑ v : Fin n,
            H x y * H y z * H z x * H x v * H y v * H z v := by
    have hexp : ∀ x y z : Fin n,
        (f x y z - g x y z) ^ 2 = (f x y z) ^ 2 - 2 * f x y z * g x y z + (g x y z) ^ 2 := by
      intro x y z; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hT1, hT2, hT3]
    ring
  have hsos_zero : ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, (f x y z - g x y z) ^ 2 = 0 := by
    have hnonneg : 0 ≤ ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, (f x y z - g x y z) ^ 2 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        Finset.sum_nonneg fun z _ => sq_nonneg _
    linarith
  have hst : ∀ x y z : Fin n, f x y z = g x y z := by
    intro x y z
    have hx : ∑ y' : Fin n, ∑ z' : Fin n, (f x y' z' - g x y' z') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x' _ =>
        Finset.sum_nonneg fun y' _ => Finset.sum_nonneg fun z' _ => sq_nonneg _).mp
        hsos_zero x (Finset.mem_univ x)
    have hxy : ∑ z' : Fin n, (f x y z' - g x y z') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y' _ =>
        Finset.sum_nonneg fun z' _ => sq_nonneg _).mp hx y (Finset.mem_univ y)
    have hxyz : (f x y z - g x y z) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun z' _ => sq_nonneg _).mp hxy z (Finset.mem_univ z)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hxyz)
  exact ⟨hm, hn, hpm, hdiag, hsym, hst, hasym⟩

end OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro n m H hm hn hpm hdiag hsym horth htet hasym
  exact OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.tetrahedron_star_triangle
    m H hm hn hpm hdiag hsym horth htet hasym
