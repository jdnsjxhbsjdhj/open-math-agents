import OMAStatements.S_mo_403634
import Mathlib

open OMA.S_mo_403634

theorem OMA.solution : type_of% @OMA.S_mo_403634.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Left group action of Sp(1) x Sp(1) on H = R^4
    intro p1 q1 p2 q2 x
    unfold spin4Act
    refine ⟨by simp, ?_⟩
    rw [star_mul]
    simp only [mul_assoc]
  · -- (2) Orthogonality (preserves normSq)
    intro p q x hp hq
    unfold spin4Act
    rw [map_mul, map_mul, Quaternion.normSq_star, hp, hq, one_mul, mul_one]
  · -- (3) Exact kernel {(1, 1), (-1, -1)}
    intro p q hp hq
    constructor
    · intro hact
      have h1 : p * star q = 1 := by
        have := hact 1
        unfold spin4Act at this
        simpa using this
      have hpq : p = q := by
        have hqinv : star q * q = 1 := by
          have := Quaternion.self_mul_star (star q)
          rw [star_star, Quaternion.normSq_star, hq] at this
          simpa using this
        calc p = p * 1 := (mul_one p).symm
          _ = p * (star q * q) := by rw [hqinv]
          _ = (p * star q) * q := (mul_assoc _ _ _).symm
          _ = q := by rw [h1, one_mul]
      subst hpq
      have hcomm : ∀ x : Quaternion ℝ, p * x = x * p := by
        intro x
        have hx := hact x
        unfold spin4Act at hx
        have hqp : star p * p = 1 := by
          have := Quaternion.self_mul_star (star p)
          rw [star_star, Quaternion.normSq_star, hp] at this
          simpa using this
        calc p * x = (p * x * star p) * p := by rw [mul_assoc, hqp, mul_one]
          _ = x * p := by rw [hx]
      rcases p with ⟨r, i, j, k⟩
      have hci : i = 0 := by
        have h := hcomm ⟨0, 0, 1, 0⟩
        change (⟨r, i, j, k⟩ : QuaternionAlgebra ℝ (-1) 0 (-1)) * ⟨0, 0, 1, 0⟩ =
          ⟨0, 0, 1, 0⟩ * ⟨r, i, j, k⟩ at h
        have hk := congrArg QuaternionAlgebra.imK h
        simp at hk
        linarith
      have hcj : j = 0 := by
        have h := hcomm ⟨0, 1, 0, 0⟩
        change (⟨r, i, j, k⟩ : QuaternionAlgebra ℝ (-1) 0 (-1)) * ⟨0, 1, 0, 0⟩ =
          ⟨0, 1, 0, 0⟩ * ⟨r, i, j, k⟩ at h
        have hk := congrArg QuaternionAlgebra.imK h
        simp at hk
        linarith
      have hck : k = 0 := by
        have h := hcomm ⟨0, 1, 0, 0⟩
        change (⟨r, i, j, k⟩ : QuaternionAlgebra ℝ (-1) 0 (-1)) * ⟨0, 1, 0, 0⟩ =
          ⟨0, 1, 0, 0⟩ * ⟨r, i, j, k⟩ at h
        have hj := congrArg QuaternionAlgebra.imJ h
        simp at hj
        linarith
      have hre_sq : r ^ 2 = 1 := by
        have hp0 := Quaternion.normSq_def' (⟨r, i, j, k⟩ : Quaternion ℝ)
        rw [show Quaternion.normSq (⟨r, i, j, k⟩ : Quaternion ℝ) = 1 from hp] at hp0
        change 1 = r ^ 2 + i ^ 2 + j ^ 2 + k ^ 2 at hp0
        rw [hci, hcj, hck] at hp0
        linarith
      rcases sq_eq_one_iff.mp hre_sq with hre | hre
      · left; exact ⟨by ext <;> simp [hre, hci, hcj, hck] <;> rfl,
          by ext <;> simp [hre, hci, hcj, hck] <;> rfl⟩
      · right; exact ⟨by ext <;> simp [hre, hci, hcj, hck] <;> rfl,
          by ext <;> simp [hre, hci, hcj, hck] <;> rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) x <;> simp [spin4Act]
  · -- (4) Lie-algebra dimensions for d = 4, 6, 8
    norm_num
