import OMAReductions.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

private def boolSign (b : Bool) : ℤ :=
  if b then -1 else 1

private lemma boolSign_xor (a b : Bool) :
    boolSign (Bool.xor a b) = boolSign a * boolSign b := by
  cases a <;> cases b <;> rfl

private lemma boolSign_injective {a b : Bool} (h : boolSign a = boolSign b) : a = b := by
  cases a <;> cases b <;> simp [boolSign] at h ⊢

private lemma boolSign_sq (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> rfl

private lemma sum_boolSign {n : ℕ} (f : Fin n → Bool) :
    (∑ v : Fin n, boolSign (f v)) =
      (n : ℤ) - 2 * ((Finset.univ.filter fun v : Fin n => f v = true).card : ℤ) := by
  have hterm : ∀ v : Fin n,
      boolSign (f v) = (1 : ℤ) - 2 * (if f v = true then (1 : ℤ) else 0) := by
    intro v
    cases h : f v <;> simp [boolSign]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole]

end OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

open OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2 in
theorem OMA.solution : OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro n m A hm hn hdiag hsym hpair htri hasym
  let H : Fin n → Fin n → ℤ := fun x y => boolSign (A x y)
  have hpm : ∀ x y : Fin n, H x y = 1 ∨ H x y = -1 := by
    intro x y
    dsimp [H, boolSign]
    cases A x y
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hHdiag : ∀ x : Fin n, H x x = 1 := by
    intro x
    simp [H, boolSign, hdiag x]
  have hHsym : ∀ x y : Fin n, H x y = H y x := by
    intro x y
    simp [H, hsym x y]
  have hHorth : ∀ x y : Fin n, x ≠ y → ∑ v : Fin n, H x v * H y v = 0 := by
    intro x y hxy
    have hfun : (fun v : Fin n => H x v * H y v) =
        (fun v : Fin n => boolSign (Bool.xor (A x v) (A y v))) := by
      funext v
      simp [H, boolSign_xor, mul_assoc]
    rw [hfun, sum_boolSign, hpair x y hxy, hn]
    ring
  have htriple : ∀ x y z : Fin n,
      (∑ v : Fin n, H x y * H y z * H z x * H x v * H y v * H z v) = 4 * m := by
    intro x y z
    have hinner : ∑ v : Fin n, H x v * H y v * H z v = 4 * m * (H x y * H y z * H z x) := by
      have hfun : (fun v : Fin n => H x v * H y v * H z v) =
          (fun v : Fin n => boolSign (Bool.xor (Bool.xor (A x v) (A y v)) (A z v))) := by
        funext v
        simp [H, boolSign_xor, mul_assoc]
      rw [hfun, sum_boolSign, htri x y z]
      have htri_prod : H x y * H y z * H z x =
          boolSign (Bool.xor (Bool.xor (A x y) (A y z)) (A z x)) := by
        simp [H, boolSign_xor, mul_assoc]
      rw [htri_prod, hn]
      cases Bool.xor (Bool.xor (A x y) (A y z)) (A z x) <;> simp [boolSign] <;> ring
    calc
      (∑ v : Fin n, H x y * H y z * H z x * H x v * H y v * H z v)
        = ∑ v : Fin n, (H x y * H y z * H z x) * (H x v * H y v * H z v) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            ring
      _ = (H x y * H y z * H z x) * (∑ v : Fin n, H x v * H y v * H z v) := by
            rw [← Finset.mul_sum]
      _ = (H x y * H y z * H z x) * (4 * m * (H x y * H y z * H z x)) := by
            rw [hinner]
      _ = 4 * m * ((H x y * H x y) * (H y z * H y z) * (H z x * H z x)) := by
            ring
      _ = 4 * m := by
            simp [H, boolSign_sq]
  have htet : (n : ℤ) ^ 4 ≤ 4 * m *
      ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, ∑ v : Fin n,
        H x y * H y z * H z x * H x v * H y v * H z v := by
    simp_rw [htriple]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have heq : (n : ℤ) ^ 4 = 4 * m * ((n : ℤ) * ((n : ℤ) * ((n : ℤ) * (4 * m)))) := by
      calc
        (n : ℤ) ^ 4 = (n : ℤ) * (n : ℤ) ^ 3 := by ring
        _ = (16 * m ^ 2) * (n : ℤ) ^ 3 := by rw [hn]
        _ = 4 * m * ((n : ℤ) * ((n : ℤ) * ((n : ℤ) * (4 * m)))) := by ring
    exact le_of_eq heq
  have hHasym : ∀ σ : Equiv.Perm (Fin n),
      (∀ x y : Fin n, H (σ x) (σ y) = H x y) → ∀ x : Fin n, σ x = x := by
    intro σ hσ
    exact hasym σ fun x y => boolSign_injective (hσ x y)
  exact ⟨H, hm, hn, hpm, hHdiag, hHsym, hHorth, htet, hHasym⟩
