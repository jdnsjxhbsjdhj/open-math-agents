import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @TurtlesMaster1

namespace OMA.Sol_mo_198749_R1_H2_R1_H3_R1_H3_R1_H1

private lemma perm_pow_apply {n : ℕ} (g : Equiv.Perm (Fin n)) (f : Fin n → Fin n)
    (hf : ∀ x, g x = f x) : ∀ (k : ℕ) (x : Fin n), (g ^ k) x = f^[k] x
  | 0, x => by simp
  | k + 1, x => by
    rw [pow_succ, Equiv.Perm.mul_apply, perm_pow_apply g f hf k (g x), hf x,
      Function.iterate_succ_apply]

end OMA.Sol_mo_198749_R1_H2_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro n fa fb hfa2 hfb3 hfab7 hcomm10
  let a : Equiv.Perm (Fin n) :=
    { toFun := fa
      invFun := fa
      left_inv := hfa2
      right_inv := hfa2 }
  let b : Equiv.Perm (Fin n) :=
    { toFun := fb
      invFun := fun y => fb (fb y)
      left_inv := hfb3
      right_inv := hfb3 }
  have ha : ∀ i : Fin n, a i = fa i := fun _ => rfl
  have hb : ∀ i : Fin n, b i = fb i := fun _ => rfl
  have hbinv : ∀ i : Fin n, b⁻¹ i = fb (fb i) := by
    intro i
    apply b.injective
    have h1 : b (b⁻¹ i) = i := by
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    rw [h1, hb, hfb3]
  have ha2 : a ^ 2 = 1 := Equiv.ext fun i => by
    rw [OMA.Sol_mo_198749_R1_H2_R1_H3_R1_H3_R1_H1.perm_pow_apply a fa ha 2 i,
      Equiv.Perm.one_apply]
    exact hfa2 i
  have hb3 : b ^ 3 = 1 := Equiv.ext fun i => by
    rw [OMA.Sol_mo_198749_R1_H2_R1_H3_R1_H3_R1_H1.perm_pow_apply b fb hb 3 i,
      Equiv.Perm.one_apply]
    exact hfb3 i
  have hab : ∀ i : Fin n, (a * b) i = fa (fb i) := by
    intro i
    rw [Equiv.Perm.mul_apply, hb, ha]
  have hab7 : (a * b) ^ 7 = 1 := Equiv.ext fun i => by
    rw [OMA.Sol_mo_198749_R1_H2_R1_H3_R1_H3_R1_H1.perm_pow_apply
      (a * b) (fun y => fa (fb y)) hab 7 i, Equiv.Perm.one_apply]
    exact hfab7 i
  have hcomm_apply : ∀ i : Fin n, (a * b⁻¹ * a * b) i = fa (fb (fb (fa (fb i)))) := by
    intro i
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    simp only [ha, hb, hbinv]
  have hcomm : (a * b⁻¹ * a * b) ^ 10 = 1 := Equiv.ext fun i => by
    rw [OMA.Sol_mo_198749_R1_H2_R1_H3_R1_H3_R1_H1.perm_pow_apply
      (a * b⁻¹ * a * b) (fun y => fa (fb (fb (fa (fb y))))) hcomm_apply 10 i,
      Equiv.Perm.one_apply]
    exact hcomm10 i
  exact ⟨a, b, ha, hb, ha2, hb3, hab7, hcomm⟩
