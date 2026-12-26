import OMAStatements.S_mo_184261

namespace OMA.P_mo_184261

open OMA.S_mo_184261

private theorem part1 (p : Nat) : vDeg p 0 = 0 := by
  simp [vDeg]

private theorem pow_pos_of_pos (p n : Nat) (hp : 1 ≤ p) : 1 ≤ p ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul ih hp

private theorem part2 (p n : Nat) (hp : 1 ≤ p) :
    vDeg p (n + 1) = p * vDeg p n + 2 * (p - 1) := by
  have hpow : 1 ≤ p ^ n := pow_pos_of_pos p n hp
  have hsucc : p ^ (n + 1) = p * p ^ n := by
    rw [Nat.pow_succ, Nat.mul_comm]
  dsimp [vDeg]
  rw [hsucc]
  have hrhs : p * (2 * (p ^ n - 1)) = 2 * (p * (p ^ n - 1)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm p 2, Nat.mul_assoc]
  rw [hrhs, ← Nat.mul_add]
  congr 1
  have h1 : p * (p ^ n - 1) + p = p * p ^ n := by
    calc
      p * (p ^ n - 1) + p = p * (p ^ n - 1) + p * 1 := by simp
      _ = p * (p ^ n - 1 + 1) := by rw [← Nat.mul_add]
      _ = p * p ^ n := by rw [Nat.sub_add_cancel hpow]
  omega

private theorem pow_strict_mono (p m n : Nat) (hp : 2 ≤ p) (hmn : m < n) :
    p ^ m < p ^ n := by
  induction hmn with
  | refl =>
    rw [Nat.pow_succ]
    have hpos : 1 ≤ p ^ m := pow_pos_of_pos p m (by omega)
    have h2 : p ^ m * 2 ≤ p ^ m * p := Nat.mul_le_mul_left _ hp
    omega
  | @step k _ ih =>
    rw [Nat.pow_succ]
    have hpos : 1 ≤ p ^ k := pow_pos_of_pos p k (by omega)
    have h2 : p ^ k * 2 ≤ p ^ k * p := Nat.mul_le_mul_left _ hp
    omega

private theorem part3 (p m n : Nat) (hp : 2 ≤ p) (hmn : m < n) :
    vDeg p m < vDeg p n := by
  have hlt : p ^ m < p ^ n := pow_strict_mono p m n hp hmn
  have hpos : 1 ≤ p ^ m := pow_pos_of_pos p m (by omega)
  dsimp [vDeg]
  omega

private theorem part4 {Obj : Type} (C : HasCofiber Obj) {x y z : Obj}
    (f : C.Hom x y) (g : C.Hom y z) (h : C.comp g f = C.zero x z)
    (u : C.Hom (C.cofibObj f) z) (hu : C.comp u (C.cofibMap f) = g) :
    u = C.cofib_desc f g h := by
  exact C.cofib_uniq f u (C.cofib_desc f g h) (hu.trans (C.cofib_fac f g h).symm)

private theorem part5 {α β : Type} (zero : β) (f : α → β) (xs ys : List α)
    (h : KillsList zero f (xs ++ ys)) : KillsList zero f xs := by
  induction xs with
  | nil => trivial
  | cons x rest ih =>
    exact ⟨h.1, ih h.2⟩

end OMA.P_mo_184261

theorem OMA.solution : type_of% @OMA.S_mo_184261.main :=
  ⟨OMA.P_mo_184261.part1, OMA.P_mo_184261.part2, OMA.P_mo_184261.part3,
   OMA.P_mo_184261.part4, OMA.P_mo_184261.part5⟩
