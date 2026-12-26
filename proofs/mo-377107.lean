import OMAStatements.S_mo_377107
import Mathlib.Data.Nat.Basic

open OMA.S_mo_377107

theorem OMA.solution : type_of% @OMA.S_mo_377107.main := by
  have val_inj {n : Nat} {a b : UnitMod n} (h : a.val = b.val) : a = b := by
    cases a
    cases b
    cases h
    rfl
  have comm (n : Nat) (a b : UnitMod n) : UnitMod.mul a b = UnitMod.mul b a :=
    val_inj (congrArg (· % n) (Nat.mul_comm a.val b.val))
  refine ⟨comm, ?_, ?_, ?_⟩
  · intro n a b c
    apply val_inj
    change ((a.val * b.val) % n * c.val) % n =
      (a.val * ((b.val * c.val) % n)) % n
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  · intro n hn a
    constructor
    · apply val_inj
      change (1 * a.val) % n = a.val
      rw [Nat.one_mul, Nat.mod_eq_of_lt a.lt]
    · apply val_inj
      change (a.val * 1) % n = a.val
      rw [Nat.mul_one, Nat.mod_eq_of_lt a.lt]
  · intro n G g φ hmul hinj x y
    apply hinj
    rw [hmul, hmul]
    exact comm n (φ x) (φ y)
