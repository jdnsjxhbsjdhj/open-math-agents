import OMAStatements.S_mo_427982
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_427982.main := by
  intro ℓ hℓ
  have hfermat : ∀ n : ℕ, (n : ZMod ℓ) ≠ 0 → (n : ZMod ℓ) ^ (ℓ - 1) = 1 :=
    fun n hn ↦ ZMod.pow_card_sub_one_eq_one hn
  refine ⟨hfermat, ?_, ?_⟩
  · intro a j n hn
    rw [pow_add, hfermat n hn, mul_one]
  · intro k hk
    have hprime : 2 ≤ ℓ := hℓ.out.two_le
    refine ⟨2 + (k - 2) % (ℓ - 1), by omega, ?_, ?_⟩
    · have hlt : (k - 2) % (ℓ - 1) < ℓ - 1 := Nat.mod_lt _ (by omega)
      omega
    · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1
      omega
