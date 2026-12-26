import OMAReductions.R_oeis_a176584_R1_H1_R1_H2_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a176584.R1 at B = 29.
  For every B ≤ 29, x = 30 satisfies B < x and 128 * 30^6 + 96 * 30^4 + 21 * 30^2 + 1 = 93389778901,
  which is prime (hence a prime power). The leftover is every B > 29.
-/

namespace OMA.R_oeis_a176584_R1_H1_R1_H2_R1_H2_R1

private lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1 : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma lucas_prime (p a : ℕ) (factors : List ℕ) (h1 : 1 < p) (hf : factors.prod = p - 1)
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
      v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true) : p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
  change v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p) ^ n := pow_bits p a n
  have hlt (n : ℕ) : v n < p := by
    cases hb : n.bits with
    | nil => dsimp only [v]; rw [hb]; exact h1
    | cons b bs =>
      dsimp only [v]; rw [hb, List.foldr_cons]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hv : v ((p - 1) / q) ≠ 1 := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rw [← hpow]
    intro heq
    have : Fact (1 < p) := ⟨h1⟩
    have := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one] at this
    exact hv this

def H1 : Prop := ∀ B : ℕ, 143 < B → B ≤ 155 → ∃ x : ℕ, B < x ∧ IsPrimePow (128 * x ^ 6 + 96 * x ^ 4 + 21 * x ^ 2 + 1)

def H2 : Prop := ∀ B : ℕ, 155 < B → ∃ x : ℕ, B < x ∧ IsPrimePow (128 * x ^ 6 + 96 * x ^ 4 + 21 * x ^ 2 + 1)

theorem H1_holds : H1 := by
  intro B hlo hhi
  refine ⟨156, by omega, ?_⟩
  have hval : 128 * 156 ^ 6 + 96 * 156 ^ 4 + 21 * 156 ^ 2 + 1 = 1844891984604241 := by norm_num
  rw [hval]
  exact ((lucas_prime 1844891984604241 28 [2, 2, 2, 2, 3, 3, 3, 5, 11, 13, 13, 97, 577, 8209] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by set_option maxRecDepth 100000 in decide))).isPrimePow

theorem main : H1 → H2 → OMA.R_oeis_a176584_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 B hlo
  by_cases hle : B ≤ 155
  · exact h1 B hlo hle
  · exact h2 B (by omega)

end OMA.R_oeis_a176584_R1_H1_R1_H2_R1_H2_R1
