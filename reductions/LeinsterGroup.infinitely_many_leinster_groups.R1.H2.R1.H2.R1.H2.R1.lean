import OMAReductions.R_LeinsterGroup_infinitely_many_leinster_groups_R1_H2_R1_H2_R1
import Mathlib

/-!
  Threshold split for H2 of LeinsterGroup.infinitely_many_leinster_groups.R1.H2.R1 at N = 30.
  For N ≤ 30, p = 31 is an odd prime with 2^31 - 1 = 2147483647 prime (certified by Lucas primality).
  The leftover is the same statement for N > 30.
-/

namespace OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R1_H2_R1_H2_R1_H2_R1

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
    haveI : Fact (1 < p) := ⟨h1⟩
    have := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one] at this
    exact hv this

def H1 : Prop := ∀ N : ℕ, 30 < N → N ≤ 60 → ∃ p : ℕ, N < p ∧ p.Prime ∧ Odd p ∧ (2 ^ p - 1).Prime

def H2 : Prop := ∀ N : ℕ, 60 < N → ∃ p : ℕ, N < p ∧ p.Prime ∧ Odd p ∧ (2 ^ p - 1).Prime

theorem H1_holds : H1 := by
  intro N hlo hhi
  refine ⟨61, by omega, by norm_num, ⟨30, by omega⟩, ?_⟩
  have hval : (2 ^ 61 - 1 : ℕ) = 2305843009213693951 := by norm_num
  rw [hval]
  exact (lucas_prime 2305843009213693951 37 [2, 3, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by set_option maxRecDepth 100000 in decide))

theorem main : H1 → H2 → OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 N hlo
  by_cases hle : N ≤ 60
  · exact h1 N hlo hle
  · exact h2 N (by omega)

end OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R1_H2_R1_H2_R1_H2_R1
