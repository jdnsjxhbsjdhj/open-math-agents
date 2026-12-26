import OMAReductions.R_oeis_a083139_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a083139.R1.H2.R1.H2.R1 at B = 10; witness L = 11, p = 10002520001. -/

namespace OMA.R_oeis_a083139_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a083139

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


def H1 : Prop := ∀ B : ℕ, 8 < B → B ≤ 10 → ∃ L > B, Odd L ∧ ∃ p : ℕ, p.Prime ∧ palindrome p ∧ (Nat.digits 10 p).length = L ∧ L ∣ p - 1

def H2 : Prop := ∀ B : ℕ, 10 < B → ∃ L > B, Odd L ∧ ∃ p : ℕ, p.Prime ∧ palindrome p ∧ (Nat.digits 10 p).length = L ∧ L ∣ p - 1

theorem H1_holds : H1 := by
  intro B hlo hhi
  exact ⟨11, by omega, ⟨5, by norm_num⟩, 10002520001, (lucas_prime 10002520001 3 [2, 2, 2, 2, 2, 2, 5, 5, 5, 5, 11, 127, 179] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by set_option maxRecDepth 100000 in decide)), by unfold palindrome; decide, by decide, by norm_num⟩

theorem main : H1 → H2 → OMA.R_oeis_a083139_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 B hlo
  by_cases hle : B ≤ 10
  · exact h1 B hlo hle
  · exact h2 B (by omega)

end OMA.R_oeis_a083139_R1_H2_R1_H2_R1_H2_R1
