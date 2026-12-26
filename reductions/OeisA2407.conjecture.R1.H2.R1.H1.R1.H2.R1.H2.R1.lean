import OMAReductions.R_OeisA2407_conjecture_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of OeisA2407.conjecture.R1.H2.R1.H1.R1.H2.R1 at M = 1011; witness B = 1012, k = 1012, 3*k*(k+1)+1 = 3075469 = 643 * 4783. -/

namespace OMA.R_OeisA2407_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1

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

def H1 : Prop := ∀ M : ℕ, 1010 < M → M ≤ 1011 → ∃ B > M, ((Finset.Ico B (2 * B)).filter fun k => (3 * k * (k + 1) + 1).Prime ∨ ((3 * k * (k + 1) + 1) / (3 * k * (k + 1) + 1).minFac).Prime).Nonempty

def H2 : Prop := ∀ M : ℕ, 1011 < M → ∃ B > M, ((Finset.Ico B (2 * B)).filter fun k => (3 * k * (k + 1) + 1).Prime ∨ ((3 * k * (k + 1) + 1) / (3 * k * (k + 1) + 1).minFac).Prime).Nonempty

theorem H1_holds : H1 := by
  intro M hlo hhi
  refine ⟨1012, by omega, ⟨1012, Finset.mem_filter.mpr ⟨by simp, Or.inr ?_⟩⟩⟩
  have hval : (3 * 1012 * (1012 + 1) + 1 : ℕ) = 3075469 := by norm_num
  rw [hval]
  have hmf : (3075469 : ℕ).minFac = 643 := by
    have hp : Nat.Prime 643 := by norm_num
    have hd : 643 ∣ 3075469 := ⟨4783, by norm_num⟩
    have hle : (3075469 : ℕ).minFac ≤ 643 := Nat.minFac_le_of_dvd (by norm_num) hd
    have hpr : Nat.Prime (3075469 : ℕ).minFac := Nat.minFac_prime (by norm_num)
    have h2 : 2 ≤ (3075469 : ℕ).minFac := hpr.two_le
    have hdvd : (3075469 : ℕ).minFac ∣ 3075469 := Nat.minFac_dvd _
    interval_cases h : (3075469 : ℕ).minFac <;> first | rfl | (exfalso; revert hdvd; decide) | omega
  rw [hmf]
  norm_num

theorem main : H1 → H2 → OMA.R_OeisA2407_conjecture_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 M hlo
  by_cases hle : M ≤ 1011
  · exact h1 M hlo hle
  · exact h2 M (by omega)

end OMA.R_OeisA2407_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1
