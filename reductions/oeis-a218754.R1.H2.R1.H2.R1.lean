import OMAReductions.R_oeis_a218754_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a218754.R1.H2.R1 at n = 3300 (cases in [3151, 3300]). -/

namespace OMA.R_oeis_a218754_R1_H2_R1_H2_R1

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

private theorem exists_3151 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3151 = p + OMA.S_oeis_a218754.c 3151 * q ∧ 2 * q ≤ 3151 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2789, 181, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9325709 3 [2, 2, 7, 71, 4691] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3152 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3152 = p + OMA.S_oeis_a218754.c 3152 * q ∧ 2 * q ≤ 3152 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2689, 463, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11180111 13 [2, 5, 1118011] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3153 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3153 = p + OMA.S_oeis_a218754.c 3153 * q ∧ 2 * q ≤ 3153 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2699, 227, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9174149 2 [2, 2, 23, 99719] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3154 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3154 = p + OMA.S_oeis_a218754.c 3154 * q ∧ 2 * q ≤ 3154 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3083, 71, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10166609 3 [2, 2, 2, 2, 635413] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3155 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3155 = p + OMA.S_oeis_a218754.c 3155 * q ∧ 2 * q ≤ 3155 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3121, 17, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9900101 2 [2, 2, 5, 5, 7, 14143] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3156 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3156 = p + OMA.S_oeis_a218754.c 3156 * q ∧ 2 * q ≤ 3156 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3137, 19, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10019939 2 [2, 5009969] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3157 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3157 = p + OMA.S_oeis_a218754.c 3157 * q ∧ 2 * q ≤ 3157 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3083, 37, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9848471 17 [2, 5, 984847] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3158 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3158 = p + OMA.S_oeis_a218754.c 3158 * q ∧ 2 * q ≤ 3158 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2917, 241, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10675961 3 [2, 2, 2, 5, 266899] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3159 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3159 = p + OMA.S_oeis_a218754.c 3159 * q ∧ 2 * q ≤ 3159 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3041, 59, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9789419 2 [2, 53, 92353] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3160 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3160 = p + OMA.S_oeis_a218754.c 3160 * q ∧ 2 * q ≤ 3160 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3119, 41, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10113479 19 [2, 5056739] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3161 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3161 = p + OMA.S_oeis_a218754.c 3161 * q ∧ 2 * q ≤ 3161 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2179, 491, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 8198789 2 [2, 2, 13, 157669] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3162 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3162 = p + OMA.S_oeis_a218754.c 3162 * q ∧ 2 * q ≤ 3162 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2939, 223, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10653641 3 [2, 2, 2, 5, 113, 2357] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3163 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3163 = p + OMA.S_oeis_a218754.c 3163 * q ∧ 2 * q ≤ 3163 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3137, 13, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9963281 3 [2, 2, 2, 2, 5, 124541] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3164 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3164 = p + OMA.S_oeis_a218754.c 3164 * q ∧ 2 * q ≤ 3164 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2953, 211, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10633979 2 [2, 113, 211, 223] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3165 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3165 = p + OMA.S_oeis_a218754.c 3165 * q ∧ 2 * q ≤ 3165 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3079, 43, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9879281 15 [2, 2, 2, 2, 5, 123491] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3166 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3166 = p + OMA.S_oeis_a218754.c 3166 * q ∧ 2 * q ≤ 3166 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2999, 167, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10524389 2 [2, 2, 7, 409, 919] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3167 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3167 = p + OMA.S_oeis_a218754.c 3167 * q ∧ 2 * q ≤ 3167 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2713, 227, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9259451 2 [2, 5, 5, 185189] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3168 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3168 = p + OMA.S_oeis_a218754.c 3168 * q ∧ 2 * q ≤ 3168 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3061, 107, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10363751 17 [2, 5, 5, 5, 5, 8291] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3169 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3169 = p + OMA.S_oeis_a218754.c 3169 * q ∧ 2 * q ≤ 3169 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2687, 241, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9220751 7 [2, 5, 5, 5, 7, 11, 479] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3170 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3170 = p + OMA.S_oeis_a218754.c 3170 * q ∧ 2 * q ≤ 3170 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3167, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10058401 7 [2, 2, 2, 2, 2, 3, 3, 5, 5, 11, 127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3171 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3171 = p + OMA.S_oeis_a218754.c 3171 * q ∧ 2 * q ≤ 3171 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3049, 61, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9858089 3 [2, 2, 2, 61, 20201] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3172 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3172 = p + OMA.S_oeis_a218754.c 3172 * q ∧ 2 * q ≤ 3172 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3119, 53, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10226891 6 [2, 5, 1022689] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3173 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3173 = p + OMA.S_oeis_a218754.c 3173 * q ∧ 2 * q ≤ 3173 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3167, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10058401 7 [2, 2, 2, 2, 2, 3, 3, 5, 5, 11, 127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3174 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3174 = p + OMA.S_oeis_a218754.c 3174 * q ∧ 2 * q ≤ 3174 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3061, 113, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10420169 3 [2, 2, 2, 11, 118411] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3175 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3175 = p + OMA.S_oeis_a218754.c 3175 * q ∧ 2 * q ≤ 3175 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3137, 19, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10019939 2 [2, 5009969] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3176 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3176 = p + OMA.S_oeis_a218754.c 3176 * q ∧ 2 * q ≤ 3176 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3049, 127, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10474199 7 [2, 7, 43, 127, 137] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3177 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3177 = p + OMA.S_oeis_a218754.c 3177 * q ∧ 2 * q ≤ 3177 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2851, 163, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9548909 2 [2, 2, 173, 13799] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3178 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3178 = p + OMA.S_oeis_a218754.c 3178 * q ∧ 2 * q ≤ 3178 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3137, 41, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10228301 2 [2, 2, 5, 5, 29, 3527] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3179 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3179 = p + OMA.S_oeis_a218754.c 3179 * q ∧ 2 * q ≤ 3179 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3121, 29, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10013009 3 [2, 2, 2, 2, 59, 10607] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3180 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3180 = p + OMA.S_oeis_a218754.c 3180 * q ∧ 2 * q ≤ 3180 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3169, 11, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10147259 2 [2, 11, 461239] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3181 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3181 = p + OMA.S_oeis_a218754.c 3181 * q ∧ 2 * q ≤ 3181 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3023, 79, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9861221 2 [2, 2, 5, 103, 4787] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3182 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3182 = p + OMA.S_oeis_a218754.c 3182 * q ∧ 2 * q ≤ 3182 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3079, 103, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10442261 2 [2, 2, 5, 522113] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3183 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3183 = p + OMA.S_oeis_a218754.c 3183 * q ∧ 2 * q ≤ 3183 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2957, 113, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9759041 3 [2, 2, 2, 2, 2, 2, 5, 30497] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3184 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3184 = p + OMA.S_oeis_a218754.c 3184 * q ∧ 2 * q ≤ 3184 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3181, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10147399 3 [2, 3, 37, 43, 1063] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3185 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3185 = p + OMA.S_oeis_a218754.c 3185 * q ∧ 2 * q ≤ 3185 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2971, 107, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9791981 2 [2, 2, 5, 11, 47, 947] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3186 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3186 = p + OMA.S_oeis_a218754.c 3186 * q ∧ 2 * q ≤ 3186 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3167, 19, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10210769 3 [2, 2, 2, 2, 53, 12041] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3187 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3187 = p + OMA.S_oeis_a218754.c 3187 * q ∧ 2 * q ≤ 3187 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3181, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10147399 3 [2, 3, 37, 43, 1063] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3188 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3188 = p + OMA.S_oeis_a218754.c 3188 * q ∧ 2 * q ≤ 3188 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3181, 7, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10185611 6 [2, 5, 907, 1123] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3189 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3189 = p + OMA.S_oeis_a218754.c 3189 * q ∧ 2 * q ≤ 3189 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2971, 109, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9810239 19 [2, 1039, 4721] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3190 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3190 = p + OMA.S_oeis_a218754.c 3190 * q ∧ 2 * q ≤ 3190 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3083, 107, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10505981 3 [2, 2, 5, 525299] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3191 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3191 = p + OMA.S_oeis_a218754.c 3191 * q ∧ 2 * q ≤ 3191 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3169, 11, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10147259 2 [2, 11, 461239] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3192 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3192 = p + OMA.S_oeis_a218754.c 3192 * q ∧ 2 * q ≤ 3192 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3169, 23, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10261751 11 [2, 5, 5, 5, 41047] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3193 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3193 = p + OMA.S_oeis_a218754.c 3193 * q ∧ 2 * q ≤ 3193 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2879, 157, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9669299 2 [2, 4834649] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3194 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3194 = p + OMA.S_oeis_a218754.c 3194 * q ∧ 2 * q ≤ 3194 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3121, 73, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10429469 2 [2, 2, 7, 372481] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3195 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3195 = p + OMA.S_oeis_a218754.c 3195 * q ∧ 2 * q ≤ 3195 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3181, 7, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10185611 6 [2, 5, 907, 1123] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3196 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3196 = p + OMA.S_oeis_a218754.c 3196 * q ∧ 2 * q ≤ 3196 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3167, 29, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10306259 2 [2, 5153129] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3197 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3197 = p + OMA.S_oeis_a218754.c 3197 * q ∧ 2 * q ≤ 3197 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2971, 113, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9846779 2 [2, 31, 241, 659] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3198 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3198 = p + OMA.S_oeis_a218754.c 3198 * q ∧ 2 * q ≤ 3198 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3191, 7, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10249541 2 [2, 2, 5, 7, 179, 409] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3199 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3199 = p + OMA.S_oeis_a218754.c 3199 * q ∧ 2 * q ≤ 3199 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2741, 229, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9448589 2 [2, 2, 2362147] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3200 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3200 = p + OMA.S_oeis_a218754.c 3200 * q ∧ 2 * q ≤ 3200 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3187, 13, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10281431 29 [2, 5, 17, 197, 307] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3201 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3201 = p + OMA.S_oeis_a218754.c 3201 * q ∧ 2 * q ≤ 3201 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3119, 41, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10113479 19 [2, 5056739] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3202 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3202 = p + OMA.S_oeis_a218754.c 3202 * q ∧ 2 * q ≤ 3202 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3119, 83, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10511681 3 [2, 2, 2, 2, 2, 2, 5, 107, 307] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3203 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3203 = p + OMA.S_oeis_a218754.c 3203 * q ∧ 2 * q ≤ 3203 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2689, 257, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9369989 2 [2, 2, 73, 32089] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3204 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3204 = p + OMA.S_oeis_a218754.c 3204 * q ∧ 2 * q ≤ 3204 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3041, 163, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10761299 2 [2, 5380649] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3205 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3205 = p + OMA.S_oeis_a218754.c 3205 * q ∧ 2 * q ≤ 3205 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3191, 7, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10249541 2 [2, 2, 5, 7, 179, 409] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3206 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3206 = p + OMA.S_oeis_a218754.c 3206 * q ∧ 2 * q ≤ 3206 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2857, 349, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11275529 3 [2, 2, 2, 11, 37, 3463] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3207 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3207 = p + OMA.S_oeis_a218754.c 3207 * q ∧ 2 * q ≤ 3207 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3203, 2, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10278431 7 [2, 5, 19, 47, 1151] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3208 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3208 = p + OMA.S_oeis_a218754.c 3208 * q ∧ 2 * q ≤ 3208 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3203, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10307279 11 [2, 5153639] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3209 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3209 = p + OMA.S_oeis_a218754.c 3209 * q ∧ 2 * q ≤ 3209 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2287, 461, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 8605811 2 [2, 5, 860581] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3210 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3210 = p + OMA.S_oeis_a218754.c 3210 * q ∧ 2 * q ≤ 3210 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3203, 7, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10326521 3 [2, 2, 2, 5, 53, 4871] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3211 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3211 = p + OMA.S_oeis_a218754.c 3211 * q ∧ 2 * q ≤ 3211 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2753, 229, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9522761 3 [2, 2, 2, 5, 13, 18313] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3212 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3212 = p + OMA.S_oeis_a218754.c 3212 * q ∧ 2 * q ≤ 3212 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3209, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10326571 13 [2, 3, 5, 107, 3217] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3213 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3213 = p + OMA.S_oeis_a218754.c 3213 * q ∧ 2 * q ≤ 3213 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3203, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10307279 11 [2, 5153639] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3214 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3214 = p + OMA.S_oeis_a218754.c 3214 * q ∧ 2 * q ≤ 3214 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3191, 23, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10403189 2 [2, 2, 853, 3049] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3215 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3215 = p + OMA.S_oeis_a218754.c 3215 * q ∧ 2 * q ≤ 3215 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3209, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10326571 13 [2, 3, 5, 107, 3217] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3216 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3216 = p + OMA.S_oeis_a218754.c 3216 * q ∧ 2 * q ≤ 3216 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3137, 79, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10590479 7 [2, 5295239] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3217 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3217 = p + OMA.S_oeis_a218754.c 3217 * q ∧ 2 * q ≤ 3217 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3203, 7, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10326521 3 [2, 2, 2, 5, 53, 4871] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3218 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3218 = p + OMA.S_oeis_a218754.c 3218 * q ∧ 2 * q ≤ 3218 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3187, 31, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10454321 3 [2, 2, 2, 2, 5, 17, 7687] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3219 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3219 = p + OMA.S_oeis_a218754.c 3219 * q ∧ 2 * q ≤ 3219 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3137, 41, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10228301 2 [2, 2, 5, 5, 29, 3527] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3220 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3220 = p + OMA.S_oeis_a218754.c 3220 * q ∧ 2 * q ≤ 3220 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3119, 101, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10683419 2 [2, 61, 67, 1307] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3221 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3221 = p + OMA.S_oeis_a218754.c 3221 * q ∧ 2 * q ≤ 3221 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3163, 29, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10280591 17 [2, 5, 73, 14083] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3222 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3222 = p + OMA.S_oeis_a218754.c 3222 * q ∧ 2 * q ≤ 3222 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3169, 53, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10549241 3 [2, 2, 2, 5, 13, 20287] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3223 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3223 = p + OMA.S_oeis_a218754.c 3223 * q ∧ 2 * q ≤ 3223 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3137, 43, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10247291 2 [2, 5, 1024729] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3224 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3224 = p + OMA.S_oeis_a218754.c 3224 * q ∧ 2 * q ≤ 3224 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3221, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10403839 3 [2, 3, 3, 179, 3229] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3225 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3225 = p + OMA.S_oeis_a218754.c 3225 * q ∧ 2 * q ≤ 3225 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3221, 2, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10394171 2 [2, 5, 499, 2083] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3226 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3226 = p + OMA.S_oeis_a218754.c 3226 * q ∧ 2 * q ≤ 3226 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3167, 59, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10593929 3 [2, 2, 2, 109, 12149] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3227 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3227 = p + OMA.S_oeis_a218754.c 3227 * q ∧ 2 * q ≤ 3227 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3221, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10403839 3 [2, 3, 3, 179, 3229] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3228 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3228 = p + OMA.S_oeis_a218754.c 3228 * q ∧ 2 * q ≤ 3228 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2861, 367, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11469971 2 [2, 5, 181, 6337] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3229 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3229 = p + OMA.S_oeis_a218754.c 3229 * q ∧ 2 * q ≤ 3229 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3011, 109, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10062599 7 [2, 7, 13, 13, 4253] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3230 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3230 = p + OMA.S_oeis_a218754.c 3230 * q ∧ 2 * q ≤ 3230 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3067, 163, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10932821 2 [2, 2, 5, 23, 23767] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3231 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3231 = p + OMA.S_oeis_a218754.c 3231 * q ∧ 2 * q ≤ 3231 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2693, 269, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9497861 2 [2, 2, 5, 239, 1987] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3232 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3232 = p + OMA.S_oeis_a218754.c 3232 * q ∧ 2 * q ≤ 3232 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3209, 23, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10519631 11 [2, 5, 11, 95633] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3233 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3233 = p + OMA.S_oeis_a218754.c 3233 * q ∧ 2 * q ≤ 3233 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3229, 2, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10445819 2 [2, 23, 43, 5281] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3234 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3234 = p + OMA.S_oeis_a218754.c 3234 * q ∧ 2 * q ≤ 3234 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3181, 53, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10627349 2 [2, 2, 53, 50129] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3235 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3235 = p + OMA.S_oeis_a218754.c 3235 * q ∧ 2 * q ≤ 3235 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2477, 379, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9095519 11 [2, 67, 103, 659] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3236 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3236 = p + OMA.S_oeis_a218754.c 3236 * q ∧ 2 * q ≤ 3236 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3229, 7, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10494299 2 [2, 397, 13217] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3237 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3237 = p + OMA.S_oeis_a218754.c 3237 * q ∧ 2 * q ≤ 3237 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3191, 23, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10403189 2 [2, 2, 853, 3049] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3238 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3238 = p + OMA.S_oeis_a218754.c 3238 * q ∧ 2 * q ≤ 3238 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3011, 227, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11168141 2 [2, 2, 5, 47, 109, 109] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3239 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3239 = p + OMA.S_oeis_a218754.c 3239 * q ∧ 2 * q ≤ 3239 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2617, 311, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9387071 7 [2, 5, 7, 11, 73, 167] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3240 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3240 = p + OMA.S_oeis_a218754.c 3240 * q ∧ 2 * q ≤ 3240 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3221, 19, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10558799 11 [2, 67, 78797] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3241 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3241 = p + OMA.S_oeis_a218754.c 3241 * q ∧ 2 * q ≤ 3241 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3119, 61, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10302659 2 [2, 353, 14593] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3242 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3242 = p + OMA.S_oeis_a218754.c 3242 * q ∧ 2 * q ≤ 3242 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3169, 73, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10741901 2 [2, 2, 5, 5, 13, 8263] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3243 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3243 = p + OMA.S_oeis_a218754.c 3243 * q ∧ 2 * q ≤ 3243 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3229, 7, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10494299 2 [2, 397, 13217] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3244 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3244 = p + OMA.S_oeis_a218754.c 3244 * q ∧ 2 * q ≤ 3244 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3221, 23, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10597619 2 [2, 23, 230383] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3245 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3245 = p + OMA.S_oeis_a218754.c 3245 * q ∧ 2 * q ≤ 3245 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2971, 137, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10066691 10 [2, 5, 257, 3917] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3246 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3246 = p + OMA.S_oeis_a218754.c 3246 * q ∧ 2 * q ≤ 3246 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3167, 79, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10786709 2 [2, 2, 2696677] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3247 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3247 = p + OMA.S_oeis_a218754.c 3247 * q ∧ 2 * q ≤ 3247 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3041, 103, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10197959 7 [2, 5098979] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3248 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3248 = p + OMA.S_oeis_a218754.c 3248 * q ∧ 2 * q ≤ 3248 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3217, 31, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10649231 13 [2, 5, 23, 46301] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3249 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3249 = p + OMA.S_oeis_a218754.c 3249 * q ∧ 2 * q ≤ 3249 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3187, 31, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10454321 3 [2, 2, 2, 2, 5, 17, 7687] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3250 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3250 = p + OMA.S_oeis_a218754.c 3250 * q ∧ 2 * q ≤ 3250 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3203, 47, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10713041 3 [2, 2, 2, 2, 5, 13, 10301] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3251 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3251 = p + OMA.S_oeis_a218754.c 3251 * q ∧ 2 * q ≤ 3251 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3169, 41, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10434029 2 [2, 2, 11, 237137] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3252 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3252 = p + OMA.S_oeis_a218754.c 3252 * q ∧ 2 * q ≤ 3252 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2939, 313, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11495411 2 [2, 5, 997, 1153] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3253 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3253 = p + OMA.S_oeis_a218754.c 3253 * q ∧ 2 * q ≤ 3253 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2927, 163, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10025201 3 [2, 2, 2, 2, 5, 5, 71, 353] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3254 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3254 = p + OMA.S_oeis_a218754.c 3254 * q ∧ 2 * q ≤ 3254 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2971, 283, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11429309 2 [2, 2, 11, 421, 617] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3255 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3255 = p + OMA.S_oeis_a218754.c 3255 * q ∧ 2 * q ≤ 3255 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3251, 2, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10588511 17 [2, 5, 19, 23, 2423] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3256 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3256 = p + OMA.S_oeis_a218754.c 3256 * q ∧ 2 * q ≤ 3256 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3167, 89, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10883399 7 [2, 107, 50857] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3257 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3257 = p + OMA.S_oeis_a218754.c 3257 * q ∧ 2 * q ≤ 3257 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3253, 2, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10601531 2 [2, 5, 29, 139, 263] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3258 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3258 = p + OMA.S_oeis_a218754.c 3258 * q ∧ 2 * q ≤ 3258 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3067, 191, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11200361 3 [2, 2, 2, 5, 280009] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3259 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3259 = p + OMA.S_oeis_a218754.c 3259 * q ∧ 2 * q ≤ 3259 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3221, 19, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10558799 11 [2, 67, 78797] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3260 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3260 = p + OMA.S_oeis_a218754.c 3260 * q ∧ 2 * q ≤ 3260 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3187, 73, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10860251 22 [2, 5, 5, 5, 43441] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3261 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3261 = p + OMA.S_oeis_a218754.c 3261 * q ∧ 2 * q ≤ 3261 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2999, 131, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10189769 3 [2, 2, 2, 1273721] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3262 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3262 = p + OMA.S_oeis_a218754.c 3262 * q ∧ 2 * q ≤ 3262 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3259, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10650421 10 [2, 2, 3, 3, 3, 5, 11, 11, 163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3263 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3263 = p + OMA.S_oeis_a218754.c 3263 * q ∧ 2 * q ≤ 3263 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3259, 2, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10640639 7 [2, 5320319] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3264 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3264 = p + OMA.S_oeis_a218754.c 3264 * q ∧ 2 * q ≤ 3264 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3259, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10669991 13 [2, 5, 1066999] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3265 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3265 = p + OMA.S_oeis_a218754.c 3265 * q ∧ 2 * q ≤ 3265 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3259, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10650421 10 [2, 2, 3, 3, 3, 5, 11, 11, 163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3266 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3266 = p + OMA.S_oeis_a218754.c 3266 * q ∧ 2 * q ≤ 3266 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3229, 37, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10786229 2 [2, 2, 17, 158621] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3267 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3267 = p + OMA.S_oeis_a218754.c 3267 * q ∧ 2 * q ≤ 3267 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3221, 23, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10597619 2 [2, 23, 230383] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3268 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3268 = p + OMA.S_oeis_a218754.c 3268 * q ∧ 2 * q ≤ 3268 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3167, 101, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10999691 2 [2, 5, 13, 191, 443] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3269 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3269 = p + OMA.S_oeis_a218754.c 3269 * q ∧ 2 * q ≤ 3269 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3259, 5, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10669991 13 [2, 5, 1066999] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3270 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3270 = p + OMA.S_oeis_a218754.c 3270 * q ∧ 2 * q ≤ 3270 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3253, 17, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10748201 3 [2, 2, 2, 5, 5, 61, 881] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3271 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3271 = p + OMA.S_oeis_a218754.c 3271 * q ∧ 2 * q ≤ 3271 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2789, 241, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9853049 3 [2, 2, 2, 1231631] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3272 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3272 = p + OMA.S_oeis_a218754.c 3272 * q ∧ 2 * q ≤ 3272 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3253, 19, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10767791 11 [2, 5, 11, 11, 11, 809] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3273 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3273 = p + OMA.S_oeis_a218754.c 3273 * q ∧ 2 * q ≤ 3273 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3067, 103, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10364801 3 [2, 2, 2, 2, 2, 2, 2, 5, 5, 41, 79] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3274 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3274 = p + OMA.S_oeis_a218754.c 3274 * q ∧ 2 * q ≤ 3274 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3271, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10728889 7 [2, 2, 2, 3, 409, 1093] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3275 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3275 = p + OMA.S_oeis_a218754.c 3275 * q ∧ 2 * q ≤ 3275 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3169, 53, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10549241 3 [2, 2, 2, 5, 13, 20287] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3276 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3276 = p + OMA.S_oeis_a218754.c 3276 * q ∧ 2 * q ≤ 3276 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3167, 109, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11077379 2 [2, 13, 67, 6359] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3277 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3277 = p + OMA.S_oeis_a218754.c 3277 * q ∧ 2 * q ≤ 3277 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3271, 3, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10728889 7 [2, 2, 2, 3, 409, 1093] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3278 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3278 = p + OMA.S_oeis_a218754.c 3278 * q ∧ 2 * q ≤ 3278 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3181, 97, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11053841 3 [2, 2, 2, 2, 5, 7, 19739] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3279 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3279 = p + OMA.S_oeis_a218754.c 3279 * q ∧ 2 * q ≤ 3279 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3217, 31, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10649231 13 [2, 5, 23, 46301] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3280 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3280 = p + OMA.S_oeis_a218754.c 3280 * q ∧ 2 * q ≤ 3280 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3257, 23, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10833311 11 [2, 5, 113, 9587] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3281 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3281 = p + OMA.S_oeis_a218754.c 3281 * q ∧ 2 * q ≤ 3281 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2659, 311, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9647849 3 [2, 2, 2, 7, 172283] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3282 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3282 = p + OMA.S_oeis_a218754.c 3282 * q ∧ 2 * q ≤ 3282 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3119, 163, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11279921 3 [2, 2, 2, 2, 5, 19, 41, 181] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3283 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3283 = p + OMA.S_oeis_a218754.c 3283 * q ∧ 2 * q ≤ 3283 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3089, 97, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10450229 2 [2, 2, 19, 19, 7237] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3284 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3284 = p + OMA.S_oeis_a218754.c 3284 * q ∧ 2 * q ≤ 3284 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2713, 571, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 12333779 2 [2, 6166889] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3285 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3285 = p + OMA.S_oeis_a218754.c 3285 * q ∧ 2 * q ≤ 3285 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3167, 59, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10593929 3 [2, 2, 2, 109, 12149] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3286 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3286 = p + OMA.S_oeis_a218754.c 3286 * q ∧ 2 * q ≤ 3286 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3257, 29, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10892249 3 [2, 2, 2, 23, 59197] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3287 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3287 = p + OMA.S_oeis_a218754.c 3287 * q ∧ 2 * q ≤ 3287 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3253, 17, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10748201 3 [2, 2, 2, 5, 5, 61, 881] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3288 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3288 = p + OMA.S_oeis_a218754.c 3288 * q ∧ 2 * q ≤ 3288 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3221, 67, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11026751 7 [2, 5, 5, 5, 7, 6301] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3289 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3289 = p + OMA.S_oeis_a218754.c 3289 * q ∧ 2 * q ≤ 3289 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3011, 139, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10341029 2 [2, 2, 659, 3923] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3290 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3290 = p + OMA.S_oeis_a218754.c 3290 * q ∧ 2 * q ≤ 3290 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3259, 31, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10925129 3 [2, 2, 2, 107, 12763] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3291 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3291 = p + OMA.S_oeis_a218754.c 3291 * q ∧ 2 * q ≤ 3291 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3253, 19, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10767791 11 [2, 5, 11, 11, 11, 809] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3292 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3292 = p + OMA.S_oeis_a218754.c 3292 * q ∧ 2 * q ≤ 3292 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2909, 383, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11951411 6 [2, 5, 1195141] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3293 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3293 = p + OMA.S_oeis_a218754.c 3293 * q ∧ 2 * q ≤ 3293 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3067, 113, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10458971 2 [2, 5, 179, 5843] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3294 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3294 = p + OMA.S_oeis_a218754.c 3294 * q ∧ 2 * q ≤ 3294 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3253, 41, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10983809 3 [2, 2, 2, 2, 2, 2, 2, 11, 29, 269] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3295 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3295 = p + OMA.S_oeis_a218754.c 3295 * q ∧ 2 * q ≤ 3295 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3137, 79, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10590479 7 [2, 5295239] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide))⟩
private theorem exists_3296 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3296 = p + OMA.S_oeis_a218754.c 3296 * q ∧ 2 * q ≤ 3296 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3067, 229, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11565959 11 [2, 691, 8369] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3297 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3297 = p + OMA.S_oeis_a218754.c 3297 * q ∧ 2 * q ≤ 3297 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3203, 47, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10713041 3 [2, 2, 2, 2, 5, 13, 10301] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3298 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3298 = p + OMA.S_oeis_a218754.c 3298 * q ∧ 2 * q ≤ 3298 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3257, 41, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 11010341 2 [2, 2, 5, 11, 50047] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3299 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3299 = p + OMA.S_oeis_a218754.c 3299 * q ∧ 2 * q ≤ 3299 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨2377, 461, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 9150041 6 [2, 2, 2, 5, 228751] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_3300 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3300 = p + OMA.S_oeis_a218754.c 3300 * q ∧ 2 * q ≤ 3300 ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime :=
  by exact ⟨3271, 29, (by norm_num), by norm_num, by decide, by norm_num, (lucas_prime 10984859 2 [2, 1289, 4261] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩

private theorem block_3151_3175 (n : ℕ) (hlo : 3151 ≤ n) (hhi : n ≤ 3175) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
  interval_cases n
  · exact exists_3151
  · exact exists_3152
  · exact exists_3153
  · exact exists_3154
  · exact exists_3155
  · exact exists_3156
  · exact exists_3157
  · exact exists_3158
  · exact exists_3159
  · exact exists_3160
  · exact exists_3161
  · exact exists_3162
  · exact exists_3163
  · exact exists_3164
  · exact exists_3165
  · exact exists_3166
  · exact exists_3167
  · exact exists_3168
  · exact exists_3169
  · exact exists_3170
  · exact exists_3171
  · exact exists_3172
  · exact exists_3173
  · exact exists_3174
  · exact exists_3175
private theorem block_3176_3200 (n : ℕ) (hlo : 3176 ≤ n) (hhi : n ≤ 3200) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
  interval_cases n
  · exact exists_3176
  · exact exists_3177
  · exact exists_3178
  · exact exists_3179
  · exact exists_3180
  · exact exists_3181
  · exact exists_3182
  · exact exists_3183
  · exact exists_3184
  · exact exists_3185
  · exact exists_3186
  · exact exists_3187
  · exact exists_3188
  · exact exists_3189
  · exact exists_3190
  · exact exists_3191
  · exact exists_3192
  · exact exists_3193
  · exact exists_3194
  · exact exists_3195
  · exact exists_3196
  · exact exists_3197
  · exact exists_3198
  · exact exists_3199
  · exact exists_3200
private theorem block_3201_3225 (n : ℕ) (hlo : 3201 ≤ n) (hhi : n ≤ 3225) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
  interval_cases n
  · exact exists_3201
  · exact exists_3202
  · exact exists_3203
  · exact exists_3204
  · exact exists_3205
  · exact exists_3206
  · exact exists_3207
  · exact exists_3208
  · exact exists_3209
  · exact exists_3210
  · exact exists_3211
  · exact exists_3212
  · exact exists_3213
  · exact exists_3214
  · exact exists_3215
  · exact exists_3216
  · exact exists_3217
  · exact exists_3218
  · exact exists_3219
  · exact exists_3220
  · exact exists_3221
  · exact exists_3222
  · exact exists_3223
  · exact exists_3224
  · exact exists_3225
private theorem block_3226_3250 (n : ℕ) (hlo : 3226 ≤ n) (hhi : n ≤ 3250) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
  interval_cases n
  · exact exists_3226
  · exact exists_3227
  · exact exists_3228
  · exact exists_3229
  · exact exists_3230
  · exact exists_3231
  · exact exists_3232
  · exact exists_3233
  · exact exists_3234
  · exact exists_3235
  · exact exists_3236
  · exact exists_3237
  · exact exists_3238
  · exact exists_3239
  · exact exists_3240
  · exact exists_3241
  · exact exists_3242
  · exact exists_3243
  · exact exists_3244
  · exact exists_3245
  · exact exists_3246
  · exact exists_3247
  · exact exists_3248
  · exact exists_3249
  · exact exists_3250
private theorem block_3251_3275 (n : ℕ) (hlo : 3251 ≤ n) (hhi : n ≤ 3275) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
  interval_cases n
  · exact exists_3251
  · exact exists_3252
  · exact exists_3253
  · exact exists_3254
  · exact exists_3255
  · exact exists_3256
  · exact exists_3257
  · exact exists_3258
  · exact exists_3259
  · exact exists_3260
  · exact exists_3261
  · exact exists_3262
  · exact exists_3263
  · exact exists_3264
  · exact exists_3265
  · exact exists_3266
  · exact exists_3267
  · exact exists_3268
  · exact exists_3269
  · exact exists_3270
  · exact exists_3271
  · exact exists_3272
  · exact exists_3273
  · exact exists_3274
  · exact exists_3275
private theorem block_3276_3300 (n : ℕ) (hlo : 3276 ≤ n) (hhi : n ≤ 3300) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
  interval_cases n
  · exact exists_3276
  · exact exists_3277
  · exact exists_3278
  · exact exists_3279
  · exact exists_3280
  · exact exists_3281
  · exact exists_3282
  · exact exists_3283
  · exact exists_3284
  · exact exists_3285
  · exact exists_3286
  · exact exists_3287
  · exact exists_3288
  · exact exists_3289
  · exact exists_3290
  · exact exists_3291
  · exact exists_3292
  · exact exists_3293
  · exact exists_3294
  · exact exists_3295
  · exact exists_3296
  · exact exists_3297
  · exact exists_3298
  · exact exists_3299
  · exact exists_3300

private theorem of_range (n : ℕ) (hlo : 3151 ≤ n) (hN : n ≤ 3300) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
  rcases Nat.lt_or_ge n 3176 with h3176 | h3176
  · exact block_3151_3175 n hlo (Nat.lt_succ_iff.mp h3176)
  rcases Nat.lt_or_ge n 3201 with h3201 | h3201
  · exact block_3176_3200 n h3176 (Nat.lt_succ_iff.mp h3201)
  rcases Nat.lt_or_ge n 3226 with h3226 | h3226
  · exact block_3201_3225 n h3201 (Nat.lt_succ_iff.mp h3226)
  rcases Nat.lt_or_ge n 3251 with h3251 | h3251
  · exact block_3226_3250 n h3226 (Nat.lt_succ_iff.mp h3251)
  rcases Nat.lt_or_ge n 3276 with h3276 | h3276
  · exact block_3251_3275 n h3251 (Nat.lt_succ_iff.mp h3276)
  exact block_3276_3300 n h3276 hN

def H1 : Prop := ∀ n : ℕ, 3150 < n → n ≤ 3300 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime

def H2 : Prop := ∀ n : ℕ, 3300 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧ (p ^ 2 + 3 * p * q + q ^ 2).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 3151 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a218754_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 3300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a218754_R1_H2_R1_H2_R1
