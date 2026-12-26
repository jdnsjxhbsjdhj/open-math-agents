import OMAReductions.R_oeis_a309121_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a309121.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at j = 970 (cases in [821, 970]). -/

namespace OMA.R_oeis_a309121_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_821 : ∃ p : ℕ, Nat.Prime p ∧ (821 ^ 2 + 3 * 821 - 2) / 2 ≤ p ∧ p ≤ 821 * (821 + 5) / 2 :=
  ⟨338251, (lucas_prime 338251 3 [2, 3, 5, 5, 5, 11, 41] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_822 : ∃ p : ℕ, Nat.Prime p ∧ (822 ^ 2 + 3 * 822 - 2) / 2 ≤ p ∧ p ≤ 822 * (822 + 5) / 2 :=
  ⟨339091, (lucas_prime 339091 10 [2, 3, 5, 89, 127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_823 : ∃ p : ℕ, Nat.Prime p ∧ (823 ^ 2 + 3 * 823 - 2) / 2 ≤ p ∧ p ≤ 823 * (823 + 5) / 2 :=
  ⟨339907, (lucas_prime 339907 12 [2, 3, 7, 8093] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_824 : ∃ p : ℕ, Nat.Prime p ∧ (824 ^ 2 + 3 * 824 - 2) / 2 ≤ p ∧ p ≤ 824 * (824 + 5) / 2 :=
  ⟨340723, (lucas_prime 340723 2 [2, 3, 3, 23, 823] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_825 : ∃ p : ℕ, Nat.Prime p ∧ (825 ^ 2 + 3 * 825 - 2) / 2 ≤ p ∧ p ≤ 825 * (825 + 5) / 2 :=
  ⟨341557, (lucas_prime 341557 2 [2, 2, 3, 28463] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_826 : ∃ p : ℕ, Nat.Prime p ∧ (826 ^ 2 + 3 * 826 - 2) / 2 ≤ p ∧ p ≤ 826 * (826 + 5) / 2 :=
  ⟨342379, (lucas_prime 342379 3 [2, 3, 3, 23, 827] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_827 : ∃ p : ℕ, Nat.Prime p ∧ (827 ^ 2 + 3 * 827 - 2) / 2 ≤ p ∧ p ≤ 827 * (827 + 5) / 2 :=
  ⟨343219, (lucas_prime 343219 2 [2, 3, 57203] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_828 : ∃ p : ℕ, Nat.Prime p ∧ (828 ^ 2 + 3 * 828 - 2) / 2 ≤ p ∧ p ≤ 828 * (828 + 5) / 2 :=
  ⟨344039, (lucas_prime 344039 11 [2, 31, 31, 179] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_829 : ∃ p : ℕ, Nat.Prime p ∧ (829 ^ 2 + 3 * 829 - 2) / 2 ≤ p ∧ p ≤ 829 * (829 + 5) / 2 :=
  ⟨344863, (lucas_prime 344863 3 [2, 3, 3, 7, 7, 17, 23] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_830 : ∃ p : ℕ, Nat.Prime p ∧ (830 ^ 2 + 3 * 830 - 2) / 2 ≤ p ∧ p ≤ 830 * (830 + 5) / 2 :=
  ⟨345701, (lucas_prime 345701 2 [2, 2, 5, 5, 3457] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_831 : ∃ p : ℕ, Nat.Prime p ∧ (831 ^ 2 + 3 * 831 - 2) / 2 ≤ p ∧ p ≤ 831 * (831 + 5) / 2 :=
  ⟨346529, (lucas_prime 346529 3 [2, 2, 2, 2, 2, 7, 7, 13, 17] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_832 : ∃ p : ℕ, Nat.Prime p ∧ (832 ^ 2 + 3 * 832 - 2) / 2 ≤ p ∧ p ≤ 832 * (832 + 5) / 2 :=
  ⟨347359, (lucas_prime 347359 3 [2, 3, 11, 19, 277] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_833 : ∃ p : ℕ, Nat.Prime p ∧ (833 ^ 2 + 3 * 833 - 2) / 2 ≤ p ∧ p ≤ 833 * (833 + 5) / 2 :=
  ⟨348209, (lucas_prime 348209 3 [2, 2, 2, 2, 7, 3109] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_834 : ∃ p : ℕ, Nat.Prime p ∧ (834 ^ 2 + 3 * 834 - 2) / 2 ≤ p ∧ p ≤ 834 * (834 + 5) / 2 :=
  ⟨349039, (lucas_prime 349039 3 [2, 3, 3, 19391] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_835 : ∃ p : ℕ, Nat.Prime p ∧ (835 ^ 2 + 3 * 835 - 2) / 2 ≤ p ∧ p ≤ 835 * (835 + 5) / 2 :=
  ⟨349871, (lucas_prime 349871 11 [2, 5, 59, 593] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_836 : ∃ p : ℕ, Nat.Prime p ∧ (836 ^ 2 + 3 * 836 - 2) / 2 ≤ p ∧ p ≤ 836 * (836 + 5) / 2 :=
  ⟨350711, (lucas_prime 350711 7 [2, 5, 17, 2063] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_837 : ∃ p : ℕ, Nat.Prime p ∧ (837 ^ 2 + 3 * 837 - 2) / 2 ≤ p ∧ p ≤ 837 * (837 + 5) / 2 :=
  ⟨351551, (lucas_prime 351551 7 [2, 5, 5, 79, 89] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_838 : ∃ p : ℕ, Nat.Prime p ∧ (838 ^ 2 + 3 * 838 - 2) / 2 ≤ p ∧ p ≤ 838 * (838 + 5) / 2 :=
  ⟨352381, (lucas_prime 352381 2 [2, 2, 3, 5, 7, 839] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_839 : ∃ p : ℕ, Nat.Prime p ∧ (839 ^ 2 + 3 * 839 - 2) / 2 ≤ p ∧ p ≤ 839 * (839 + 5) / 2 :=
  ⟨353237, (lucas_prime 353237 2 [2, 2, 13, 6793] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_840 : ∃ p : ℕ, Nat.Prime p ∧ (840 ^ 2 + 3 * 840 - 2) / 2 ≤ p ∧ p ≤ 840 * (840 + 5) / 2 :=
  ⟨354073, (lucas_prime 354073 5 [2, 2, 2, 3, 14753] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_841 : ∃ p : ℕ, Nat.Prime p ∧ (841 ^ 2 + 3 * 841 - 2) / 2 ≤ p ∧ p ≤ 841 * (841 + 5) / 2 :=
  ⟨354911, (lucas_prime 354911 7 [2, 5, 35491] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_842 : ∃ p : ℕ, Nat.Prime p ∧ (842 ^ 2 + 3 * 842 - 2) / 2 ≤ p ∧ p ≤ 842 * (842 + 5) / 2 :=
  ⟨355753, (lucas_prime 355753 13 [2, 2, 2, 3, 3, 3, 3, 3, 3, 61] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_843 : ∃ p : ℕ, Nat.Prime p ∧ (843 ^ 2 + 3 * 843 - 2) / 2 ≤ p ∧ p ≤ 843 * (843 + 5) / 2 :=
  ⟨356591, (lucas_prime 356591 7 [2, 5, 13, 13, 211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_844 : ∃ p : ℕ, Nat.Prime p ∧ (844 ^ 2 + 3 * 844 - 2) / 2 ≤ p ∧ p ≤ 844 * (844 + 5) / 2 :=
  ⟨357437, (lucas_prime 357437 2 [2, 2, 193, 463] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_845 : ∃ p : ℕ, Nat.Prime p ∧ (845 ^ 2 + 3 * 845 - 2) / 2 ≤ p ∧ p ≤ 845 * (845 + 5) / 2 :=
  ⟨358279, (lucas_prime 358279 3 [2, 3, 211, 283] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_846 : ∃ p : ℕ, Nat.Prime p ∧ (846 ^ 2 + 3 * 846 - 2) / 2 ≤ p ∧ p ≤ 846 * (846 + 5) / 2 :=
  ⟨359129, (lucas_prime 359129 6 [2, 2, 2, 7, 11, 11, 53] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_847 : ∃ p : ℕ, Nat.Prime p ∧ (847 ^ 2 + 3 * 847 - 2) / 2 ≤ p ∧ p ≤ 847 * (847 + 5) / 2 :=
  ⟨359981, (lucas_prime 359981 2 [2, 2, 5, 41, 439] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_848 : ∃ p : ℕ, Nat.Prime p ∧ (848 ^ 2 + 3 * 848 - 2) / 2 ≤ p ∧ p ≤ 848 * (848 + 5) / 2 :=
  ⟨360823, (lucas_prime 360823 3 [2, 3, 7, 11, 11, 71] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_849 : ∃ p : ℕ, Nat.Prime p ∧ (849 ^ 2 + 3 * 849 - 2) / 2 ≤ p ∧ p ≤ 849 * (849 + 5) / 2 :=
  ⟨361679, (lucas_prime 361679 13 [2, 139, 1301] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_850 : ∃ p : ℕ, Nat.Prime p ∧ (850 ^ 2 + 3 * 850 - 2) / 2 ≤ p ∧ p ≤ 850 * (850 + 5) / 2 :=
  ⟨362561, (lucas_prime 362561 3 [2, 2, 2, 2, 2, 2, 5, 11, 103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_851 : ∃ p : ℕ, Nat.Prime p ∧ (851 ^ 2 + 3 * 851 - 2) / 2 ≤ p ∧ p ≤ 851 * (851 + 5) / 2 :=
  ⟨363379, (lucas_prime 363379 2 [2, 3, 71, 853] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_852 : ∃ p : ℕ, Nat.Prime p ∧ (852 ^ 2 + 3 * 852 - 2) / 2 ≤ p ∧ p ≤ 852 * (852 + 5) / 2 :=
  ⟨364241, (lucas_prime 364241 6 [2, 2, 2, 2, 5, 29, 157] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_853 : ∃ p : ℕ, Nat.Prime p ∧ (853 ^ 2 + 3 * 853 - 2) / 2 ≤ p ∧ p ≤ 853 * (853 + 5) / 2 :=
  ⟨365089, (lucas_prime 365089 23 [2, 2, 2, 2, 2, 3, 3803] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_854 : ∃ p : ℕ, Nat.Prime p ∧ (854 ^ 2 + 3 * 854 - 2) / 2 ≤ p ∧ p ≤ 854 * (854 + 5) / 2 :=
  ⟨365941, (lucas_prime 365941 6 [2, 2, 3, 3, 5, 19, 107] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_855 : ∃ p : ℕ, Nat.Prime p ∧ (855 ^ 2 + 3 * 855 - 2) / 2 ≤ p ∧ p ≤ 855 * (855 + 5) / 2 :=
  ⟨366811, (lucas_prime 366811 2 [2, 3, 5, 12227] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_856 : ∃ p : ℕ, Nat.Prime p ∧ (856 ^ 2 + 3 * 856 - 2) / 2 ≤ p ∧ p ≤ 856 * (856 + 5) / 2 :=
  ⟨367651, (lucas_prime 367651 3 [2, 3, 3, 5, 5, 19, 43] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_857 : ∃ p : ℕ, Nat.Prime p ∧ (857 ^ 2 + 3 * 857 - 2) / 2 ≤ p ∧ p ≤ 857 * (857 + 5) / 2 :=
  ⟨368513, (lucas_prime 368513 3 [2, 2, 2, 2, 2, 2, 2, 2879] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_858 : ∃ p : ℕ, Nat.Prime p ∧ (858 ^ 2 + 3 * 858 - 2) / 2 ≤ p ∧ p ≤ 858 * (858 + 5) / 2 :=
  ⟨369407, (lucas_prime 369407 5 [2, 184703] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_859 : ∃ p : ℕ, Nat.Prime p ∧ (859 ^ 2 + 3 * 859 - 2) / 2 ≤ p ∧ p ≤ 859 * (859 + 5) / 2 :=
  ⟨370241, (lucas_prime 370241 3 [2, 2, 2, 2, 2, 2, 5, 13, 89] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_860 : ∃ p : ℕ, Nat.Prime p ∧ (860 ^ 2 + 3 * 860 - 2) / 2 ≤ p ∧ p ≤ 860 * (860 + 5) / 2 :=
  ⟨371099, (lucas_prime 371099 2 [2, 7, 13, 2039] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_861 : ∃ p : ℕ, Nat.Prime p ∧ (861 ^ 2 + 3 * 861 - 2) / 2 ≤ p ∧ p ≤ 861 * (861 + 5) / 2 :=
  ⟨371951, (lucas_prime 371951 13 [2, 5, 5, 43, 173] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_862 : ∃ p : ℕ, Nat.Prime p ∧ (862 ^ 2 + 3 * 862 - 2) / 2 ≤ p ∧ p ≤ 862 * (862 + 5) / 2 :=
  ⟨372817, (lucas_prime 372817 5 [2, 2, 2, 2, 3, 3, 3, 863] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_863 : ∃ p : ℕ, Nat.Prime p ∧ (863 ^ 2 + 3 * 863 - 2) / 2 ≤ p ∧ p ≤ 863 * (863 + 5) / 2 :=
  ⟨373693, (lucas_prime 373693 5 [2, 2, 3, 11, 19, 149] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_864 : ∃ p : ℕ, Nat.Prime p ∧ (864 ^ 2 + 3 * 864 - 2) / 2 ≤ p ∧ p ≤ 864 * (864 + 5) / 2 :=
  ⟨374557, (lucas_prime 374557 2 [2, 2, 3, 7, 7, 7, 7, 13] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_865 : ∃ p : ℕ, Nat.Prime p ∧ (865 ^ 2 + 3 * 865 - 2) / 2 ≤ p ∧ p ≤ 865 * (865 + 5) / 2 :=
  ⟨375413, (lucas_prime 375413 2 [2, 2, 127, 739] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_866 : ∃ p : ℕ, Nat.Prime p ∧ (866 ^ 2 + 3 * 866 - 2) / 2 ≤ p ∧ p ≤ 866 * (866 + 5) / 2 :=
  ⟨376283, (lucas_prime 376283 2 [2, 47, 4003] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_867 : ∃ p : ℕ, Nat.Prime p ∧ (867 ^ 2 + 3 * 867 - 2) / 2 ≤ p ∧ p ≤ 867 * (867 + 5) / 2 :=
  ⟨377147, (lucas_prime 377147 2 [2, 7, 11, 31, 79] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_868 : ∃ p : ℕ, Nat.Prime p ∧ (868 ^ 2 + 3 * 868 - 2) / 2 ≤ p ∧ p ≤ 868 * (868 + 5) / 2 :=
  ⟨378019, (lucas_prime 378019 3 [2, 3, 3, 21001] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_869 : ∃ p : ℕ, Nat.Prime p ∧ (869 ^ 2 + 3 * 869 - 2) / 2 ≤ p ∧ p ≤ 869 * (869 + 5) / 2 :=
  ⟨378883, (lucas_prime 378883 2 [2, 3, 3, 7, 31, 97] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_870 : ∃ p : ℕ, Nat.Prime p ∧ (870 ^ 2 + 3 * 870 - 2) / 2 ≤ p ∧ p ≤ 870 * (870 + 5) / 2 :=
  ⟨379777, (lucas_prime 379777 5 [2, 2, 2, 2, 2, 2, 2, 3, 23, 43] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_871 : ∃ p : ℕ, Nat.Prime p ∧ (871 ^ 2 + 3 * 871 - 2) / 2 ≤ p ∧ p ≤ 871 * (871 + 5) / 2 :=
  ⟨380629, (lucas_prime 380629 2 [2, 2, 3, 3, 97, 109] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_872 : ∃ p : ℕ, Nat.Prime p ∧ (872 ^ 2 + 3 * 872 - 2) / 2 ≤ p ∧ p ≤ 872 * (872 + 5) / 2 :=
  ⟨381509, (lucas_prime 381509 2 [2, 2, 127, 751] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_873 : ∃ p : ℕ, Nat.Prime p ∧ (873 ^ 2 + 3 * 873 - 2) / 2 ≤ p ∧ p ≤ 873 * (873 + 5) / 2 :=
  ⟨382373, (lucas_prime 382373 2 [2, 2, 109, 877] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_874 : ∃ p : ℕ, Nat.Prime p ∧ (874 ^ 2 + 3 * 874 - 2) / 2 ≤ p ∧ p ≤ 874 * (874 + 5) / 2 :=
  ⟨383261, (lucas_prime 383261 2 [2, 2, 5, 19163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_875 : ∃ p : ℕ, Nat.Prime p ∧ (875 ^ 2 + 3 * 875 - 2) / 2 ≤ p ∧ p ≤ 875 * (875 + 5) / 2 :=
  ⟨384133, (lucas_prime 384133 5 [2, 2, 3, 7, 17, 269] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_876 : ∃ p : ℕ, Nat.Prime p ∧ (876 ^ 2 + 3 * 876 - 2) / 2 ≤ p ∧ p ≤ 876 * (876 + 5) / 2 :=
  ⟨385001, (lucas_prime 385001 3 [2, 2, 2, 5, 5, 5, 5, 7, 11] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_877 : ∃ p : ℕ, Nat.Prime p ∧ (877 ^ 2 + 3 * 877 - 2) / 2 ≤ p ∧ p ≤ 877 * (877 + 5) / 2 :=
  ⟨385897, (lucas_prime 385897 5 [2, 2, 2, 3, 7, 2297] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_878 : ∃ p : ℕ, Nat.Prime p ∧ (878 ^ 2 + 3 * 878 - 2) / 2 ≤ p ∧ p ≤ 878 * (878 + 5) / 2 :=
  ⟨386777, (lucas_prime 386777 3 [2, 2, 2, 13, 3719] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_879 : ∃ p : ℕ, Nat.Prime p ∧ (879 ^ 2 + 3 * 879 - 2) / 2 ≤ p ∧ p ≤ 879 * (879 + 5) / 2 :=
  ⟨387641, (lucas_prime 387641 3 [2, 2, 2, 5, 11, 881] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_880 : ∃ p : ℕ, Nat.Prime p ∧ (880 ^ 2 + 3 * 880 - 2) / 2 ≤ p ∧ p ≤ 880 * (880 + 5) / 2 :=
  ⟨388519, (lucas_prime 388519 3 [2, 3, 13, 17, 293] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_881 : ∃ p : ℕ, Nat.Prime p ∧ (881 ^ 2 + 3 * 881 - 2) / 2 ≤ p ∧ p ≤ 881 * (881 + 5) / 2 :=
  ⟨389401, (lucas_prime 389401 23 [2, 2, 2, 3, 5, 5, 11, 59] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_882 : ∃ p : ℕ, Nat.Prime p ∧ (882 ^ 2 + 3 * 882 - 2) / 2 ≤ p ∧ p ≤ 882 * (882 + 5) / 2 :=
  ⟨390289, (lucas_prime 390289 17 [2, 2, 2, 2, 3, 47, 173] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_883 : ∃ p : ℕ, Nat.Prime p ∧ (883 ^ 2 + 3 * 883 - 2) / 2 ≤ p ∧ p ≤ 883 * (883 + 5) / 2 :=
  ⟨391177, (lucas_prime 391177 7 [2, 2, 2, 3, 3, 3, 1811] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_884 : ∃ p : ℕ, Nat.Prime p ∧ (884 ^ 2 + 3 * 884 - 2) / 2 ≤ p ∧ p ≤ 884 * (884 + 5) / 2 :=
  ⟨392053, (lucas_prime 392053 2 [2, 2, 3, 37, 883] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_885 : ∃ p : ℕ, Nat.Prime p ∧ (885 ^ 2 + 3 * 885 - 2) / 2 ≤ p ∧ p ≤ 885 * (885 + 5) / 2 :=
  ⟨392957, (lucas_prime 392957 2 [2, 2, 31, 3169] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_886 : ∃ p : ℕ, Nat.Prime p ∧ (886 ^ 2 + 3 * 886 - 2) / 2 ≤ p ∧ p ≤ 886 * (886 + 5) / 2 :=
  ⟨393847, (lucas_prime 393847 5 [2, 3, 41, 1601] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_887 : ∃ p : ℕ, Nat.Prime p ∧ (887 ^ 2 + 3 * 887 - 2) / 2 ≤ p ∧ p ≤ 887 * (887 + 5) / 2 :=
  ⟨394717, (lucas_prime 394717 5 [2, 2, 3, 7, 37, 127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_888 : ∃ p : ℕ, Nat.Prime p ∧ (888 ^ 2 + 3 * 888 - 2) / 2 ≤ p ∧ p ≤ 888 * (888 + 5) / 2 :=
  ⟨395611, (lucas_prime 395611 3 [2, 3, 5, 13187] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_889 : ∃ p : ℕ, Nat.Prime p ∧ (889 ^ 2 + 3 * 889 - 2) / 2 ≤ p ∧ p ≤ 889 * (889 + 5) / 2 :=
  ⟨396509, (lucas_prime 396509 2 [2, 2, 7, 7, 7, 17, 17] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_890 : ∃ p : ℕ, Nat.Prime p ∧ (890 ^ 2 + 3 * 890 - 2) / 2 ≤ p ∧ p ≤ 890 * (890 + 5) / 2 :=
  ⟨397427, (lucas_prime 397427 2 [2, 17, 11689] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_891 : ∃ p : ℕ, Nat.Prime p ∧ (891 ^ 2 + 3 * 891 - 2) / 2 ≤ p ∧ p ≤ 891 * (891 + 5) / 2 :=
  ⟨398287, (lucas_prime 398287 3 [2, 3, 3, 7, 29, 109] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_892 : ∃ p : ℕ, Nat.Prime p ∧ (892 ^ 2 + 3 * 892 - 2) / 2 ≤ p ∧ p ≤ 892 * (892 + 5) / 2 :=
  ⟨399173, (lucas_prime 399173 2 [2, 2, 99793] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_893 : ∃ p : ℕ, Nat.Prime p ∧ (893 ^ 2 + 3 * 893 - 2) / 2 ≤ p ∧ p ≤ 893 * (893 + 5) / 2 :=
  ⟨400067, (lucas_prime 400067 2 [2, 200033] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_894 : ∃ p : ℕ, Nat.Prime p ∧ (894 ^ 2 + 3 * 894 - 2) / 2 ≤ p ∧ p ≤ 894 * (894 + 5) / 2 :=
  ⟨400963, (lucas_prime 400963 2 [2, 3, 17, 3931] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_895 : ∃ p : ℕ, Nat.Prime p ∧ (895 ^ 2 + 3 * 895 - 2) / 2 ≤ p ∧ p ≤ 895 * (895 + 5) / 2 :=
  ⟨401861, (lucas_prime 401861 2 [2, 2, 5, 71, 283] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_896 : ∃ p : ℕ, Nat.Prime p ∧ (896 ^ 2 + 3 * 896 - 2) / 2 ≤ p ∧ p ≤ 896 * (896 + 5) / 2 :=
  ⟨402751, (lucas_prime 402751 3 [2, 3, 3, 5, 5, 5, 179] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_897 : ∃ p : ℕ, Nat.Prime p ∧ (897 ^ 2 + 3 * 897 - 2) / 2 ≤ p ∧ p ≤ 897 * (897 + 5) / 2 :=
  ⟨403649, (lucas_prime 403649 6 [2, 2, 2, 2, 2, 2, 7, 17, 53] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_898 : ∃ p : ℕ, Nat.Prime p ∧ (898 ^ 2 + 3 * 898 - 2) / 2 ≤ p ∧ p ≤ 898 * (898 + 5) / 2 :=
  ⟨404557, (lucas_prime 404557 2 [2, 2, 3, 33713] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_899 : ∃ p : ℕ, Nat.Prime p ∧ (899 ^ 2 + 3 * 899 - 2) / 2 ≤ p ∧ p ≤ 899 * (899 + 5) / 2 :=
  ⟨405473, (lucas_prime 405473 3 [2, 2, 2, 2, 2, 12671] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_900 : ∃ p : ℕ, Nat.Prime p ∧ (900 ^ 2 + 3 * 900 - 2) / 2 ≤ p ∧ p ≤ 900 * (900 + 5) / 2 :=
  ⟨406349, (lucas_prime 406349 2 [2, 2, 29, 31, 113] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_901 : ∃ p : ℕ, Nat.Prime p ∧ (901 ^ 2 + 3 * 901 - 2) / 2 ≤ p ∧ p ≤ 901 * (901 + 5) / 2 :=
  ⟨407257, (lucas_prime 407257 5 [2, 2, 2, 3, 71, 239] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_902 : ∃ p : ℕ, Nat.Prime p ∧ (902 ^ 2 + 3 * 902 - 2) / 2 ≤ p ∧ p ≤ 902 * (902 + 5) / 2 :=
  ⟨408169, (lucas_prime 408169 7 [2, 2, 2, 3, 3, 5669] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_903 : ∃ p : ℕ, Nat.Prime p ∧ (903 ^ 2 + 3 * 903 - 2) / 2 ≤ p ∧ p ≤ 903 * (903 + 5) / 2 :=
  ⟨409063, (lucas_prime 409063 3 [2, 3, 79, 863] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_904 : ∃ p : ℕ, Nat.Prime p ∧ (904 ^ 2 + 3 * 904 - 2) / 2 ≤ p ∧ p ≤ 904 * (904 + 5) / 2 :=
  ⟨409967, (lucas_prime 409967 5 [2, 204983] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_905 : ∃ p : ℕ, Nat.Prime p ∧ (905 ^ 2 + 3 * 905 - 2) / 2 ≤ p ∧ p ≤ 905 * (905 + 5) / 2 :=
  ⟨410899, (lucas_prime 410899 3 [2, 3, 68483] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_906 : ∃ p : ℕ, Nat.Prime p ∧ (906 ^ 2 + 3 * 906 - 2) / 2 ≤ p ∧ p ≤ 906 * (906 + 5) / 2 :=
  ⟨411779, (lucas_prime 411779 2 [2, 227, 907] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_907 : ∃ p : ℕ, Nat.Prime p ∧ (907 ^ 2 + 3 * 907 - 2) / 2 ≤ p ∧ p ≤ 907 * (907 + 5) / 2 :=
  ⟨412717, (lucas_prime 412717 2 [2, 2, 3, 163, 211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_908 : ∃ p : ℕ, Nat.Prime p ∧ (908 ^ 2 + 3 * 908 - 2) / 2 ≤ p ∧ p ≤ 908 * (908 + 5) / 2 :=
  ⟨413597, (lucas_prime 413597 2 [2, 2, 103399] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_909 : ∃ p : ℕ, Nat.Prime p ∧ (909 ^ 2 + 3 * 909 - 2) / 2 ≤ p ∧ p ≤ 909 * (909 + 5) / 2 :=
  ⟨414503, (lucas_prime 414503 5 [2, 11, 83, 227] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_910 : ∃ p : ℕ, Nat.Prime p ∧ (910 ^ 2 + 3 * 910 - 2) / 2 ≤ p ∧ p ≤ 910 * (910 + 5) / 2 :=
  ⟨415427, (lucas_prime 415427 2 [2, 11, 23, 821] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_911 : ∃ p : ℕ, Nat.Prime p ∧ (911 ^ 2 + 3 * 911 - 2) / 2 ≤ p ∧ p ≤ 911 * (911 + 5) / 2 :=
  ⟨416333, (lucas_prime 416333 2 [2, 2, 7, 14869] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_912 : ∃ p : ℕ, Nat.Prime p ∧ (912 ^ 2 + 3 * 912 - 2) / 2 ≤ p ∧ p ≤ 912 * (912 + 5) / 2 :=
  ⟨417239, (lucas_prime 417239 7 [2, 229, 911] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_913 : ∃ p : ℕ, Nat.Prime p ∧ (913 ^ 2 + 3 * 913 - 2) / 2 ≤ p ∧ p ≤ 913 * (913 + 5) / 2 :=
  ⟨418157, (lucas_prime 418157 2 [2, 2, 107, 977] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_914 : ∃ p : ℕ, Nat.Prime p ∧ (914 ^ 2 + 3 * 914 - 2) / 2 ≤ p ∧ p ≤ 914 * (914 + 5) / 2 :=
  ⟨419087, (lucas_prime 419087 5 [2, 209543] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_915 : ∃ p : ℕ, Nat.Prime p ∧ (915 ^ 2 + 3 * 915 - 2) / 2 ≤ p ∧ p ≤ 915 * (915 + 5) / 2 :=
  ⟨419999, (lucas_prime 419999 13 [2, 373, 563] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_916 : ∃ p : ℕ, Nat.Prime p ∧ (916 ^ 2 + 3 * 916 - 2) / 2 ≤ p ∧ p ≤ 916 * (916 + 5) / 2 :=
  ⟨420919, (lucas_prime 420919 3 [2, 3, 31, 31, 73] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_917 : ∃ p : ℕ, Nat.Prime p ∧ (917 ^ 2 + 3 * 917 - 2) / 2 ≤ p ∧ p ≤ 917 * (917 + 5) / 2 :=
  ⟨421831, (lucas_prime 421831 3 [2, 3, 3, 5, 43, 109] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_918 : ∃ p : ℕ, Nat.Prime p ∧ (918 ^ 2 + 3 * 918 - 2) / 2 ≤ p ∧ p ≤ 918 * (918 + 5) / 2 :=
  ⟨422749, (lucas_prime 422749 2 [2, 2, 3, 3, 11743] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_919 : ∃ p : ℕ, Nat.Prime p ∧ (919 ^ 2 + 3 * 919 - 2) / 2 ≤ p ∧ p ≤ 919 * (919 + 5) / 2 :=
  ⟨423667, (lucas_prime 423667 2 [2, 3, 3, 23537] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_920 : ∃ p : ℕ, Nat.Prime p ∧ (920 ^ 2 + 3 * 920 - 2) / 2 ≤ p ∧ p ≤ 920 * (920 + 5) / 2 :=
  ⟨424597, (lucas_prime 424597 5 [2, 2, 3, 41, 863] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_921 : ∃ p : ℕ, Nat.Prime p ∧ (921 ^ 2 + 3 * 921 - 2) / 2 ≤ p ∧ p ≤ 921 * (921 + 5) / 2 :=
  ⟨425501, (lucas_prime 425501 3 [2, 2, 5, 5, 5, 23, 37] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_922 : ∃ p : ℕ, Nat.Prime p ∧ (922 ^ 2 + 3 * 922 - 2) / 2 ≤ p ∧ p ≤ 922 * (922 + 5) / 2 :=
  ⟨426427, (lucas_prime 426427 3 [2, 3, 7, 11, 13, 71] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_923 : ∃ p : ℕ, Nat.Prime p ∧ (923 ^ 2 + 3 * 923 - 2) / 2 ≤ p ∧ p ≤ 923 * (923 + 5) / 2 :=
  ⟨427351, (lucas_prime 427351 3 [2, 3, 5, 5, 7, 11, 37] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_924 : ∃ p : ℕ, Nat.Prime p ∧ (924 ^ 2 + 3 * 924 - 2) / 2 ≤ p ∧ p ≤ 924 * (924 + 5) / 2 :=
  ⟨428273, (lucas_prime 428273 3 [2, 2, 2, 2, 13, 29, 71] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_925 : ∃ p : ℕ, Nat.Prime p ∧ (925 ^ 2 + 3 * 925 - 2) / 2 ≤ p ∧ p ≤ 925 * (925 + 5) / 2 :=
  ⟨429211, (lucas_prime 429211 2 [2, 3, 3, 5, 19, 251] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_926 : ∃ p : ℕ, Nat.Prime p ∧ (926 ^ 2 + 3 * 926 - 2) / 2 ≤ p ∧ p ≤ 926 * (926 + 5) / 2 :=
  ⟨430139, (lucas_prime 430139 2 [2, 431, 499] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_927 : ∃ p : ℕ, Nat.Prime p ∧ (927 ^ 2 + 3 * 927 - 2) / 2 ≤ p ∧ p ≤ 927 * (927 + 5) / 2 :=
  ⟨431063, (lucas_prime 431063 5 [2, 215531] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_928 : ∃ p : ℕ, Nat.Prime p ∧ (928 ^ 2 + 3 * 928 - 2) / 2 ≤ p ∧ p ≤ 928 * (928 + 5) / 2 :=
  ⟨431983, (lucas_prime 431983 5 [2, 3, 3, 103, 233] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_929 : ∃ p : ℕ, Nat.Prime p ∧ (929 ^ 2 + 3 * 929 - 2) / 2 ≤ p ∧ p ≤ 929 * (929 + 5) / 2 :=
  ⟨432923, (lucas_prime 432923 2 [2, 7, 17, 17, 107] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_930 : ∃ p : ℕ, Nat.Prime p ∧ (930 ^ 2 + 3 * 930 - 2) / 2 ≤ p ∧ p ≤ 930 * (930 + 5) / 2 :=
  ⟨433847, (lucas_prime 433847 5 [2, 7, 7, 19, 233] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_931 : ∃ p : ℕ, Nat.Prime p ∧ (931 ^ 2 + 3 * 931 - 2) / 2 ≤ p ∧ p ≤ 931 * (931 + 5) / 2 :=
  ⟨434783, (lucas_prime 434783 5 [2, 149, 1459] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_932 : ∃ p : ℕ, Nat.Prime p ∧ (932 ^ 2 + 3 * 932 - 2) / 2 ≤ p ∧ p ≤ 932 * (932 + 5) / 2 :=
  ⟨435709, (lucas_prime 435709 10 [2, 2, 3, 3, 7, 7, 13, 19] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_933 : ∃ p : ℕ, Nat.Prime p ∧ (933 ^ 2 + 3 * 933 - 2) / 2 ≤ p ∧ p ≤ 933 * (933 + 5) / 2 :=
  ⟨436649, (lucas_prime 436649 3 [2, 2, 2, 54581] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_934 : ∃ p : ℕ, Nat.Prime p ∧ (934 ^ 2 + 3 * 934 - 2) / 2 ≤ p ∧ p ≤ 934 * (934 + 5) / 2 :=
  ⟨437587, (lucas_prime 437587 2 [2, 3, 72931] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_935 : ∃ p : ℕ, Nat.Prime p ∧ (935 ^ 2 + 3 * 935 - 2) / 2 ≤ p ∧ p ≤ 935 * (935 + 5) / 2 :=
  ⟨438517, (lucas_prime 438517 5 [2, 2, 3, 3, 13, 937] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_936 : ∃ p : ℕ, Nat.Prime p ∧ (936 ^ 2 + 3 * 936 - 2) / 2 ≤ p ∧ p ≤ 936 * (936 + 5) / 2 :=
  ⟨439459, (lucas_prime 439459 10 [2, 3, 73243] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_937 : ∃ p : ℕ, Nat.Prime p ∧ (937 ^ 2 + 3 * 937 - 2) / 2 ≤ p ∧ p ≤ 937 * (937 + 5) / 2 :=
  ⟨440389, (lucas_prime 440389 2 [2, 2, 3, 3, 13, 941] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_938 : ∃ p : ℕ, Nat.Prime p ∧ (938 ^ 2 + 3 * 938 - 2) / 2 ≤ p ∧ p ≤ 938 * (938 + 5) / 2 :=
  ⟨441349, (lucas_prime 441349 6 [2, 2, 3, 36779] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_939 : ∃ p : ℕ, Nat.Prime p ∧ (939 ^ 2 + 3 * 939 - 2) / 2 ≤ p ∧ p ≤ 939 * (939 + 5) / 2 :=
  ⟨442271, (lucas_prime 442271 7 [2, 5, 47, 941] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_940 : ∃ p : ℕ, Nat.Prime p ∧ (940 ^ 2 + 3 * 940 - 2) / 2 ≤ p ∧ p ≤ 940 * (940 + 5) / 2 :=
  ⟨443221, (lucas_prime 443221 6 [2, 2, 3, 5, 83, 89] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_941 : ∃ p : ℕ, Nat.Prime p ∧ (941 ^ 2 + 3 * 941 - 2) / 2 ≤ p ∧ p ≤ 941 * (941 + 5) / 2 :=
  ⟨444151, (lucas_prime 444151 3 [2, 3, 3, 3, 5, 5, 7, 47] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_942 : ∃ p : ℕ, Nat.Prime p ∧ (942 ^ 2 + 3 * 942 - 2) / 2 ≤ p ∧ p ≤ 942 * (942 + 5) / 2 :=
  ⟨445097, (lucas_prime 445097 3 [2, 2, 2, 23, 41, 59] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_943 : ∃ p : ℕ, Nat.Prime p ∧ (943 ^ 2 + 3 * 943 - 2) / 2 ≤ p ∧ p ≤ 943 * (943 + 5) / 2 :=
  ⟨446041, (lucas_prime 446041 11 [2, 2, 2, 3, 3, 3, 5, 7, 59] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_944 : ∃ p : ℕ, Nat.Prime p ∧ (944 ^ 2 + 3 * 944 - 2) / 2 ≤ p ∧ p ≤ 944 * (944 + 5) / 2 :=
  ⟨446983, (lucas_prime 446983 3 [2, 3, 23, 41, 79] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_945 : ∃ p : ℕ, Nat.Prime p ∧ (945 ^ 2 + 3 * 945 - 2) / 2 ≤ p ∧ p ≤ 945 * (945 + 5) / 2 :=
  ⟨447943, (lucas_prime 447943 3 [2, 3, 11, 11, 617] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_946 : ∃ p : ℕ, Nat.Prime p ∧ (946 ^ 2 + 3 * 946 - 2) / 2 ≤ p ∧ p ≤ 946 * (946 + 5) / 2 :=
  ⟨448879, (lucas_prime 448879 6 [2, 3, 79, 947] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_947 : ∃ p : ℕ, Nat.Prime p ∧ (947 ^ 2 + 3 * 947 - 2) / 2 ≤ p ∧ p ≤ 947 * (947 + 5) / 2 :=
  ⟨449833, (lucas_prime 449833 5 [2, 2, 2, 3, 18743] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_948 : ∃ p : ℕ, Nat.Prime p ∧ (948 ^ 2 + 3 * 948 - 2) / 2 ≤ p ∧ p ≤ 948 * (948 + 5) / 2 :=
  ⟨450787, (lucas_prime 450787 3 [2, 3, 7, 10733] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_949 : ∃ p : ℕ, Nat.Prime p ∧ (949 ^ 2 + 3 * 949 - 2) / 2 ≤ p ∧ p ≤ 949 * (949 + 5) / 2 :=
  ⟨451723, (lucas_prime 451723 5 [2, 3, 79, 953] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_950 : ∃ p : ℕ, Nat.Prime p ∧ (950 ^ 2 + 3 * 950 - 2) / 2 ≤ p ∧ p ≤ 950 * (950 + 5) / 2 :=
  ⟨452687, (lucas_prime 452687 11 [2, 13, 23, 757] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_951 : ∃ p : ℕ, Nat.Prime p ∧ (951 ^ 2 + 3 * 951 - 2) / 2 ≤ p ∧ p ≤ 951 * (951 + 5) / 2 :=
  ⟨453631, (lucas_prime 453631 3 [2, 3, 5, 15121] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_952 : ∃ p : ℕ, Nat.Prime p ∧ (952 ^ 2 + 3 * 952 - 2) / 2 ≤ p ∧ p ≤ 952 * (952 + 5) / 2 :=
  ⟨454579, (lucas_prime 454579 2 [2, 3, 239, 317] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_953 : ∃ p : ℕ, Nat.Prime p ∧ (953 ^ 2 + 3 * 953 - 2) / 2 ≤ p ∧ p ≤ 953 * (953 + 5) / 2 :=
  ⟨455537, (lucas_prime 455537 3 [2, 2, 2, 2, 71, 401] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_954 : ∃ p : ℕ, Nat.Prime p ∧ (954 ^ 2 + 3 * 954 - 2) / 2 ≤ p ∧ p ≤ 954 * (954 + 5) / 2 :=
  ⟨456499, (lucas_prime 456499 2 [2, 3, 3, 7, 3623] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_955 : ∃ p : ℕ, Nat.Prime p ∧ (955 ^ 2 + 3 * 955 - 2) / 2 ≤ p ∧ p ≤ 955 * (955 + 5) / 2 :=
  ⟨457459, (lucas_prime 457459 2 [2, 3, 76243] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_956 : ∃ p : ℕ, Nat.Prime p ∧ (956 ^ 2 + 3 * 956 - 2) / 2 ≤ p ∧ p ≤ 956 * (956 + 5) / 2 :=
  ⟨458401, (lucas_prime 458401 7 [2, 2, 2, 2, 2, 3, 5, 5, 191] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_957 : ∃ p : ℕ, Nat.Prime p ∧ (957 ^ 2 + 3 * 957 - 2) / 2 ≤ p ∧ p ≤ 957 * (957 + 5) / 2 :=
  ⟨459373, (lucas_prime 459373 2 [2, 2, 3, 38281] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_958 : ∃ p : ℕ, Nat.Prime p ∧ (958 ^ 2 + 3 * 958 - 2) / 2 ≤ p ∧ p ≤ 958 * (958 + 5) / 2 :=
  ⟨460337, (lucas_prime 460337 3 [2, 2, 2, 2, 28771] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_959 : ∃ p : ℕ, Nat.Prime p ∧ (959 ^ 2 + 3 * 959 - 2) / 2 ≤ p ∧ p ≤ 959 * (959 + 5) / 2 :=
  ⟨461297, (lucas_prime 461297 5 [2, 2, 2, 2, 11, 2621] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_960 : ∃ p : ℕ, Nat.Prime p ∧ (960 ^ 2 + 3 * 960 - 2) / 2 ≤ p ∧ p ≤ 960 * (960 + 5) / 2 :=
  ⟨462239, (lucas_prime 462239 7 [2, 7, 137, 241] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_961 : ∃ p : ℕ, Nat.Prime p ∧ (961 ^ 2 + 3 * 961 - 2) / 2 ≤ p ∧ p ≤ 961 * (961 + 5) / 2 :=
  ⟨463207, (lucas_prime 463207 3 [2, 3, 77201] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_962 : ∃ p : ℕ, Nat.Prime p ∧ (962 ^ 2 + 3 * 962 - 2) / 2 ≤ p ∧ p ≤ 962 * (962 + 5) / 2 :=
  ⟨464171, (lucas_prime 464171 2 [2, 5, 7, 19, 349] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_963 : ∃ p : ℕ, Nat.Prime p ∧ (963 ^ 2 + 3 * 963 - 2) / 2 ≤ p ∧ p ≤ 963 * (963 + 5) / 2 :=
  ⟨465133, (lucas_prime 465133 5 [2, 2, 3, 83, 467] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_964 : ∃ p : ℕ, Nat.Prime p ∧ (964 ^ 2 + 3 * 964 - 2) / 2 ≤ p ∧ p ≤ 964 * (964 + 5) / 2 :=
  ⟨466121, (lucas_prime 466121 6 [2, 2, 2, 5, 43, 271] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_965 : ∃ p : ℕ, Nat.Prime p ∧ (965 ^ 2 + 3 * 965 - 2) / 2 ≤ p ∧ p ≤ 965 * (965 + 5) / 2 :=
  ⟨467063, (lucas_prime 467063 5 [2, 347, 673] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_966 : ∃ p : ℕ, Nat.Prime p ∧ (966 ^ 2 + 3 * 966 - 2) / 2 ≤ p ∧ p ≤ 966 * (966 + 5) / 2 :=
  ⟨468029, (lucas_prime 468029 2 [2, 2, 11, 11, 967] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_967 : ∃ p : ℕ, Nat.Prime p ∧ (967 ^ 2 + 3 * 967 - 2) / 2 ≤ p ∧ p ≤ 967 * (967 + 5) / 2 :=
  ⟨469009, (lucas_prime 469009 11 [2, 2, 2, 2, 3, 3, 3257] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_968 : ∃ p : ℕ, Nat.Prime p ∧ (968 ^ 2 + 3 * 968 - 2) / 2 ≤ p ∧ p ≤ 968 * (968 + 5) / 2 :=
  ⟨469969, (lucas_prime 469969 13 [2, 2, 2, 2, 3, 9791] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_969 : ∃ p : ℕ, Nat.Prime p ∧ (969 ^ 2 + 3 * 969 - 2) / 2 ≤ p ∧ p ≤ 969 * (969 + 5) / 2 :=
  ⟨470933, (lucas_prime 470933 2 [2, 2, 7, 11, 11, 139] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_970 : ∃ p : ℕ, Nat.Prime p ∧ (970 ^ 2 + 3 * 970 - 2) / 2 ≤ p ∧ p ≤ 970 * (970 + 5) / 2 :=
  ⟨471907, (lucas_prime 471907 2 [2, 3, 3, 3, 3, 3, 971] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩

private theorem block_821_845 (j : ℕ) (hlo : 821 ≤ j) (hhi : j ≤ 845) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
  · exact exists_821
  · exact exists_822
  · exact exists_823
  · exact exists_824
  · exact exists_825
  · exact exists_826
  · exact exists_827
  · exact exists_828
  · exact exists_829
  · exact exists_830
  · exact exists_831
  · exact exists_832
  · exact exists_833
  · exact exists_834
  · exact exists_835
  · exact exists_836
  · exact exists_837
  · exact exists_838
  · exact exists_839
  · exact exists_840
  · exact exists_841
  · exact exists_842
  · exact exists_843
  · exact exists_844
  · exact exists_845
private theorem block_846_870 (j : ℕ) (hlo : 846 ≤ j) (hhi : j ≤ 870) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
  · exact exists_846
  · exact exists_847
  · exact exists_848
  · exact exists_849
  · exact exists_850
  · exact exists_851
  · exact exists_852
  · exact exists_853
  · exact exists_854
  · exact exists_855
  · exact exists_856
  · exact exists_857
  · exact exists_858
  · exact exists_859
  · exact exists_860
  · exact exists_861
  · exact exists_862
  · exact exists_863
  · exact exists_864
  · exact exists_865
  · exact exists_866
  · exact exists_867
  · exact exists_868
  · exact exists_869
  · exact exists_870
private theorem block_871_895 (j : ℕ) (hlo : 871 ≤ j) (hhi : j ≤ 895) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
  · exact exists_871
  · exact exists_872
  · exact exists_873
  · exact exists_874
  · exact exists_875
  · exact exists_876
  · exact exists_877
  · exact exists_878
  · exact exists_879
  · exact exists_880
  · exact exists_881
  · exact exists_882
  · exact exists_883
  · exact exists_884
  · exact exists_885
  · exact exists_886
  · exact exists_887
  · exact exists_888
  · exact exists_889
  · exact exists_890
  · exact exists_891
  · exact exists_892
  · exact exists_893
  · exact exists_894
  · exact exists_895
private theorem block_896_920 (j : ℕ) (hlo : 896 ≤ j) (hhi : j ≤ 920) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
  · exact exists_896
  · exact exists_897
  · exact exists_898
  · exact exists_899
  · exact exists_900
  · exact exists_901
  · exact exists_902
  · exact exists_903
  · exact exists_904
  · exact exists_905
  · exact exists_906
  · exact exists_907
  · exact exists_908
  · exact exists_909
  · exact exists_910
  · exact exists_911
  · exact exists_912
  · exact exists_913
  · exact exists_914
  · exact exists_915
  · exact exists_916
  · exact exists_917
  · exact exists_918
  · exact exists_919
  · exact exists_920
private theorem block_921_945 (j : ℕ) (hlo : 921 ≤ j) (hhi : j ≤ 945) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
  · exact exists_921
  · exact exists_922
  · exact exists_923
  · exact exists_924
  · exact exists_925
  · exact exists_926
  · exact exists_927
  · exact exists_928
  · exact exists_929
  · exact exists_930
  · exact exists_931
  · exact exists_932
  · exact exists_933
  · exact exists_934
  · exact exists_935
  · exact exists_936
  · exact exists_937
  · exact exists_938
  · exact exists_939
  · exact exists_940
  · exact exists_941
  · exact exists_942
  · exact exists_943
  · exact exists_944
  · exact exists_945
private theorem block_946_970 (j : ℕ) (hlo : 946 ≤ j) (hhi : j ≤ 970) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
  · exact exists_946
  · exact exists_947
  · exact exists_948
  · exact exists_949
  · exact exists_950
  · exact exists_951
  · exact exists_952
  · exact exists_953
  · exact exists_954
  · exact exists_955
  · exact exists_956
  · exact exists_957
  · exact exists_958
  · exact exists_959
  · exact exists_960
  · exact exists_961
  · exact exists_962
  · exact exists_963
  · exact exists_964
  · exact exists_965
  · exact exists_966
  · exact exists_967
  · exact exists_968
  · exact exists_969
  · exact exists_970

private theorem of_range (j : ℕ) (hlo : 821 ≤ j) (hN : j ≤ 970) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  rcases Nat.lt_or_ge j 846 with h846 | h846
  · exact block_821_845 j hlo (Nat.lt_succ_iff.mp h846)
  rcases Nat.lt_or_ge j 871 with h871 | h871
  · exact block_846_870 j h846 (Nat.lt_succ_iff.mp h871)
  rcases Nat.lt_or_ge j 896 with h896 | h896
  · exact block_871_895 j h871 (Nat.lt_succ_iff.mp h896)
  rcases Nat.lt_or_ge j 921 with h921 | h921
  · exact block_896_920 j h896 (Nat.lt_succ_iff.mp h921)
  rcases Nat.lt_or_ge j 946 with h946 | h946
  · exact block_921_945 j h921 (Nat.lt_succ_iff.mp h946)
  exact block_946_970 j h946 hN

def H1 : Prop := ∀ j : ℕ, 820 < j → j ≤ 970 → ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2

def H2 : Prop := ∀ j : ℕ, 970 < j → ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2

theorem H1_holds : H1 := by
  intro j hlo hhi
  have hl : 821 ≤ j := by omega
  exact of_range j hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a309121_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 j hlo
  by_cases hle : j ≤ 970
  · exact h1 j hlo hle
  · exact h2 j (by omega)

end OMA.R_oeis_a309121_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
