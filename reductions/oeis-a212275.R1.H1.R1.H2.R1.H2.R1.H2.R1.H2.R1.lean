import OMAReductions.R_oeis_a212275_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a212275.R1.H1.R1.H2.R1.H2.R1.H2.R1 at c = 1000 (cases in [851, 1000]). -/

namespace OMA.R_oeis_a212275_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_851 (hc : 851 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 851 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_852 (hc : 852 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 852 ^ 2 * t ^ 2 + 1) :=
  ⟨15, by norm_num, (lucas_prime 653313601 7 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 71, 71] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_853 (hc : 853 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 853 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_854 (hc : 854 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 854 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, (lucas_prime 72931601 3 [2, 2, 2, 2, 5, 5, 7, 7, 61, 61] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_855 (hc : 855 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 855 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_856 (hc : 856 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 856 ^ 2 * t ^ 2 + 1) :=
  ⟨13, by norm_num, (lucas_prime 495329537 3 [2, 2, 2, 2, 2, 2, 2, 2, 13, 13, 107, 107] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_857 (hc : 857 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 857 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_858 (hc : 858 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 858 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 2944657 5 [2, 2, 2, 2, 3, 3, 11, 11, 13, 13] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_859 (hc : 859 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 859 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_860 (hc : 860 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 860 ^ 2 * t ^ 2 + 1) :=
  ⟨9, by norm_num, (lucas_prime 239630401 21 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 43, 43] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_861 (hc : 861 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 861 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_862 (hc : 862 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 862 ^ 2 * t ^ 2 + 1) :=
  ⟨9, by norm_num, (lucas_prime 240746257 5 [2, 2, 2, 2, 3, 3, 3, 3, 431, 431] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_863 (hc : 863 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 863 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_864 (hc : 864 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 864 ^ 2 * t ^ 2 + 1) :=
  ⟨7, by norm_num, (lucas_prime 146313217 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 7, 7] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_865 (hc : 865 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 865 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_866 (hc : 866 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 866 ^ 2 * t ^ 2 + 1) :=
  ⟨10, by norm_num, (lucas_prime 299982401 3 [2, 2, 2, 2, 2, 2, 5, 5, 433, 433] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_867 (hc : 867 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 867 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_868 (hc : 868 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 868 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 3013697 3 [2, 2, 2, 2, 2, 2, 7, 7, 31, 31] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_869 (hc : 869 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 869 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_870 (hc : 870 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 870 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 12110401 11 [2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 29, 29] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_871 (hc : 871 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 871 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_872 (hc : 872 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 872 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, (lucas_prime 76038401 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 109, 109] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_873 (hc : 873 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 873 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_874 (hc : 874 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 874 ^ 2 * t ^ 2 + 1) :=
  ⟨8, by norm_num, (lucas_prime 195552257 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 19, 19, 23, 23] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_875 (hc : 875 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 875 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_876 (hc : 876 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 876 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 12278017 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 73, 73] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_877 (hc : 877 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 877 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_878 (hc : 878 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 878 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 3083537 3 [2, 2, 2, 2, 439, 439] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_879 (hc : 879 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 879 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_880 (hc : 880 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 880 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 12390401 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 11, 11] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_881 (hc : 881 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 881 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_882 (hc : 882 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 882 ^ 2 * t ^ 2 + 1) :=
  ⟨20, by norm_num, (lucas_prime 1244678401 11 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 7, 7, 7, 7] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_883 (hc : 883 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 883 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_884 (hc : 884 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 884 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 12503297 3 [2, 2, 2, 2, 2, 2, 2, 2, 13, 13, 17, 17] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_885 (hc : 885 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 885 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_886 (hc : 886 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 886 ^ 2 * t ^ 2 + 1) :=
  ⟨7, by norm_num, (lucas_prime 153859217 3 [2, 2, 2, 2, 7, 7, 443, 443] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_887 (hc : 887 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 887 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_888 (hc : 888 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 888 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, (lucas_prime 78854401 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 37, 37] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_889 (hc : 889 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 889 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_890 (hc : 890 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 890 ^ 2 * t ^ 2 + 1) :=
  ⟨3, by norm_num, (lucas_prime 28515601 19 [2, 2, 2, 2, 3, 3, 5, 5, 89, 89] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_891 (hc : 891 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 891 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_892 (hc : 892 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 892 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 3182657 3 [2, 2, 2, 2, 2, 2, 223, 223] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_893 (hc : 893 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 893 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_894 (hc : 894 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 894 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, (lucas_prime 79923601 11 [2, 2, 2, 2, 3, 3, 5, 5, 149, 149] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_895 (hc : 895 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 895 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_896 (hc : 896 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 896 ^ 2 * t ^ 2 + 1) :=
  ⟨15, by norm_num, (lucas_prime 722534401 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 7, 7] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_897 (hc : 897 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 897 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_898 (hc : 898 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 898 ^ 2 * t ^ 2 + 1) :=
  ⟨15, by norm_num, (lucas_prime 725763601 11 [2, 2, 2, 2, 3, 3, 5, 5, 449, 449] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_899 (hc : 899 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 899 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_900 (hc : 900 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 900 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, (lucas_prime 81000001 14 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_901 (hc : 901 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 901 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_902 (hc : 902 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 902 ^ 2 * t ^ 2 + 1) :=
  ⟨4, by norm_num, (lucas_prime 52070657 3 [2, 2, 2, 2, 2, 2, 2, 2, 11, 11, 41, 41] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_903 (hc : 903 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 903 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_904 (hc : 904 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 904 ^ 2 * t ^ 2 + 1) :=
  ⟨3, by norm_num, (lucas_prime 29419777 10 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 113, 113] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_905 (hc : 905 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 905 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_906 (hc : 906 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 906 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 13133377 5 [2, 2, 2, 2, 2, 2, 3, 3, 151, 151] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_907 (hc : 907 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 907 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_908 (hc : 908 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 908 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 3297857 3 [2, 2, 2, 2, 2, 2, 227, 227] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_909 (hc : 909 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 909 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_910 (hc : 910 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 910 ^ 2 * t ^ 2 + 1) :=
  ⟨8, by norm_num, (lucas_prime 211993601 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 7, 7, 13, 13] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_911 (hc : 911 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 911 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_912 (hc : 912 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 912 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 3326977 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 19, 19] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_913 (hc : 913 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 913 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_914 (hc : 914 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 914 ^ 2 * t ^ 2 + 1) :=
  ⟨10, by norm_num, (lucas_prime 334158401 3 [2, 2, 2, 2, 2, 2, 5, 5, 457, 457] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_915 (hc : 915 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 915 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_916 (hc : 916 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 916 ^ 2 * t ^ 2 + 1) :=
  ⟨10, by norm_num, (lucas_prime 335622401 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 229, 229] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_917 (hc : 917 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 917 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_918 (hc : 918 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 918 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, (lucas_prime 84272401 13 [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 5, 5, 17, 17] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_919 (hc : 919 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 919 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_920 (hc : 920 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 920 ^ 2 * t ^ 2 + 1) :=
  ⟨7, by norm_num, (lucas_prime 165894401 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 7, 7, 23, 23] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_921 (hc : 921 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 921 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_922 (hc : 922 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 922 ^ 2 * t ^ 2 + 1) :=
  ⟨29, by norm_num, (lucas_prime 2859682577 3 [2, 2, 2, 2, 29, 29, 461, 461] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_923 (hc : 923 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 923 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_924 (hc : 924 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 924 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, (lucas_prime 85377601 19 [2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 7, 7, 11, 11] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_925 (hc : 925 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 925 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_926 (hc : 926 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 926 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, (lucas_prime 85747601 6 [2, 2, 2, 2, 5, 5, 463, 463] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_927 (hc : 927 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 927 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_928 (hc : 928 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 928 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, (lucas_prime 86118401 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 29, 29] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_929 (hc : 929 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 929 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_930 (hc : 930 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 930 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 3459601 13 [2, 2, 2, 2, 3, 3, 5, 5, 31, 31] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_931 (hc : 931 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 931 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_932 (hc : 932 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 932 ^ 2 * t ^ 2 + 1) :=
  ⟨4, by norm_num, (lucas_prime 55591937 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 233, 233] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_933 (hc : 933 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 933 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_934 (hc : 934 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 934 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, (lucas_prime 87235601 3 [2, 2, 2, 2, 5, 5, 467, 467] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_935 (hc : 935 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 935 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_936 (hc : 936 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 936 ^ 2 * t ^ 2 + 1) :=
  ⟨10, by norm_num, (lucas_prime 350438401 14 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 13, 13] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_937 (hc : 937 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 937 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_938 (hc : 938 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 938 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 3519377 3 [2, 2, 2, 2, 7, 7, 67, 67] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_939 (hc : 939 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 939 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_940 (hc : 940 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 940 ^ 2 * t ^ 2 + 1) :=
  ⟨4, by norm_num, (lucas_prime 56550401 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 47, 47] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_941 (hc : 941 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 941 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_942 (hc : 942 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 942 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 3549457 11 [2, 2, 2, 2, 3, 3, 157, 157] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_943 (hc : 943 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 943 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_944 (hc : 944 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 944 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 14258177 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 59, 59] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_945 (hc : 945 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 945 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_946 (hc : 946 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 946 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 14318657 3 [2, 2, 2, 2, 2, 2, 11, 11, 43, 43] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_947 (hc : 947 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 947 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_948 (hc : 948 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 948 ^ 2 * t ^ 2 + 1) :=
  ⟨14, by norm_num, (lucas_prime 704583937 10 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 7, 79, 79] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_949 (hc : 949 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 949 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_950 (hc : 950 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 950 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 14440001 3 [2, 2, 2, 2, 2, 2, 5, 5, 5, 5, 19, 19] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_951 (hc : 951 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 951 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_952 (hc : 952 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 952 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, (lucas_prime 90630401 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 7, 7, 17, 17] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_953 (hc : 953 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 953 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_954 (hc : 954 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 954 ^ 2 * t ^ 2 + 1) :=
  ⟨3, by norm_num, (lucas_prime 32764177 5 [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 53, 53] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_955 (hc : 955 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 955 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_956 (hc : 956 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 956 ^ 2 * t ^ 2 + 1) :=
  ⟨10, by norm_num, (lucas_prime 365574401 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 239, 239] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_957 (hc : 957 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 957 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_958 (hc : 958 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 958 ^ 2 * t ^ 2 + 1) :=
  ⟨19, by norm_num, (lucas_prime 1325251217 3 [2, 2, 2, 2, 19, 19, 479, 479] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_959 (hc : 959 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 959 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_960 (hc : 960 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 960 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 3686401 14 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_961 (hc : 961 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 961 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_962 (hc : 962 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 962 ^ 2 * t ^ 2 + 1) :=
  ⟨9, by norm_num, (lucas_prime 299843857 10 [2, 2, 2, 2, 3, 3, 3, 3, 13, 13, 37, 37] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_963 (hc : 963 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 963 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_964 (hc : 964 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 964 ^ 2 * t ^ 2 + 1) :=
  ⟨12, by norm_num, (lucas_prime 535274497 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 241, 241] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_965 (hc : 965 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 965 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_966 (hc : 966 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 966 ^ 2 * t ^ 2 + 1) :=
  ⟨37, by norm_num, (lucas_prime 5109962257 10 [2, 2, 2, 2, 3, 3, 7, 7, 23, 23, 37, 37] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_967 (hc : 967 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 967 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_968 (hc : 968 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 968 ^ 2 * t ^ 2 + 1) :=
  ⟨4, by norm_num, (lucas_prime 59969537 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 11, 11, 11] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_969 (hc : 969 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 969 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_970 (hc : 970 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 970 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 3763601 3 [2, 2, 2, 2, 5, 5, 97, 97] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_971 (hc : 971 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 971 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_972 (hc : 972 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 972 ^ 2 * t ^ 2 + 1) :=
  ⟨11, by norm_num, (lucas_prime 457275457 5 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 11, 11] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_973 (hc : 973 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 973 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_974 (hc : 974 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 974 ^ 2 * t ^ 2 + 1) :=
  ⟨8, by norm_num, (lucas_prime 242861057 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 487, 487] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_975 (hc : 975 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 975 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_976 (hc : 976 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 976 ^ 2 * t ^ 2 + 1) :=
  ⟨3, by norm_num, (lucas_prime 34292737 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 61, 61] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_977 (hc : 977 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 977 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_978 (hc : 978 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 978 ^ 2 * t ^ 2 + 1) :=
  ⟨9, by norm_num, (lucas_prime 309900817 5 [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 163, 163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_979 (hc : 979 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 979 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_980 (hc : 980 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 980 ^ 2 * t ^ 2 + 1) :=
  ⟨3, by norm_num, (lucas_prime 34574401 17 [2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 7, 7, 7, 7] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_981 (hc : 981 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 981 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_982 (hc : 982 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 982 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 3857297 3 [2, 2, 2, 2, 491, 491] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_983 (hc : 983 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 983 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_984 (hc : 984 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 984 ^ 2 * t ^ 2 + 1) :=
  ⟨8, by norm_num, (lucas_prime 247873537 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 41, 41] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_985 (hc : 985 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 985 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_986 (hc : 986 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 986 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, (lucas_prime 97219601 6 [2, 2, 2, 2, 5, 5, 17, 17, 29, 29] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_987 (hc : 987 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 987 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_988 (hc : 988 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 988 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, (lucas_prime 97614401 7 [2, 2, 2, 2, 2, 2, 5, 5, 13, 13, 19, 19] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_989 (hc : 989 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 989 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_990 (hc : 990 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 990 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, (lucas_prime 3920401 17 [2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 11, 11] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_991 (hc : 991 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 991 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_992 (hc : 992 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 992 ^ 2 * t ^ 2 + 1) :=
  ⟨9, by norm_num, (lucas_prime 318836737 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 31, 31] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_993 (hc : 993 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 993 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_994 (hc : 994 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 994 ^ 2 * t ^ 2 + 1) :=
  ⟨3, by norm_num, (lucas_prime 35569297 5 [2, 2, 2, 2, 3, 3, 7, 7, 71, 71] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_995 (hc : 995 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 995 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_996 (hc : 996 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 996 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, (lucas_prime 15872257 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 83, 83] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_997 (hc : 997 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 997 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_998 (hc : 998 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 998 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, (lucas_prime 99600401 7 [2, 2, 2, 2, 5, 5, 499, 499] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_999 (hc : 999 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 999 ^ 2 * t ^ 2 + 1) :=
  absurd hc (by decide)
private theorem exists_1000 (hc : 1000 % 2 = 0) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 1000 ^ 2 * t ^ 2 + 1) :=
  ⟨6, by norm_num, (lucas_prime 144000001 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 5, 5, 5, 5] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩

private theorem block_851_875 (c : ℕ) (hlo : 851 ≤ c) (hhi : c ≤ 875) (h0 : c % 2 = 0) :
    ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1) := by
  interval_cases c
  · exact exists_851 h0
  · exact exists_852 h0
  · exact exists_853 h0
  · exact exists_854 h0
  · exact exists_855 h0
  · exact exists_856 h0
  · exact exists_857 h0
  · exact exists_858 h0
  · exact exists_859 h0
  · exact exists_860 h0
  · exact exists_861 h0
  · exact exists_862 h0
  · exact exists_863 h0
  · exact exists_864 h0
  · exact exists_865 h0
  · exact exists_866 h0
  · exact exists_867 h0
  · exact exists_868 h0
  · exact exists_869 h0
  · exact exists_870 h0
  · exact exists_871 h0
  · exact exists_872 h0
  · exact exists_873 h0
  · exact exists_874 h0
  · exact exists_875 h0
private theorem block_876_900 (c : ℕ) (hlo : 876 ≤ c) (hhi : c ≤ 900) (h0 : c % 2 = 0) :
    ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1) := by
  interval_cases c
  · exact exists_876 h0
  · exact exists_877 h0
  · exact exists_878 h0
  · exact exists_879 h0
  · exact exists_880 h0
  · exact exists_881 h0
  · exact exists_882 h0
  · exact exists_883 h0
  · exact exists_884 h0
  · exact exists_885 h0
  · exact exists_886 h0
  · exact exists_887 h0
  · exact exists_888 h0
  · exact exists_889 h0
  · exact exists_890 h0
  · exact exists_891 h0
  · exact exists_892 h0
  · exact exists_893 h0
  · exact exists_894 h0
  · exact exists_895 h0
  · exact exists_896 h0
  · exact exists_897 h0
  · exact exists_898 h0
  · exact exists_899 h0
  · exact exists_900 h0
private theorem block_901_925 (c : ℕ) (hlo : 901 ≤ c) (hhi : c ≤ 925) (h0 : c % 2 = 0) :
    ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1) := by
  interval_cases c
  · exact exists_901 h0
  · exact exists_902 h0
  · exact exists_903 h0
  · exact exists_904 h0
  · exact exists_905 h0
  · exact exists_906 h0
  · exact exists_907 h0
  · exact exists_908 h0
  · exact exists_909 h0
  · exact exists_910 h0
  · exact exists_911 h0
  · exact exists_912 h0
  · exact exists_913 h0
  · exact exists_914 h0
  · exact exists_915 h0
  · exact exists_916 h0
  · exact exists_917 h0
  · exact exists_918 h0
  · exact exists_919 h0
  · exact exists_920 h0
  · exact exists_921 h0
  · exact exists_922 h0
  · exact exists_923 h0
  · exact exists_924 h0
  · exact exists_925 h0
private theorem block_926_950 (c : ℕ) (hlo : 926 ≤ c) (hhi : c ≤ 950) (h0 : c % 2 = 0) :
    ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1) := by
  interval_cases c
  · exact exists_926 h0
  · exact exists_927 h0
  · exact exists_928 h0
  · exact exists_929 h0
  · exact exists_930 h0
  · exact exists_931 h0
  · exact exists_932 h0
  · exact exists_933 h0
  · exact exists_934 h0
  · exact exists_935 h0
  · exact exists_936 h0
  · exact exists_937 h0
  · exact exists_938 h0
  · exact exists_939 h0
  · exact exists_940 h0
  · exact exists_941 h0
  · exact exists_942 h0
  · exact exists_943 h0
  · exact exists_944 h0
  · exact exists_945 h0
  · exact exists_946 h0
  · exact exists_947 h0
  · exact exists_948 h0
  · exact exists_949 h0
  · exact exists_950 h0
private theorem block_951_975 (c : ℕ) (hlo : 951 ≤ c) (hhi : c ≤ 975) (h0 : c % 2 = 0) :
    ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1) := by
  interval_cases c
  · exact exists_951 h0
  · exact exists_952 h0
  · exact exists_953 h0
  · exact exists_954 h0
  · exact exists_955 h0
  · exact exists_956 h0
  · exact exists_957 h0
  · exact exists_958 h0
  · exact exists_959 h0
  · exact exists_960 h0
  · exact exists_961 h0
  · exact exists_962 h0
  · exact exists_963 h0
  · exact exists_964 h0
  · exact exists_965 h0
  · exact exists_966 h0
  · exact exists_967 h0
  · exact exists_968 h0
  · exact exists_969 h0
  · exact exists_970 h0
  · exact exists_971 h0
  · exact exists_972 h0
  · exact exists_973 h0
  · exact exists_974 h0
  · exact exists_975 h0
private theorem block_976_1000 (c : ℕ) (hlo : 976 ≤ c) (hhi : c ≤ 1000) (h0 : c % 2 = 0) :
    ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1) := by
  interval_cases c
  · exact exists_976 h0
  · exact exists_977 h0
  · exact exists_978 h0
  · exact exists_979 h0
  · exact exists_980 h0
  · exact exists_981 h0
  · exact exists_982 h0
  · exact exists_983 h0
  · exact exists_984 h0
  · exact exists_985 h0
  · exact exists_986 h0
  · exact exists_987 h0
  · exact exists_988 h0
  · exact exists_989 h0
  · exact exists_990 h0
  · exact exists_991 h0
  · exact exists_992 h0
  · exact exists_993 h0
  · exact exists_994 h0
  · exact exists_995 h0
  · exact exists_996 h0
  · exact exists_997 h0
  · exact exists_998 h0
  · exact exists_999 h0
  · exact exists_1000 h0

private theorem of_range (c : ℕ) (hlo : 851 ≤ c) (hN : c ≤ 1000) (h0 : c % 2 = 0) :
    ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1) := by
  rcases Nat.lt_or_ge c 876 with h876 | h876
  · exact block_851_875 c hlo (Nat.lt_succ_iff.mp h876) h0
  rcases Nat.lt_or_ge c 901 with h901 | h901
  · exact block_876_900 c h876 (Nat.lt_succ_iff.mp h901) h0
  rcases Nat.lt_or_ge c 926 with h926 | h926
  · exact block_901_925 c h901 (Nat.lt_succ_iff.mp h926) h0
  rcases Nat.lt_or_ge c 951 with h951 | h951
  · exact block_926_950 c h926 (Nat.lt_succ_iff.mp h951) h0
  rcases Nat.lt_or_ge c 976 with h976 | h976
  · exact block_951_975 c h951 (Nat.lt_succ_iff.mp h976) h0
  exact block_976_1000 c h976 hN h0

def H1 : Prop := ∀ c : ℕ, 850 < c → c ≤ 1000 → c % 2 = 0 → ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1)

def H2 : Prop := ∀ c : ℕ, 1000 < c → c % 2 = 0 → ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1)

theorem H1_holds : H1 := by
  intro c hlo hhi h0
  have hl : 851 ≤ c := by omega
  exact of_range c hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a212275_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 c hlo a0
  by_cases hle : c ≤ 1000
  · exact h1 c hlo hle a0
  · exact h2 c (by omega) a0

end OMA.R_oeis_a212275_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
