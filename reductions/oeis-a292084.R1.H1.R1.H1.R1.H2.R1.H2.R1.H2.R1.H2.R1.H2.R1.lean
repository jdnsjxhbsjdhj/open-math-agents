import OMAReductions.R_oeis_a292084_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a292084.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a292084_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_901 (hm : 901 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 901 - 1) * q :=
  by omega
private theorem exists_902 (hm : 902 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 902 - 1) * q :=
  ⟨4507, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_903 (hm : 903 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 903 - 1) * q :=
  by omega
private theorem exists_904 (hm : 904 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 904 - 1) * q :=
  ⟨4517, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_905 (hm : 905 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 905 - 1) * q :=
  by omega
private theorem exists_906 (hm : 906 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 906 - 1) * q :=
  ⟨33503, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_907 (hm : 907 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 907 - 1) * q :=
  by omega
private theorem exists_908 (hm : 908 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 908 - 1) * q :=
  ⟨15427, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_909 (hm : 909 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 909 - 1) * q :=
  by omega
private theorem exists_910 (hm : 910 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 910 - 1) * q :=
  ⟨4547, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_911 (hm : 911 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 911 - 1) * q :=
  by omega
private theorem exists_912 (hm : 912 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 912 - 1) * q :=
  ⟨175919, 193, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_913 (hm : 913 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 913 - 1) * q :=
  by omega
private theorem exists_914 (hm : 914 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 914 - 1) * q :=
  ⟨4567, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_915 (hm : 915 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 915 - 1) * q :=
  by omega
private theorem exists_916 (hm : 916 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 916 - 1) * q :=
  ⟨103451, 113, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_917 (hm : 917 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 917 - 1) * q :=
  by omega
private theorem exists_918 (hm : 918 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 918 - 1) * q :=
  ⟨11927, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_919 (hm : 919 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 919 - 1) * q :=
  by omega
private theorem exists_920 (hm : 920 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 920 - 1) * q :=
  ⟨4597, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_921 (hm : 921 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 921 - 1) * q :=
  by omega
private theorem exists_922 (hm : 922 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 922 - 1) * q :=
  ⟨26723, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_923 (hm : 923 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 923 - 1) * q :=
  by omega
private theorem exists_924 (hm : 924 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 924 - 1) * q :=
  ⟨56333, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_925 (hm : 925 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 925 - 1) * q :=
  by omega
private theorem exists_926 (hm : 926 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 926 - 1) * q :=
  ⟨15733, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_927 (hm : 927 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 927 - 1) * q :=
  by omega
private theorem exists_928 (hm : 928 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 928 - 1) * q :=
  ⟨4637, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_929 (hm : 929 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 929 - 1) * q :=
  by omega
private theorem exists_930 (hm : 930 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 930 - 1) * q :=
  ⟨67853, 73, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_931 (hm : 931 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 931 - 1) * q :=
  by omega
private theorem exists_932 (hm : 932 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 932 - 1) * q :=
  ⟨4657, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_933 (hm : 933 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 933 - 1) * q :=
  by omega
private theorem exists_934 (hm : 934 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 934 - 1) * q :=
  ⟨38273, 41, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_935 (hm : 935 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 935 - 1) * q :=
  by omega
private theorem exists_936 (hm : 936 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 936 - 1) * q :=
  ⟨12161, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_937 (hm : 937 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 937 - 1) * q :=
  by omega
private theorem exists_938 (hm : 938 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 938 - 1) * q :=
  ⟨15937, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_939 (hm : 939 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 939 - 1) * q :=
  by omega
private theorem exists_940 (hm : 940 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 940 - 1) * q :=
  ⟨15971, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_941 (hm : 941 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 941 - 1) * q :=
  by omega
private theorem exists_942 (hm : 942 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 942 - 1) * q :=
  ⟨12239, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_943 (hm : 943 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 943 - 1) * q :=
  by omega
private theorem exists_944 (hm : 944 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 944 - 1) * q :=
  ⟨27361, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_945 (hm : 945 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 945 - 1) * q :=
  by omega
private theorem exists_946 (hm : 946 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 946 - 1) * q :=
  ⟨16073, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_947 (hm : 947 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 947 - 1) * q :=
  by omega
private theorem exists_948 (hm : 948 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 948 - 1) * q :=
  ⟨182867, 193, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_949 (hm : 949 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 949 - 1) * q :=
  by omega
private theorem exists_950 (hm : 950 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 950 - 1) * q :=
  ⟨12343, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_951 (hm : 951 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 951 - 1) * q :=
  by omega
private theorem exists_952 (hm : 952 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 952 - 1) * q :=
  ⟨141773, 149, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_953 (hm : 953 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 953 - 1) * q :=
  by omega
private theorem exists_954 (hm : 954 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 954 - 1) * q :=
  ⟨35279, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_955 (hm : 955 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 955 - 1) * q :=
  by omega
private theorem exists_956 (hm : 956 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 956 - 1) * q :=
  ⟨12421, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_957 (hm : 957 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 957 - 1) * q :=
  by omega
private theorem exists_958 (hm : 958 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 958 - 1) * q :=
  ⟨4787, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_959 (hm : 959 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 959 - 1) * q :=
  by omega
private theorem exists_960 (hm : 960 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 960 - 1) * q :=
  ⟨12473, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_961 (hm : 961 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 961 - 1) * q :=
  by omega
private theorem exists_962 (hm : 962 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 962 - 1) * q :=
  ⟨27883, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_963 (hm : 963 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 963 - 1) * q :=
  by omega
private theorem exists_964 (hm : 964 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 964 - 1) * q :=
  ⟨4817, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_965 (hm : 965 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 965 - 1) * q :=
  by omega
private theorem exists_966 (hm : 966 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 966 - 1) * q :=
  ⟨70481, 73, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_967 (hm : 967 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 967 - 1) * q :=
  by omega
private theorem exists_968 (hm : 968 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 968 - 1) * q :=
  ⟨12577, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_969 (hm : 969 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 969 - 1) * q :=
  by omega
private theorem exists_970 (hm : 970 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 970 - 1) * q :=
  ⟨16481, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_971 (hm : 971 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 971 - 1) * q :=
  by omega
private theorem exists_972 (hm : 972 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 972 - 1) * q :=
  ⟨70919, 73, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_973 (hm : 973 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 973 - 1) * q :=
  by omega
private theorem exists_974 (hm : 974 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 974 - 1) * q :=
  ⟨98323, 101, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_975 (hm : 975 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 975 - 1) * q :=
  by omega
private theorem exists_976 (hm : 976 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 976 - 1) * q :=
  ⟨4877, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_977 (hm : 977 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 977 - 1) * q :=
  by omega
private theorem exists_978 (hm : 978 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 978 - 1) * q :=
  ⟨59627, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_979 (hm : 979 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 979 - 1) * q :=
  by omega
private theorem exists_980 (hm : 980 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 980 - 1) * q :=
  ⟨16651, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_981 (hm : 981 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 981 - 1) * q :=
  by omega
private theorem exists_982 (hm : 982 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 982 - 1) * q :=
  ⟨28463, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_983 (hm : 983 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 983 - 1) * q :=
  by omega
private theorem exists_984 (hm : 984 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 984 - 1) * q :=
  ⟨36389, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_985 (hm : 985 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 985 - 1) * q :=
  by omega
private theorem exists_986 (hm : 986 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 986 - 1) * q :=
  ⟨28579, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_987 (hm : 987 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 987 - 1) * q :=
  by omega
private theorem exists_988 (hm : 988 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 988 - 1) * q :=
  ⟨4937, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_989 (hm : 989 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 989 - 1) * q :=
  by omega
private theorem exists_990 (hm : 990 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 990 - 1) * q :=
  ⟨179099, 181, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_991 (hm : 991 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 991 - 1) * q :=
  by omega
private theorem exists_992 (hm : 992 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 992 - 1) * q :=
  ⟨4957, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_993 (hm : 993 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 993 - 1) * q :=
  by omega
private theorem exists_994 (hm : 994 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 994 - 1) * q :=
  ⟨4967, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_995 (hm : 995 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 995 - 1) * q :=
  by omega
private theorem exists_996 (hm : 996 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 996 - 1) * q :=
  ⟨12941, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_997 (hm : 997 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 997 - 1) * q :=
  by omega
private theorem exists_998 (hm : 998 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 998 - 1) * q :=
  ⟨4987, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_999 (hm : 999 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 999 - 1) * q :=
  by omega
private theorem exists_1000 (hm : 1000 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1000 - 1) * q :=
  ⟨52973, 53, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001 (hm : 1001 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1001 - 1) * q :=
  by omega
private theorem exists_1002 (hm : 1002 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1002 - 1) * q :=
  ⟨61091, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1003 (hm : 1003 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1003 - 1) * q :=
  by omega
private theorem exists_1004 (hm : 1004 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1004 - 1) * q :=
  ⟨29101, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 (hm : 1005 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1005 - 1) * q :=
  by omega
private theorem exists_1006 (hm : 1006 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1006 - 1) * q :=
  ⟨17093, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 (hm : 1007 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1007 - 1) * q :=
  by omega
private theorem exists_1008 (hm : 1008 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1008 - 1) * q :=
  ⟨37277, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 (hm : 1009 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1009 - 1) * q :=
  by omega
private theorem exists_1010 (hm : 1010 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1010 - 1) * q :=
  ⟨41389, 41, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 (hm : 1011 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1011 - 1) * q :=
  by omega
private theorem exists_1012 (hm : 1012 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1012 - 1) * q :=
  ⟨29333, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 (hm : 1013 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1013 - 1) * q :=
  by omega
private theorem exists_1014 (hm : 1014 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1014 - 1) * q :=
  ⟨159119, 157, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 (hm : 1015 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1015 - 1) * q :=
  by omega
private theorem exists_1016 (hm : 1016 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1016 - 1) * q :=
  ⟨5077, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 (hm : 1017 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1017 - 1) * q :=
  by omega
private theorem exists_1018 (hm : 1018 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1018 - 1) * q :=
  ⟨5087, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 (hm : 1019 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1019 - 1) * q :=
  by omega
private theorem exists_1020 (hm : 1020 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1020 - 1) * q :=
  ⟨62189, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 (hm : 1021 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1021 - 1) * q :=
  by omega
private theorem exists_1022 (hm : 1022 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1022 - 1) * q :=
  ⟨5107, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 (hm : 1023 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1023 - 1) * q :=
  by omega
private theorem exists_1024 (hm : 1024 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1024 - 1) * q :=
  ⟨152501, 149, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 (hm : 1025 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1025 - 1) * q :=
  by omega
private theorem exists_1026 (hm : 1026 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1026 - 1) * q :=
  ⟨13331, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 (hm : 1027 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1027 - 1) * q :=
  by omega
private theorem exists_1028 (hm : 1028 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1028 - 1) * q :=
  ⟨17467, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 (hm : 1029 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1029 - 1) * q :=
  by omega
private theorem exists_1030 (hm : 1030 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1030 - 1) * q :=
  ⟨5147, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 (hm : 1031 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1031 - 1) * q :=
  by omega
private theorem exists_1032 (hm : 1032 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1032 - 1) * q :=
  ⟨62921, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 (hm : 1033 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1033 - 1) * q :=
  by omega
private theorem exists_1034 (hm : 1034 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1034 - 1) * q :=
  ⟨5167, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 (hm : 1035 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1035 - 1) * q :=
  by omega
private theorem exists_1036 (hm : 1036 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1036 - 1) * q :=
  ⟨30029, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 (hm : 1037 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1037 - 1) * q :=
  by omega
private theorem exists_1038 (hm : 1038 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1038 - 1) * q :=
  ⟨13487, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 (hm : 1039 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1039 - 1) * q :=
  by omega
private theorem exists_1040 (hm : 1040 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1040 - 1) * q :=
  ⟨5197, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 (hm : 1041 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1041 - 1) * q :=
  by omega
private theorem exists_1042 (hm : 1042 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1042 - 1) * q :=
  ⟨30203, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 (hm : 1043 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1043 - 1) * q :=
  by omega
private theorem exists_1044 (hm : 1044 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1044 - 1) * q :=
  ⟨38609, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 (hm : 1045 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1045 - 1) * q :=
  by omega
private theorem exists_1046 (hm : 1046 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1046 - 1) * q :=
  ⟨5227, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 (hm : 1047 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1047 - 1) * q :=
  by omega
private theorem exists_1048 (hm : 1048 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1048 - 1) * q :=
  ⟨5237, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 (hm : 1049 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1049 - 1) * q :=
  by omega
private theorem exists_1050 (hm : 1050 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 1050 - 1) * q :=
  ⟨64019, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩

private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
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
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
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
private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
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
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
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
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_1001 h0
  · exact exists_1002 h0
  · exact exists_1003 h0
  · exact exists_1004 h0
  · exact exists_1005 h0
  · exact exists_1006 h0
  · exact exists_1007 h0
  · exact exists_1008 h0
  · exact exists_1009 h0
  · exact exists_1010 h0
  · exact exists_1011 h0
  · exact exists_1012 h0
  · exact exists_1013 h0
  · exact exists_1014 h0
  · exact exists_1015 h0
  · exact exists_1016 h0
  · exact exists_1017 h0
  · exact exists_1018 h0
  · exact exists_1019 h0
  · exact exists_1020 h0
  · exact exists_1021 h0
  · exact exists_1022 h0
  · exact exists_1023 h0
  · exact exists_1024 h0
  · exact exists_1025 h0
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_1026 h0
  · exact exists_1027 h0
  · exact exists_1028 h0
  · exact exists_1029 h0
  · exact exists_1030 h0
  · exact exists_1031 h0
  · exact exists_1032 h0
  · exact exists_1033 h0
  · exact exists_1034 h0
  · exact exists_1035 h0
  · exact exists_1036 h0
  · exact exists_1037 h0
  · exact exists_1038 h0
  · exact exists_1039 h0
  · exact exists_1040 h0
  · exact exists_1041 h0
  · exact exists_1042 h0
  · exact exists_1043 h0
  · exact exists_1044 h0
  · exact exists_1045 h0
  · exact exists_1046 h0
  · exact exists_1047 h0
  · exact exists_1048 h0
  · exact exists_1049 h0
  · exact exists_1050 h0

private theorem of_range (n : ℕ) (hlo : 901 ≤ n) (hN : n ≤ 1050) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n hlo (Nat.lt_succ_iff.mp h926) h0
  rcases Nat.lt_or_ge n 951 with h951 | h951
  · exact block_926_950 n h926 (Nat.lt_succ_iff.mp h951) h0
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n h951 (Nat.lt_succ_iff.mp h976) h0
  rcases Nat.lt_or_ge n 1001 with h1001 | h1001
  · exact block_976_1000 n h976 (Nat.lt_succ_iff.mp h1001) h0
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact block_1001_1025 n h1001 (Nat.lt_succ_iff.mp h1026) h0
  exact block_1026_1050 n h1026 hN h0

def H1 : Prop := ∀ n : ℕ, 900 < n → n ≤ 1050 → n % 2 = 0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q

def H2 : Prop := ∀ n : ℕ, 1050 < n → n % 2 = 0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 901 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a292084_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1050
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a292084_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
