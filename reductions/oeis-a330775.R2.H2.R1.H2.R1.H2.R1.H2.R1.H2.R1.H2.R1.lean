import OMAReductions.R_oeis_a330775_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a330775.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at p = 6050 (cases in [5901, 6050]). -/

namespace OMA.R_oeis_a330775_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_5901 (hp : Nat.Prime 5901) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5901 ∧ Nat.Prime (m * 5901 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5902 (hp : Nat.Prime 5902) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5902 ∧ Nat.Prime (m * 5902 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5903 (hp : Nat.Prime 5903) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5903 ∧ Nat.Prime (m * 5903 + 1) :=
  ⟨2, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5904 (hp : Nat.Prime 5904) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5904 ∧ Nat.Prime (m * 5904 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5905 (hp : Nat.Prime 5905) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5905 ∧ Nat.Prime (m * 5905 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5906 (hp : Nat.Prime 5906) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5906 ∧ Nat.Prime (m * 5906 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5907 (hp : Nat.Prime 5907) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5907 ∧ Nat.Prime (m * 5907 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5908 (hp : Nat.Prime 5908) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5908 ∧ Nat.Prime (m * 5908 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5909 (hp : Nat.Prime 5909) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5909 ∧ Nat.Prime (m * 5909 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5910 (hp : Nat.Prime 5910) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5910 ∧ Nat.Prime (m * 5910 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5911 (hp : Nat.Prime 5911) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5911 ∧ Nat.Prime (m * 5911 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5912 (hp : Nat.Prime 5912) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5912 ∧ Nat.Prime (m * 5912 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5913 (hp : Nat.Prime 5913) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5913 ∧ Nat.Prime (m * 5913 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5914 (hp : Nat.Prime 5914) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5914 ∧ Nat.Prime (m * 5914 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5915 (hp : Nat.Prime 5915) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5915 ∧ Nat.Prime (m * 5915 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5916 (hp : Nat.Prime 5916) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5916 ∧ Nat.Prime (m * 5916 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5917 (hp : Nat.Prime 5917) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5917 ∧ Nat.Prime (m * 5917 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5918 (hp : Nat.Prime 5918) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5918 ∧ Nat.Prime (m * 5918 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5919 (hp : Nat.Prime 5919) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5919 ∧ Nat.Prime (m * 5919 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5920 (hp : Nat.Prime 5920) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5920 ∧ Nat.Prime (m * 5920 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5921 (hp : Nat.Prime 5921) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5921 ∧ Nat.Prime (m * 5921 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5922 (hp : Nat.Prime 5922) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5922 ∧ Nat.Prime (m * 5922 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5923 (hp : Nat.Prime 5923) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5923 ∧ Nat.Prime (m * 5923 + 1) :=
  ⟨22, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5924 (hp : Nat.Prime 5924) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5924 ∧ Nat.Prime (m * 5924 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5925 (hp : Nat.Prime 5925) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5925 ∧ Nat.Prime (m * 5925 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5926 (hp : Nat.Prime 5926) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5926 ∧ Nat.Prime (m * 5926 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5927 (hp : Nat.Prime 5927) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5927 ∧ Nat.Prime (m * 5927 + 1) :=
  ⟨8, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5928 (hp : Nat.Prime 5928) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5928 ∧ Nat.Prime (m * 5928 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5929 (hp : Nat.Prime 5929) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5929 ∧ Nat.Prime (m * 5929 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5930 (hp : Nat.Prime 5930) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5930 ∧ Nat.Prime (m * 5930 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5931 (hp : Nat.Prime 5931) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5931 ∧ Nat.Prime (m * 5931 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5932 (hp : Nat.Prime 5932) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5932 ∧ Nat.Prime (m * 5932 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5933 (hp : Nat.Prime 5933) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5933 ∧ Nat.Prime (m * 5933 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5934 (hp : Nat.Prime 5934) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5934 ∧ Nat.Prime (m * 5934 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5935 (hp : Nat.Prime 5935) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5935 ∧ Nat.Prime (m * 5935 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5936 (hp : Nat.Prime 5936) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5936 ∧ Nat.Prime (m * 5936 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5937 (hp : Nat.Prime 5937) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5937 ∧ Nat.Prime (m * 5937 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5938 (hp : Nat.Prime 5938) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5938 ∧ Nat.Prime (m * 5938 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5939 (hp : Nat.Prime 5939) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5939 ∧ Nat.Prime (m * 5939 + 1) :=
  ⟨8, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5940 (hp : Nat.Prime 5940) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5940 ∧ Nat.Prime (m * 5940 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5941 (hp : Nat.Prime 5941) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5941 ∧ Nat.Prime (m * 5941 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5942 (hp : Nat.Prime 5942) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5942 ∧ Nat.Prime (m * 5942 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5943 (hp : Nat.Prime 5943) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5943 ∧ Nat.Prime (m * 5943 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5944 (hp : Nat.Prime 5944) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5944 ∧ Nat.Prime (m * 5944 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5945 (hp : Nat.Prime 5945) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5945 ∧ Nat.Prime (m * 5945 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5946 (hp : Nat.Prime 5946) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5946 ∧ Nat.Prime (m * 5946 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5947 (hp : Nat.Prime 5947) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5947 ∧ Nat.Prime (m * 5947 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5948 (hp : Nat.Prime 5948) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5948 ∧ Nat.Prime (m * 5948 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5949 (hp : Nat.Prime 5949) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5949 ∧ Nat.Prime (m * 5949 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5950 (hp : Nat.Prime 5950) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5950 ∧ Nat.Prime (m * 5950 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5951 (hp : Nat.Prime 5951) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5951 ∧ Nat.Prime (m * 5951 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5952 (hp : Nat.Prime 5952) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5952 ∧ Nat.Prime (m * 5952 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5953 (hp : Nat.Prime 5953) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5953 ∧ Nat.Prime (m * 5953 + 1) :=
  ⟨4, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5954 (hp : Nat.Prime 5954) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5954 ∧ Nat.Prime (m * 5954 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5955 (hp : Nat.Prime 5955) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5955 ∧ Nat.Prime (m * 5955 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5956 (hp : Nat.Prime 5956) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5956 ∧ Nat.Prime (m * 5956 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5957 (hp : Nat.Prime 5957) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5957 ∧ Nat.Prime (m * 5957 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5958 (hp : Nat.Prime 5958) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5958 ∧ Nat.Prime (m * 5958 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5959 (hp : Nat.Prime 5959) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5959 ∧ Nat.Prime (m * 5959 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5960 (hp : Nat.Prime 5960) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5960 ∧ Nat.Prime (m * 5960 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5961 (hp : Nat.Prime 5961) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5961 ∧ Nat.Prime (m * 5961 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5962 (hp : Nat.Prime 5962) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5962 ∧ Nat.Prime (m * 5962 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5963 (hp : Nat.Prime 5963) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5963 ∧ Nat.Prime (m * 5963 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5964 (hp : Nat.Prime 5964) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5964 ∧ Nat.Prime (m * 5964 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5965 (hp : Nat.Prime 5965) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5965 ∧ Nat.Prime (m * 5965 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5966 (hp : Nat.Prime 5966) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5966 ∧ Nat.Prime (m * 5966 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5967 (hp : Nat.Prime 5967) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5967 ∧ Nat.Prime (m * 5967 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5968 (hp : Nat.Prime 5968) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5968 ∧ Nat.Prime (m * 5968 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5969 (hp : Nat.Prime 5969) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5969 ∧ Nat.Prime (m * 5969 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5970 (hp : Nat.Prime 5970) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5970 ∧ Nat.Prime (m * 5970 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5971 (hp : Nat.Prime 5971) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5971 ∧ Nat.Prime (m * 5971 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5972 (hp : Nat.Prime 5972) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5972 ∧ Nat.Prime (m * 5972 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5973 (hp : Nat.Prime 5973) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5973 ∧ Nat.Prime (m * 5973 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5974 (hp : Nat.Prime 5974) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5974 ∧ Nat.Prime (m * 5974 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5975 (hp : Nat.Prime 5975) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5975 ∧ Nat.Prime (m * 5975 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5976 (hp : Nat.Prime 5976) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5976 ∧ Nat.Prime (m * 5976 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5977 (hp : Nat.Prime 5977) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5977 ∧ Nat.Prime (m * 5977 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5978 (hp : Nat.Prime 5978) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5978 ∧ Nat.Prime (m * 5978 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5979 (hp : Nat.Prime 5979) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5979 ∧ Nat.Prime (m * 5979 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5980 (hp : Nat.Prime 5980) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5980 ∧ Nat.Prime (m * 5980 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5981 (hp : Nat.Prime 5981) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5981 ∧ Nat.Prime (m * 5981 + 1) :=
  ⟨36, by decide, by norm_num, by norm_num, (lucas_prime 215317 6 [2, 2, 3, 3, 5981] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_5982 (hp : Nat.Prime 5982) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5982 ∧ Nat.Prime (m * 5982 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5983 (hp : Nat.Prime 5983) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5983 ∧ Nat.Prime (m * 5983 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5984 (hp : Nat.Prime 5984) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5984 ∧ Nat.Prime (m * 5984 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5985 (hp : Nat.Prime 5985) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5985 ∧ Nat.Prime (m * 5985 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5986 (hp : Nat.Prime 5986) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5986 ∧ Nat.Prime (m * 5986 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5987 (hp : Nat.Prime 5987) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5987 ∧ Nat.Prime (m * 5987 + 1) :=
  ⟨6, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_5988 (hp : Nat.Prime 5988) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5988 ∧ Nat.Prime (m * 5988 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5989 (hp : Nat.Prime 5989) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5989 ∧ Nat.Prime (m * 5989 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5990 (hp : Nat.Prime 5990) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5990 ∧ Nat.Prime (m * 5990 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5991 (hp : Nat.Prime 5991) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5991 ∧ Nat.Prime (m * 5991 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5992 (hp : Nat.Prime 5992) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5992 ∧ Nat.Prime (m * 5992 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5993 (hp : Nat.Prime 5993) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5993 ∧ Nat.Prime (m * 5993 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5994 (hp : Nat.Prime 5994) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5994 ∧ Nat.Prime (m * 5994 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5995 (hp : Nat.Prime 5995) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5995 ∧ Nat.Prime (m * 5995 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5996 (hp : Nat.Prime 5996) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5996 ∧ Nat.Prime (m * 5996 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5997 (hp : Nat.Prime 5997) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5997 ∧ Nat.Prime (m * 5997 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5998 (hp : Nat.Prime 5998) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5998 ∧ Nat.Prime (m * 5998 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_5999 (hp : Nat.Prime 5999) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5999 ∧ Nat.Prime (m * 5999 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6000 (hp : Nat.Prime 6000) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6000 ∧ Nat.Prime (m * 6000 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6001 (hp : Nat.Prime 6001) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6001 ∧ Nat.Prime (m * 6001 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6002 (hp : Nat.Prime 6002) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6002 ∧ Nat.Prime (m * 6002 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6003 (hp : Nat.Prime 6003) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6003 ∧ Nat.Prime (m * 6003 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6004 (hp : Nat.Prime 6004) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6004 ∧ Nat.Prime (m * 6004 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6005 (hp : Nat.Prime 6005) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6005 ∧ Nat.Prime (m * 6005 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6006 (hp : Nat.Prime 6006) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6006 ∧ Nat.Prime (m * 6006 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6007 (hp : Nat.Prime 6007) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6007 ∧ Nat.Prime (m * 6007 + 1) :=
  ⟨4, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6008 (hp : Nat.Prime 6008) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6008 ∧ Nat.Prime (m * 6008 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6009 (hp : Nat.Prime 6009) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6009 ∧ Nat.Prime (m * 6009 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6010 (hp : Nat.Prime 6010) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6010 ∧ Nat.Prime (m * 6010 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6011 (hp : Nat.Prime 6011) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6011 ∧ Nat.Prime (m * 6011 + 1) :=
  ⟨6, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6012 (hp : Nat.Prime 6012) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6012 ∧ Nat.Prime (m * 6012 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6013 (hp : Nat.Prime 6013) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6013 ∧ Nat.Prime (m * 6013 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6014 (hp : Nat.Prime 6014) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6014 ∧ Nat.Prime (m * 6014 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6015 (hp : Nat.Prime 6015) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6015 ∧ Nat.Prime (m * 6015 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6016 (hp : Nat.Prime 6016) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6016 ∧ Nat.Prime (m * 6016 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6017 (hp : Nat.Prime 6017) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6017 ∧ Nat.Prime (m * 6017 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6018 (hp : Nat.Prime 6018) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6018 ∧ Nat.Prime (m * 6018 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6019 (hp : Nat.Prime 6019) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6019 ∧ Nat.Prime (m * 6019 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6020 (hp : Nat.Prime 6020) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6020 ∧ Nat.Prime (m * 6020 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6021 (hp : Nat.Prime 6021) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6021 ∧ Nat.Prime (m * 6021 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6022 (hp : Nat.Prime 6022) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6022 ∧ Nat.Prime (m * 6022 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6023 (hp : Nat.Prime 6023) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6023 ∧ Nat.Prime (m * 6023 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6024 (hp : Nat.Prime 6024) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6024 ∧ Nat.Prime (m * 6024 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6025 (hp : Nat.Prime 6025) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6025 ∧ Nat.Prime (m * 6025 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6026 (hp : Nat.Prime 6026) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6026 ∧ Nat.Prime (m * 6026 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6027 (hp : Nat.Prime 6027) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6027 ∧ Nat.Prime (m * 6027 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6028 (hp : Nat.Prime 6028) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6028 ∧ Nat.Prime (m * 6028 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6029 (hp : Nat.Prime 6029) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6029 ∧ Nat.Prime (m * 6029 + 1) :=
  ⟨14, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6030 (hp : Nat.Prime 6030) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6030 ∧ Nat.Prime (m * 6030 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6031 (hp : Nat.Prime 6031) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6031 ∧ Nat.Prime (m * 6031 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6032 (hp : Nat.Prime 6032) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6032 ∧ Nat.Prime (m * 6032 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6033 (hp : Nat.Prime 6033) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6033 ∧ Nat.Prime (m * 6033 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6034 (hp : Nat.Prime 6034) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6034 ∧ Nat.Prime (m * 6034 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6035 (hp : Nat.Prime 6035) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6035 ∧ Nat.Prime (m * 6035 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6036 (hp : Nat.Prime 6036) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6036 ∧ Nat.Prime (m * 6036 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6037 (hp : Nat.Prime 6037) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6037 ∧ Nat.Prime (m * 6037 + 1) :=
  ⟨24, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6038 (hp : Nat.Prime 6038) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6038 ∧ Nat.Prime (m * 6038 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6039 (hp : Nat.Prime 6039) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6039 ∧ Nat.Prime (m * 6039 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6040 (hp : Nat.Prime 6040) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6040 ∧ Nat.Prime (m * 6040 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6041 (hp : Nat.Prime 6041) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6041 ∧ Nat.Prime (m * 6041 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6042 (hp : Nat.Prime 6042) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6042 ∧ Nat.Prime (m * 6042 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6043 (hp : Nat.Prime 6043) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6043 ∧ Nat.Prime (m * 6043 + 1) :=
  ⟨22, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6044 (hp : Nat.Prime 6044) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6044 ∧ Nat.Prime (m * 6044 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6045 (hp : Nat.Prime 6045) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6045 ∧ Nat.Prime (m * 6045 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6046 (hp : Nat.Prime 6046) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6046 ∧ Nat.Prime (m * 6046 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6047 (hp : Nat.Prime 6047) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6047 ∧ Nat.Prime (m * 6047 + 1) :=
  ⟨14, by decide, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_6048 (hp : Nat.Prime 6048) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6048 ∧ Nat.Prime (m * 6048 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6049 (hp : Nat.Prime 6049) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6049 ∧ Nat.Prime (m * 6049 + 1) :=
  by exact absurd hp (by norm_num)
private theorem exists_6050 (hp : Nat.Prime 6050) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 6050 ∧ Nat.Prime (m * 6050 + 1) :=
  by exact absurd hp (by norm_num)

private theorem block_5901_5925 (p : ℕ) (hlo : 5901 ≤ p) (hhi : p ≤ 5925) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_5901 h0
  · exact exists_5902 h0
  · exact exists_5903 h0
  · exact exists_5904 h0
  · exact exists_5905 h0
  · exact exists_5906 h0
  · exact exists_5907 h0
  · exact exists_5908 h0
  · exact exists_5909 h0
  · exact exists_5910 h0
  · exact exists_5911 h0
  · exact exists_5912 h0
  · exact exists_5913 h0
  · exact exists_5914 h0
  · exact exists_5915 h0
  · exact exists_5916 h0
  · exact exists_5917 h0
  · exact exists_5918 h0
  · exact exists_5919 h0
  · exact exists_5920 h0
  · exact exists_5921 h0
  · exact exists_5922 h0
  · exact exists_5923 h0
  · exact exists_5924 h0
  · exact exists_5925 h0
private theorem block_5926_5950 (p : ℕ) (hlo : 5926 ≤ p) (hhi : p ≤ 5950) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_5926 h0
  · exact exists_5927 h0
  · exact exists_5928 h0
  · exact exists_5929 h0
  · exact exists_5930 h0
  · exact exists_5931 h0
  · exact exists_5932 h0
  · exact exists_5933 h0
  · exact exists_5934 h0
  · exact exists_5935 h0
  · exact exists_5936 h0
  · exact exists_5937 h0
  · exact exists_5938 h0
  · exact exists_5939 h0
  · exact exists_5940 h0
  · exact exists_5941 h0
  · exact exists_5942 h0
  · exact exists_5943 h0
  · exact exists_5944 h0
  · exact exists_5945 h0
  · exact exists_5946 h0
  · exact exists_5947 h0
  · exact exists_5948 h0
  · exact exists_5949 h0
  · exact exists_5950 h0
private theorem block_5951_5975 (p : ℕ) (hlo : 5951 ≤ p) (hhi : p ≤ 5975) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_5951 h0
  · exact exists_5952 h0
  · exact exists_5953 h0
  · exact exists_5954 h0
  · exact exists_5955 h0
  · exact exists_5956 h0
  · exact exists_5957 h0
  · exact exists_5958 h0
  · exact exists_5959 h0
  · exact exists_5960 h0
  · exact exists_5961 h0
  · exact exists_5962 h0
  · exact exists_5963 h0
  · exact exists_5964 h0
  · exact exists_5965 h0
  · exact exists_5966 h0
  · exact exists_5967 h0
  · exact exists_5968 h0
  · exact exists_5969 h0
  · exact exists_5970 h0
  · exact exists_5971 h0
  · exact exists_5972 h0
  · exact exists_5973 h0
  · exact exists_5974 h0
  · exact exists_5975 h0
private theorem block_5976_6000 (p : ℕ) (hlo : 5976 ≤ p) (hhi : p ≤ 6000) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_5976 h0
  · exact exists_5977 h0
  · exact exists_5978 h0
  · exact exists_5979 h0
  · exact exists_5980 h0
  · exact exists_5981 h0
  · exact exists_5982 h0
  · exact exists_5983 h0
  · exact exists_5984 h0
  · exact exists_5985 h0
  · exact exists_5986 h0
  · exact exists_5987 h0
  · exact exists_5988 h0
  · exact exists_5989 h0
  · exact exists_5990 h0
  · exact exists_5991 h0
  · exact exists_5992 h0
  · exact exists_5993 h0
  · exact exists_5994 h0
  · exact exists_5995 h0
  · exact exists_5996 h0
  · exact exists_5997 h0
  · exact exists_5998 h0
  · exact exists_5999 h0
  · exact exists_6000 h0
private theorem block_6001_6025 (p : ℕ) (hlo : 6001 ≤ p) (hhi : p ≤ 6025) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_6001 h0
  · exact exists_6002 h0
  · exact exists_6003 h0
  · exact exists_6004 h0
  · exact exists_6005 h0
  · exact exists_6006 h0
  · exact exists_6007 h0
  · exact exists_6008 h0
  · exact exists_6009 h0
  · exact exists_6010 h0
  · exact exists_6011 h0
  · exact exists_6012 h0
  · exact exists_6013 h0
  · exact exists_6014 h0
  · exact exists_6015 h0
  · exact exists_6016 h0
  · exact exists_6017 h0
  · exact exists_6018 h0
  · exact exists_6019 h0
  · exact exists_6020 h0
  · exact exists_6021 h0
  · exact exists_6022 h0
  · exact exists_6023 h0
  · exact exists_6024 h0
  · exact exists_6025 h0
private theorem block_6026_6050 (p : ℕ) (hlo : 6026 ≤ p) (hhi : p ≤ 6050) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_6026 h0
  · exact exists_6027 h0
  · exact exists_6028 h0
  · exact exists_6029 h0
  · exact exists_6030 h0
  · exact exists_6031 h0
  · exact exists_6032 h0
  · exact exists_6033 h0
  · exact exists_6034 h0
  · exact exists_6035 h0
  · exact exists_6036 h0
  · exact exists_6037 h0
  · exact exists_6038 h0
  · exact exists_6039 h0
  · exact exists_6040 h0
  · exact exists_6041 h0
  · exact exists_6042 h0
  · exact exists_6043 h0
  · exact exists_6044 h0
  · exact exists_6045 h0
  · exact exists_6046 h0
  · exact exists_6047 h0
  · exact exists_6048 h0
  · exact exists_6049 h0
  · exact exists_6050 h0

private theorem of_range (p : ℕ) (hlo : 5901 ≤ p) (hN : p ≤ 6050) (h0 : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  rcases Nat.lt_or_ge p 5926 with h5926 | h5926
  · exact block_5901_5925 p hlo (Nat.lt_succ_iff.mp h5926) h0
  rcases Nat.lt_or_ge p 5951 with h5951 | h5951
  · exact block_5926_5950 p h5926 (Nat.lt_succ_iff.mp h5951) h0
  rcases Nat.lt_or_ge p 5976 with h5976 | h5976
  · exact block_5951_5975 p h5951 (Nat.lt_succ_iff.mp h5976) h0
  rcases Nat.lt_or_ge p 6001 with h6001 | h6001
  · exact block_5976_6000 p h5976 (Nat.lt_succ_iff.mp h6001) h0
  rcases Nat.lt_or_ge p 6026 with h6026 | h6026
  · exact block_6001_6025 p h6001 (Nat.lt_succ_iff.mp h6026) h0
  exact block_6026_6050 p h6026 hN h0

def H1 : Prop := ∀ p : ℕ, 5900 < p → p ≤ 6050 → Nat.Prime p → ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1)

def H2 : Prop := ∀ p : ℕ, 6050 < p → Nat.Prime p → ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1)

theorem H1_holds : H1 := by
  intro p hlo hhi h0
  have hl : 5901 ≤ p := by omega
  exact of_range p hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a330775_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo a0
  by_cases hle : p ≤ 6050
  · exact h1 p hlo hle a0
  · exact h2 p (by omega) a0

end OMA.R_oeis_a330775_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
