import OMAReductions.R_oeis_a035095_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a035095.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at q = 1054 (cases in [905, 1054]). -/

namespace OMA.R_oeis_a035095_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_905 (hp : Nat.Prime 905) (hm : 905 % 3 = 1) (hx : ¬ (4*905+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 905 ∧ (k*905+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_906 (hp : Nat.Prime 906) (hm : 906 % 3 = 1) (hx : ¬ (4*906+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 906 ∧ (k*906+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_907 (hp : Nat.Prime 907) (hm : 907 % 3 = 1) (hx : ¬ (4*907+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 907 ∧ (k*907+1).Prime :=
  ⟨6, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_908 (hp : Nat.Prime 908) (hm : 908 % 3 = 1) (hx : ¬ (4*908+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 908 ∧ (k*908+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_909 (hp : Nat.Prime 909) (hm : 909 % 3 = 1) (hx : ¬ (4*909+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 909 ∧ (k*909+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_910 (hp : Nat.Prime 910) (hm : 910 % 3 = 1) (hx : ¬ (4*910+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 910 ∧ (k*910+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_911 (hp : Nat.Prime 911) (hm : 911 % 3 = 1) (hx : ¬ (4*911+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 911 ∧ (k*911+1).Prime :=
  absurd hm (by decide)
private theorem exists_912 (hp : Nat.Prime 912) (hm : 912 % 3 = 1) (hx : ¬ (4*912+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 912 ∧ (k*912+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_913 (hp : Nat.Prime 913) (hm : 913 % 3 = 1) (hx : ¬ (4*913+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 913 ∧ (k*913+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_914 (hp : Nat.Prime 914) (hm : 914 % 3 = 1) (hx : ¬ (4*914+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 914 ∧ (k*914+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_915 (hp : Nat.Prime 915) (hm : 915 % 3 = 1) (hx : ¬ (4*915+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 915 ∧ (k*915+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_916 (hp : Nat.Prime 916) (hm : 916 % 3 = 1) (hx : ¬ (4*916+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 916 ∧ (k*916+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_917 (hp : Nat.Prime 917) (hm : 917 % 3 = 1) (hx : ¬ (4*917+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 917 ∧ (k*917+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_918 (hp : Nat.Prime 918) (hm : 918 % 3 = 1) (hx : ¬ (4*918+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 918 ∧ (k*918+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_919 (hp : Nat.Prime 919) (hm : 919 % 3 = 1) (hx : ¬ (4*919+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 919 ∧ (k*919+1).Prime :=
  absurd hx (by norm_num)
private theorem exists_920 (hp : Nat.Prime 920) (hm : 920 % 3 = 1) (hx : ¬ (4*920+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 920 ∧ (k*920+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_921 (hp : Nat.Prime 921) (hm : 921 % 3 = 1) (hx : ¬ (4*921+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 921 ∧ (k*921+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_922 (hp : Nat.Prime 922) (hm : 922 % 3 = 1) (hx : ¬ (4*922+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 922 ∧ (k*922+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_923 (hp : Nat.Prime 923) (hm : 923 % 3 = 1) (hx : ¬ (4*923+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 923 ∧ (k*923+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_924 (hp : Nat.Prime 924) (hm : 924 % 3 = 1) (hx : ¬ (4*924+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 924 ∧ (k*924+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_925 (hp : Nat.Prime 925) (hm : 925 % 3 = 1) (hx : ¬ (4*925+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 925 ∧ (k*925+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_926 (hp : Nat.Prime 926) (hm : 926 % 3 = 1) (hx : ¬ (4*926+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 926 ∧ (k*926+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_927 (hp : Nat.Prime 927) (hm : 927 % 3 = 1) (hx : ¬ (4*927+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 927 ∧ (k*927+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_928 (hp : Nat.Prime 928) (hm : 928 % 3 = 1) (hx : ¬ (4*928+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 928 ∧ (k*928+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_929 (hp : Nat.Prime 929) (hm : 929 % 3 = 1) (hx : ¬ (4*929+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 929 ∧ (k*929+1).Prime :=
  absurd hm (by decide)
private theorem exists_930 (hp : Nat.Prime 930) (hm : 930 % 3 = 1) (hx : ¬ (4*930+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 930 ∧ (k*930+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_931 (hp : Nat.Prime 931) (hm : 931 % 3 = 1) (hx : ¬ (4*931+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 931 ∧ (k*931+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_932 (hp : Nat.Prime 932) (hm : 932 % 3 = 1) (hx : ¬ (4*932+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 932 ∧ (k*932+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_933 (hp : Nat.Prime 933) (hm : 933 % 3 = 1) (hx : ¬ (4*933+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 933 ∧ (k*933+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_934 (hp : Nat.Prime 934) (hm : 934 % 3 = 1) (hx : ¬ (4*934+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 934 ∧ (k*934+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_935 (hp : Nat.Prime 935) (hm : 935 % 3 = 1) (hx : ¬ (4*935+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 935 ∧ (k*935+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_936 (hp : Nat.Prime 936) (hm : 936 % 3 = 1) (hx : ¬ (4*936+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 936 ∧ (k*936+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_937 (hp : Nat.Prime 937) (hm : 937 % 3 = 1) (hx : ¬ (4*937+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 937 ∧ (k*937+1).Prime :=
  ⟨6, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_938 (hp : Nat.Prime 938) (hm : 938 % 3 = 1) (hx : ¬ (4*938+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 938 ∧ (k*938+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_939 (hp : Nat.Prime 939) (hm : 939 % 3 = 1) (hx : ¬ (4*939+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 939 ∧ (k*939+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_940 (hp : Nat.Prime 940) (hm : 940 % 3 = 1) (hx : ¬ (4*940+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 940 ∧ (k*940+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_941 (hp : Nat.Prime 941) (hm : 941 % 3 = 1) (hx : ¬ (4*941+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 941 ∧ (k*941+1).Prime :=
  absurd hm (by decide)
private theorem exists_942 (hp : Nat.Prime 942) (hm : 942 % 3 = 1) (hx : ¬ (4*942+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 942 ∧ (k*942+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_943 (hp : Nat.Prime 943) (hm : 943 % 3 = 1) (hx : ¬ (4*943+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 943 ∧ (k*943+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_944 (hp : Nat.Prime 944) (hm : 944 % 3 = 1) (hx : ¬ (4*944+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 944 ∧ (k*944+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_945 (hp : Nat.Prime 945) (hm : 945 % 3 = 1) (hx : ¬ (4*945+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 945 ∧ (k*945+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_946 (hp : Nat.Prime 946) (hm : 946 % 3 = 1) (hx : ¬ (4*946+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 946 ∧ (k*946+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_947 (hp : Nat.Prime 947) (hm : 947 % 3 = 1) (hx : ¬ (4*947+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 947 ∧ (k*947+1).Prime :=
  absurd hm (by decide)
private theorem exists_948 (hp : Nat.Prime 948) (hm : 948 % 3 = 1) (hx : ¬ (4*948+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 948 ∧ (k*948+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_949 (hp : Nat.Prime 949) (hm : 949 % 3 = 1) (hx : ¬ (4*949+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 949 ∧ (k*949+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_950 (hp : Nat.Prime 950) (hm : 950 % 3 = 1) (hx : ¬ (4*950+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 950 ∧ (k*950+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_951 (hp : Nat.Prime 951) (hm : 951 % 3 = 1) (hx : ¬ (4*951+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 951 ∧ (k*951+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_952 (hp : Nat.Prime 952) (hm : 952 % 3 = 1) (hx : ¬ (4*952+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 952 ∧ (k*952+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_953 (hp : Nat.Prime 953) (hm : 953 % 3 = 1) (hx : ¬ (4*953+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 953 ∧ (k*953+1).Prime :=
  absurd hm (by decide)
private theorem exists_954 (hp : Nat.Prime 954) (hm : 954 % 3 = 1) (hx : ¬ (4*954+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 954 ∧ (k*954+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_955 (hp : Nat.Prime 955) (hm : 955 % 3 = 1) (hx : ¬ (4*955+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 955 ∧ (k*955+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_956 (hp : Nat.Prime 956) (hm : 956 % 3 = 1) (hx : ¬ (4*956+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 956 ∧ (k*956+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_957 (hp : Nat.Prime 957) (hm : 957 % 3 = 1) (hx : ¬ (4*957+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 957 ∧ (k*957+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_958 (hp : Nat.Prime 958) (hm : 958 % 3 = 1) (hx : ¬ (4*958+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 958 ∧ (k*958+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_959 (hp : Nat.Prime 959) (hm : 959 % 3 = 1) (hx : ¬ (4*959+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 959 ∧ (k*959+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_960 (hp : Nat.Prime 960) (hm : 960 % 3 = 1) (hx : ¬ (4*960+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 960 ∧ (k*960+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_961 (hp : Nat.Prime 961) (hm : 961 % 3 = 1) (hx : ¬ (4*961+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 961 ∧ (k*961+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_962 (hp : Nat.Prime 962) (hm : 962 % 3 = 1) (hx : ¬ (4*962+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 962 ∧ (k*962+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_963 (hp : Nat.Prime 963) (hm : 963 % 3 = 1) (hx : ¬ (4*963+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 963 ∧ (k*963+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_964 (hp : Nat.Prime 964) (hm : 964 % 3 = 1) (hx : ¬ (4*964+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 964 ∧ (k*964+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_965 (hp : Nat.Prime 965) (hm : 965 % 3 = 1) (hx : ¬ (4*965+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 965 ∧ (k*965+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_966 (hp : Nat.Prime 966) (hm : 966 % 3 = 1) (hx : ¬ (4*966+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 966 ∧ (k*966+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_967 (hp : Nat.Prime 967) (hm : 967 % 3 = 1) (hx : ¬ (4*967+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 967 ∧ (k*967+1).Prime :=
  ⟨16, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_968 (hp : Nat.Prime 968) (hm : 968 % 3 = 1) (hx : ¬ (4*968+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 968 ∧ (k*968+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_969 (hp : Nat.Prime 969) (hm : 969 % 3 = 1) (hx : ¬ (4*969+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 969 ∧ (k*969+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_970 (hp : Nat.Prime 970) (hm : 970 % 3 = 1) (hx : ¬ (4*970+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 970 ∧ (k*970+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_971 (hp : Nat.Prime 971) (hm : 971 % 3 = 1) (hx : ¬ (4*971+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 971 ∧ (k*971+1).Prime :=
  absurd hm (by decide)
private theorem exists_972 (hp : Nat.Prime 972) (hm : 972 % 3 = 1) (hx : ¬ (4*972+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 972 ∧ (k*972+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_973 (hp : Nat.Prime 973) (hm : 973 % 3 = 1) (hx : ¬ (4*973+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 973 ∧ (k*973+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_974 (hp : Nat.Prime 974) (hm : 974 % 3 = 1) (hx : ¬ (4*974+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 974 ∧ (k*974+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_975 (hp : Nat.Prime 975) (hm : 975 % 3 = 1) (hx : ¬ (4*975+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 975 ∧ (k*975+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_976 (hp : Nat.Prime 976) (hm : 976 % 3 = 1) (hx : ¬ (4*976+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 976 ∧ (k*976+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_977 (hp : Nat.Prime 977) (hm : 977 % 3 = 1) (hx : ¬ (4*977+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 977 ∧ (k*977+1).Prime :=
  absurd hm (by decide)
private theorem exists_978 (hp : Nat.Prime 978) (hm : 978 % 3 = 1) (hx : ¬ (4*978+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 978 ∧ (k*978+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_979 (hp : Nat.Prime 979) (hm : 979 % 3 = 1) (hx : ¬ (4*979+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 979 ∧ (k*979+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_980 (hp : Nat.Prime 980) (hm : 980 % 3 = 1) (hx : ¬ (4*980+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 980 ∧ (k*980+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_981 (hp : Nat.Prime 981) (hm : 981 % 3 = 1) (hx : ¬ (4*981+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 981 ∧ (k*981+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_982 (hp : Nat.Prime 982) (hm : 982 % 3 = 1) (hx : ¬ (4*982+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 982 ∧ (k*982+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_983 (hp : Nat.Prime 983) (hm : 983 % 3 = 1) (hx : ¬ (4*983+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 983 ∧ (k*983+1).Prime :=
  absurd hm (by decide)
private theorem exists_984 (hp : Nat.Prime 984) (hm : 984 % 3 = 1) (hx : ¬ (4*984+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 984 ∧ (k*984+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_985 (hp : Nat.Prime 985) (hm : 985 % 3 = 1) (hx : ¬ (4*985+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 985 ∧ (k*985+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_986 (hp : Nat.Prime 986) (hm : 986 % 3 = 1) (hx : ¬ (4*986+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 986 ∧ (k*986+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_987 (hp : Nat.Prime 987) (hm : 987 % 3 = 1) (hx : ¬ (4*987+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 987 ∧ (k*987+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_988 (hp : Nat.Prime 988) (hm : 988 % 3 = 1) (hx : ¬ (4*988+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 988 ∧ (k*988+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_989 (hp : Nat.Prime 989) (hm : 989 % 3 = 1) (hx : ¬ (4*989+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 989 ∧ (k*989+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_990 (hp : Nat.Prime 990) (hm : 990 % 3 = 1) (hx : ¬ (4*990+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 990 ∧ (k*990+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_991 (hp : Nat.Prime 991) (hm : 991 % 3 = 1) (hx : ¬ (4*991+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 991 ∧ (k*991+1).Prime :=
  ⟨18, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_992 (hp : Nat.Prime 992) (hm : 992 % 3 = 1) (hx : ¬ (4*992+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 992 ∧ (k*992+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_993 (hp : Nat.Prime 993) (hm : 993 % 3 = 1) (hx : ¬ (4*993+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 993 ∧ (k*993+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_994 (hp : Nat.Prime 994) (hm : 994 % 3 = 1) (hx : ¬ (4*994+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 994 ∧ (k*994+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_995 (hp : Nat.Prime 995) (hm : 995 % 3 = 1) (hx : ¬ (4*995+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 995 ∧ (k*995+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_996 (hp : Nat.Prime 996) (hm : 996 % 3 = 1) (hx : ¬ (4*996+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 996 ∧ (k*996+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_997 (hp : Nat.Prime 997) (hm : 997 % 3 = 1) (hx : ¬ (4*997+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 997 ∧ (k*997+1).Prime :=
  absurd hx (by norm_num)
private theorem exists_998 (hp : Nat.Prime 998) (hm : 998 % 3 = 1) (hx : ¬ (4*998+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 998 ∧ (k*998+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_999 (hp : Nat.Prime 999) (hm : 999 % 3 = 1) (hx : ¬ (4*999+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 999 ∧ (k*999+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1000 (hp : Nat.Prime 1000) (hm : 1000 % 3 = 1) (hx : ¬ (4*1000+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1000 ∧ (k*1000+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1001 (hp : Nat.Prime 1001) (hm : 1001 % 3 = 1) (hx : ¬ (4*1001+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1001 ∧ (k*1001+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1002 (hp : Nat.Prime 1002) (hm : 1002 % 3 = 1) (hx : ¬ (4*1002+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1002 ∧ (k*1002+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1003 (hp : Nat.Prime 1003) (hm : 1003 % 3 = 1) (hx : ¬ (4*1003+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1003 ∧ (k*1003+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1004 (hp : Nat.Prime 1004) (hm : 1004 % 3 = 1) (hx : ¬ (4*1004+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1004 ∧ (k*1004+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1005 (hp : Nat.Prime 1005) (hm : 1005 % 3 = 1) (hx : ¬ (4*1005+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1005 ∧ (k*1005+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1006 (hp : Nat.Prime 1006) (hm : 1006 % 3 = 1) (hx : ¬ (4*1006+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1006 ∧ (k*1006+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1007 (hp : Nat.Prime 1007) (hm : 1007 % 3 = 1) (hx : ¬ (4*1007+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1007 ∧ (k*1007+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1008 (hp : Nat.Prime 1008) (hm : 1008 % 3 = 1) (hx : ¬ (4*1008+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1008 ∧ (k*1008+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1009 (hp : Nat.Prime 1009) (hm : 1009 % 3 = 1) (hx : ¬ (4*1009+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1009 ∧ (k*1009+1).Prime :=
  ⟨10, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_1010 (hp : Nat.Prime 1010) (hm : 1010 % 3 = 1) (hx : ¬ (4*1010+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1010 ∧ (k*1010+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1011 (hp : Nat.Prime 1011) (hm : 1011 % 3 = 1) (hx : ¬ (4*1011+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1011 ∧ (k*1011+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1012 (hp : Nat.Prime 1012) (hm : 1012 % 3 = 1) (hx : ¬ (4*1012+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1012 ∧ (k*1012+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1013 (hp : Nat.Prime 1013) (hm : 1013 % 3 = 1) (hx : ¬ (4*1013+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1013 ∧ (k*1013+1).Prime :=
  absurd hm (by decide)
private theorem exists_1014 (hp : Nat.Prime 1014) (hm : 1014 % 3 = 1) (hx : ¬ (4*1014+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1014 ∧ (k*1014+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1015 (hp : Nat.Prime 1015) (hm : 1015 % 3 = 1) (hx : ¬ (4*1015+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1015 ∧ (k*1015+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1016 (hp : Nat.Prime 1016) (hm : 1016 % 3 = 1) (hx : ¬ (4*1016+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1016 ∧ (k*1016+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1017 (hp : Nat.Prime 1017) (hm : 1017 % 3 = 1) (hx : ¬ (4*1017+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1017 ∧ (k*1017+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1018 (hp : Nat.Prime 1018) (hm : 1018 % 3 = 1) (hx : ¬ (4*1018+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1018 ∧ (k*1018+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1019 (hp : Nat.Prime 1019) (hm : 1019 % 3 = 1) (hx : ¬ (4*1019+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1019 ∧ (k*1019+1).Prime :=
  absurd hm (by decide)
private theorem exists_1020 (hp : Nat.Prime 1020) (hm : 1020 % 3 = 1) (hx : ¬ (4*1020+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1020 ∧ (k*1020+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1021 (hp : Nat.Prime 1021) (hm : 1021 % 3 = 1) (hx : ¬ (4*1021+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1021 ∧ (k*1021+1).Prime :=
  ⟨10, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_1022 (hp : Nat.Prime 1022) (hm : 1022 % 3 = 1) (hx : ¬ (4*1022+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1022 ∧ (k*1022+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1023 (hp : Nat.Prime 1023) (hm : 1023 % 3 = 1) (hx : ¬ (4*1023+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1023 ∧ (k*1023+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1024 (hp : Nat.Prime 1024) (hm : 1024 % 3 = 1) (hx : ¬ (4*1024+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1024 ∧ (k*1024+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1025 (hp : Nat.Prime 1025) (hm : 1025 % 3 = 1) (hx : ¬ (4*1025+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1025 ∧ (k*1025+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1026 (hp : Nat.Prime 1026) (hm : 1026 % 3 = 1) (hx : ¬ (4*1026+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1026 ∧ (k*1026+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1027 (hp : Nat.Prime 1027) (hm : 1027 % 3 = 1) (hx : ¬ (4*1027+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1027 ∧ (k*1027+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1028 (hp : Nat.Prime 1028) (hm : 1028 % 3 = 1) (hx : ¬ (4*1028+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1028 ∧ (k*1028+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1029 (hp : Nat.Prime 1029) (hm : 1029 % 3 = 1) (hx : ¬ (4*1029+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1029 ∧ (k*1029+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1030 (hp : Nat.Prime 1030) (hm : 1030 % 3 = 1) (hx : ¬ (4*1030+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1030 ∧ (k*1030+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1031 (hp : Nat.Prime 1031) (hm : 1031 % 3 = 1) (hx : ¬ (4*1031+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1031 ∧ (k*1031+1).Prime :=
  absurd hm (by decide)
private theorem exists_1032 (hp : Nat.Prime 1032) (hm : 1032 % 3 = 1) (hx : ¬ (4*1032+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1032 ∧ (k*1032+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1033 (hp : Nat.Prime 1033) (hm : 1033 % 3 = 1) (hx : ¬ (4*1033+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1033 ∧ (k*1033+1).Prime :=
  absurd hx (by norm_num)
private theorem exists_1034 (hp : Nat.Prime 1034) (hm : 1034 % 3 = 1) (hx : ¬ (4*1034+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1034 ∧ (k*1034+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1035 (hp : Nat.Prime 1035) (hm : 1035 % 3 = 1) (hx : ¬ (4*1035+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1035 ∧ (k*1035+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1036 (hp : Nat.Prime 1036) (hm : 1036 % 3 = 1) (hx : ¬ (4*1036+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1036 ∧ (k*1036+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1037 (hp : Nat.Prime 1037) (hm : 1037 % 3 = 1) (hx : ¬ (4*1037+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1037 ∧ (k*1037+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1038 (hp : Nat.Prime 1038) (hm : 1038 % 3 = 1) (hx : ¬ (4*1038+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1038 ∧ (k*1038+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1039 (hp : Nat.Prime 1039) (hm : 1039 % 3 = 1) (hx : ¬ (4*1039+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1039 ∧ (k*1039+1).Prime :=
  absurd hx (by norm_num)
private theorem exists_1040 (hp : Nat.Prime 1040) (hm : 1040 % 3 = 1) (hx : ¬ (4*1040+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1040 ∧ (k*1040+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1041 (hp : Nat.Prime 1041) (hm : 1041 % 3 = 1) (hx : ¬ (4*1041+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1041 ∧ (k*1041+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1042 (hp : Nat.Prime 1042) (hm : 1042 % 3 = 1) (hx : ¬ (4*1042+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1042 ∧ (k*1042+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1043 (hp : Nat.Prime 1043) (hm : 1043 % 3 = 1) (hx : ¬ (4*1043+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1043 ∧ (k*1043+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1044 (hp : Nat.Prime 1044) (hm : 1044 % 3 = 1) (hx : ¬ (4*1044+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1044 ∧ (k*1044+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1045 (hp : Nat.Prime 1045) (hm : 1045 % 3 = 1) (hx : ¬ (4*1045+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1045 ∧ (k*1045+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1046 (hp : Nat.Prime 1046) (hm : 1046 % 3 = 1) (hx : ¬ (4*1046+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1046 ∧ (k*1046+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1047 (hp : Nat.Prime 1047) (hm : 1047 % 3 = 1) (hx : ¬ (4*1047+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1047 ∧ (k*1047+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1048 (hp : Nat.Prime 1048) (hm : 1048 % 3 = 1) (hx : ¬ (4*1048+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1048 ∧ (k*1048+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1049 (hp : Nat.Prime 1049) (hm : 1049 % 3 = 1) (hx : ¬ (4*1049+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1049 ∧ (k*1049+1).Prime :=
  absurd hm (by decide)
private theorem exists_1050 (hp : Nat.Prime 1050) (hm : 1050 % 3 = 1) (hx : ¬ (4*1050+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1050 ∧ (k*1050+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1051 (hp : Nat.Prime 1051) (hm : 1051 % 3 = 1) (hx : ¬ (4*1051+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1051 ∧ (k*1051+1).Prime :=
  ⟨12, by norm_num, by norm_num, (by norm_num)⟩
private theorem exists_1052 (hp : Nat.Prime 1052) (hm : 1052 % 3 = 1) (hx : ¬ (4*1052+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1052 ∧ (k*1052+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1053 (hp : Nat.Prime 1053) (hm : 1053 % 3 = 1) (hx : ¬ (4*1053+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1053 ∧ (k*1053+1).Prime :=
  absurd hp (by norm_num)
private theorem exists_1054 (hp : Nat.Prime 1054) (hm : 1054 % 3 = 1) (hx : ¬ (4*1054+1).Prime) : ∃ k : ℕ, 6 ≤ k ∧ k ≤ 1054 ∧ (k*1054+1).Prime :=
  absurd hp (by norm_num)

private theorem block_905_929 (q : ℕ) (hlo : 905 ≤ q) (hhi : q ≤ 929) (h0 : q.Prime) (h1 : q % 3 = 1) (h2 : ¬ (4*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
  · exact exists_905 h0 h1 h2
  · exact exists_906 h0 h1 h2
  · exact exists_907 h0 h1 h2
  · exact exists_908 h0 h1 h2
  · exact exists_909 h0 h1 h2
  · exact exists_910 h0 h1 h2
  · exact exists_911 h0 h1 h2
  · exact exists_912 h0 h1 h2
  · exact exists_913 h0 h1 h2
  · exact exists_914 h0 h1 h2
  · exact exists_915 h0 h1 h2
  · exact exists_916 h0 h1 h2
  · exact exists_917 h0 h1 h2
  · exact exists_918 h0 h1 h2
  · exact exists_919 h0 h1 h2
  · exact exists_920 h0 h1 h2
  · exact exists_921 h0 h1 h2
  · exact exists_922 h0 h1 h2
  · exact exists_923 h0 h1 h2
  · exact exists_924 h0 h1 h2
  · exact exists_925 h0 h1 h2
  · exact exists_926 h0 h1 h2
  · exact exists_927 h0 h1 h2
  · exact exists_928 h0 h1 h2
  · exact exists_929 h0 h1 h2
private theorem block_930_954 (q : ℕ) (hlo : 930 ≤ q) (hhi : q ≤ 954) (h0 : q.Prime) (h1 : q % 3 = 1) (h2 : ¬ (4*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
  · exact exists_930 h0 h1 h2
  · exact exists_931 h0 h1 h2
  · exact exists_932 h0 h1 h2
  · exact exists_933 h0 h1 h2
  · exact exists_934 h0 h1 h2
  · exact exists_935 h0 h1 h2
  · exact exists_936 h0 h1 h2
  · exact exists_937 h0 h1 h2
  · exact exists_938 h0 h1 h2
  · exact exists_939 h0 h1 h2
  · exact exists_940 h0 h1 h2
  · exact exists_941 h0 h1 h2
  · exact exists_942 h0 h1 h2
  · exact exists_943 h0 h1 h2
  · exact exists_944 h0 h1 h2
  · exact exists_945 h0 h1 h2
  · exact exists_946 h0 h1 h2
  · exact exists_947 h0 h1 h2
  · exact exists_948 h0 h1 h2
  · exact exists_949 h0 h1 h2
  · exact exists_950 h0 h1 h2
  · exact exists_951 h0 h1 h2
  · exact exists_952 h0 h1 h2
  · exact exists_953 h0 h1 h2
  · exact exists_954 h0 h1 h2
private theorem block_955_979 (q : ℕ) (hlo : 955 ≤ q) (hhi : q ≤ 979) (h0 : q.Prime) (h1 : q % 3 = 1) (h2 : ¬ (4*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
  · exact exists_955 h0 h1 h2
  · exact exists_956 h0 h1 h2
  · exact exists_957 h0 h1 h2
  · exact exists_958 h0 h1 h2
  · exact exists_959 h0 h1 h2
  · exact exists_960 h0 h1 h2
  · exact exists_961 h0 h1 h2
  · exact exists_962 h0 h1 h2
  · exact exists_963 h0 h1 h2
  · exact exists_964 h0 h1 h2
  · exact exists_965 h0 h1 h2
  · exact exists_966 h0 h1 h2
  · exact exists_967 h0 h1 h2
  · exact exists_968 h0 h1 h2
  · exact exists_969 h0 h1 h2
  · exact exists_970 h0 h1 h2
  · exact exists_971 h0 h1 h2
  · exact exists_972 h0 h1 h2
  · exact exists_973 h0 h1 h2
  · exact exists_974 h0 h1 h2
  · exact exists_975 h0 h1 h2
  · exact exists_976 h0 h1 h2
  · exact exists_977 h0 h1 h2
  · exact exists_978 h0 h1 h2
  · exact exists_979 h0 h1 h2
private theorem block_980_1004 (q : ℕ) (hlo : 980 ≤ q) (hhi : q ≤ 1004) (h0 : q.Prime) (h1 : q % 3 = 1) (h2 : ¬ (4*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
  · exact exists_980 h0 h1 h2
  · exact exists_981 h0 h1 h2
  · exact exists_982 h0 h1 h2
  · exact exists_983 h0 h1 h2
  · exact exists_984 h0 h1 h2
  · exact exists_985 h0 h1 h2
  · exact exists_986 h0 h1 h2
  · exact exists_987 h0 h1 h2
  · exact exists_988 h0 h1 h2
  · exact exists_989 h0 h1 h2
  · exact exists_990 h0 h1 h2
  · exact exists_991 h0 h1 h2
  · exact exists_992 h0 h1 h2
  · exact exists_993 h0 h1 h2
  · exact exists_994 h0 h1 h2
  · exact exists_995 h0 h1 h2
  · exact exists_996 h0 h1 h2
  · exact exists_997 h0 h1 h2
  · exact exists_998 h0 h1 h2
  · exact exists_999 h0 h1 h2
  · exact exists_1000 h0 h1 h2
  · exact exists_1001 h0 h1 h2
  · exact exists_1002 h0 h1 h2
  · exact exists_1003 h0 h1 h2
  · exact exists_1004 h0 h1 h2
private theorem block_1005_1029 (q : ℕ) (hlo : 1005 ≤ q) (hhi : q ≤ 1029) (h0 : q.Prime) (h1 : q % 3 = 1) (h2 : ¬ (4*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
  · exact exists_1005 h0 h1 h2
  · exact exists_1006 h0 h1 h2
  · exact exists_1007 h0 h1 h2
  · exact exists_1008 h0 h1 h2
  · exact exists_1009 h0 h1 h2
  · exact exists_1010 h0 h1 h2
  · exact exists_1011 h0 h1 h2
  · exact exists_1012 h0 h1 h2
  · exact exists_1013 h0 h1 h2
  · exact exists_1014 h0 h1 h2
  · exact exists_1015 h0 h1 h2
  · exact exists_1016 h0 h1 h2
  · exact exists_1017 h0 h1 h2
  · exact exists_1018 h0 h1 h2
  · exact exists_1019 h0 h1 h2
  · exact exists_1020 h0 h1 h2
  · exact exists_1021 h0 h1 h2
  · exact exists_1022 h0 h1 h2
  · exact exists_1023 h0 h1 h2
  · exact exists_1024 h0 h1 h2
  · exact exists_1025 h0 h1 h2
  · exact exists_1026 h0 h1 h2
  · exact exists_1027 h0 h1 h2
  · exact exists_1028 h0 h1 h2
  · exact exists_1029 h0 h1 h2
private theorem block_1030_1054 (q : ℕ) (hlo : 1030 ≤ q) (hhi : q ≤ 1054) (h0 : q.Prime) (h1 : q % 3 = 1) (h2 : ¬ (4*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  interval_cases q
  · exact exists_1030 h0 h1 h2
  · exact exists_1031 h0 h1 h2
  · exact exists_1032 h0 h1 h2
  · exact exists_1033 h0 h1 h2
  · exact exists_1034 h0 h1 h2
  · exact exists_1035 h0 h1 h2
  · exact exists_1036 h0 h1 h2
  · exact exists_1037 h0 h1 h2
  · exact exists_1038 h0 h1 h2
  · exact exists_1039 h0 h1 h2
  · exact exists_1040 h0 h1 h2
  · exact exists_1041 h0 h1 h2
  · exact exists_1042 h0 h1 h2
  · exact exists_1043 h0 h1 h2
  · exact exists_1044 h0 h1 h2
  · exact exists_1045 h0 h1 h2
  · exact exists_1046 h0 h1 h2
  · exact exists_1047 h0 h1 h2
  · exact exists_1048 h0 h1 h2
  · exact exists_1049 h0 h1 h2
  · exact exists_1050 h0 h1 h2
  · exact exists_1051 h0 h1 h2
  · exact exists_1052 h0 h1 h2
  · exact exists_1053 h0 h1 h2
  · exact exists_1054 h0 h1 h2

private theorem of_range (q : ℕ) (hlo : 905 ≤ q) (hN : q ≤ 1054) (h0 : q.Prime) (h1 : q % 3 = 1) (h2 : ¬ (4*q+1).Prime) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime := by
  rcases Nat.lt_or_ge q 930 with h930 | h930
  · exact block_905_929 q hlo (Nat.lt_succ_iff.mp h930) h0 h1 h2
  rcases Nat.lt_or_ge q 955 with h955 | h955
  · exact block_930_954 q h930 (Nat.lt_succ_iff.mp h955) h0 h1 h2
  rcases Nat.lt_or_ge q 980 with h980 | h980
  · exact block_955_979 q h955 (Nat.lt_succ_iff.mp h980) h0 h1 h2
  rcases Nat.lt_or_ge q 1005 with h1005 | h1005
  · exact block_980_1004 q h980 (Nat.lt_succ_iff.mp h1005) h0 h1 h2
  rcases Nat.lt_or_ge q 1030 with h1030 | h1030
  · exact block_1005_1029 q h1005 (Nat.lt_succ_iff.mp h1030) h0 h1 h2
  exact block_1030_1054 q h1030 hN h0 h1 h2

def H1 : Prop := ∀ q : ℕ, 904 < q → q ≤ 1054 → q.Prime → q % 3 = 1 → ¬ (4*q+1).Prime → ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime

def H2 : Prop := ∀ q : ℕ, 1054 < q → q.Prime → q % 3 = 1 → ¬ (4*q+1).Prime → ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime

theorem H1_holds : H1 := by
  intro q hlo hhi h0 h1 h2
  have hl : 905 ≤ q := by omega
  exact of_range q hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a035095_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 q hlo a0 a1 a2
  by_cases hle : q ≤ 1054
  · exact h1 q hlo hle a0 a1 a2
  · exact h2 q (by omega) a0 a1 a2

end OMA.R_oeis_a035095_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
