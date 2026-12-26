import OMAReductions.R_OeisA231201_conjecture_R1_H2_R1_H2_R1

-- Binary powering and Lucas criterion from the merged A155860 reduction
-- oeis-a155860.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.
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

private theorem prime65633 : Nat.Prime 65633 := by
  apply lucas_prime _ 3 [2,2,2,2,2,7,293] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime7079 : Nat.Prime 7079 := by
  apply lucas_prime _ 7 [2,3539] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime1118483 : Nat.Prime 1118483 := by
  apply lucas_prime _ 2 [2,79,7079] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl)
    · norm_num
    · norm_num
    · exact prime7079
  · decide +kernel

private theorem prime67108981 : Nat.Prime 67108981 := by
  apply lucas_prime _ 2 [2,2,3,5,1118483] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime1118483
  · decide +kernel

private theorem prime39791 : Nat.Prime 39791 := by
  apply lucas_prime _ 11 [2,5,23,173] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime56105311 : Nat.Prime 56105311 := by
  apply lucas_prime _ 3 [2,3,5,47,39791] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime39791
  · decide +kernel

private theorem prime467245030009 : Nat.Prime 467245030009 := by
  apply lucas_prime _ 11 [2,2,2,3,347,56105311] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime56105311
  · decide +kernel

private theorem prime25703 : Nat.Prime 25703 := by
  apply lucas_prime _ 5 [2,71,181] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime288230376151711849 : Nat.Prime 288230376151711849 := by
  apply lucas_prime _ 13 [2,2,2,3,25703,467245030009] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime25703
    · exact prime467245030009
  · decide +kernel

private theorem prime9233929 : Nat.Prime 9233929 := by
  apply lucas_prime _ 7 [2,2,2,3,3,11,89,131] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime4398046511269 : Nat.Prime 4398046511269 := by
  apply lucas_prime _ 2 [2,2,3,19,2089,9233929] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime9233929
  · decide +kernel

private theorem prime16603 : Nat.Prime 16603 := by
  apply lucas_prime _ 2 [2,3,2767] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime65761 : Nat.Prime 65761 := by
  apply lucas_prime _ 7 [2,2,2,2,2,3,5,137] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime5647 : Nat.Prime 5647 := by
  apply lucas_prime _ 3 [2,3,941] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime7643 : Nat.Prime 7643 := by
  apply lucas_prime _ 2 [2,3821] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime15287 : Nat.Prime 15287 := by
  apply lucas_prime _ 5 [2,7643] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl)
    · norm_num
    · exact prime7643
  · decide +kernel

private theorem prime78361163 : Nat.Prime 78361163 := by
  apply lucas_prime _ 2 [2,11,233,15287] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · exact prime15287
  · decide +kernel

private theorem prime156722327 : Nat.Prime 156722327 := by
  apply lucas_prime _ 5 [2,78361163] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl)
    · norm_num
    · exact prime78361163
  · decide +kernel

private theorem prime24019198012642661 : Nat.Prime 24019198012642661 := by
  apply lucas_prime _ 3 [2,2,5,23,59,5647,156722327] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime5647
    · exact prime156722327
  · decide +kernel

private theorem prime288230376151711933 : Nat.Prime 288230376151711933 := by
  apply lucas_prime _ 5 [2,2,3,24019198012642661] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · exact prime24019198012642661
  · decide +kernel

private theorem prime8747 : Nat.Prime 8747 := by
  apply lucas_prime _ 2 [2,4373] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime262411 : Nat.Prime 262411 := by
  apply lucas_prime _ 7 [2,3,5,8747] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · exact prime8747
  · decide +kernel

private theorem prime941879 : Nat.Prime 941879 := by
  apply lucas_prime _ 7 [2,7,7,7,1373] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime35791403 : Nat.Prime 35791403 := by
  apply lucas_prime _ 2 [2,19,941879] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl)
    · norm_num
    · norm_num
    · exact prime941879
  · decide +kernel

private theorem prime1073742091 : Nat.Prime 1073742091 := by
  apply lucas_prime _ 2 [2,3,5,35791403] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · exact prime35791403
  · decide +kernel

private theorem prime16673 : Nat.Prime 16673 := by
  apply lucas_prime _ 3 [2,2,2,2,2,521] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime65837 : Nat.Prime 65837 := by
  apply lucas_prime _ 2 [2,2,109,151] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime291689 : Nat.Prime 291689 := by
  apply lucas_prime _ 3 [2,2,2,19,19,101] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime2548778483 : Nat.Prime 2548778483 := by
  apply lucas_prime _ 2 [2,17,257,291689] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · exact prime291689
  · decide +kernel

private theorem prime1289681912399 : Nat.Prime 1289681912399 := by
  apply lucas_prime _ 11 [2,11,23,2548778483] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · exact prime2548778483
  · decide +kernel

private theorem prime2579363824799 : Nat.Prime 2579363824799 := by
  apply lucas_prime _ 11 [2,1289681912399] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl)
    · norm_num
    · exact prime1289681912399
  · decide +kernel

private theorem prime4722366482869645213951 : Nat.Prime 4722366482869645213951 := by
  apply lucas_prime _ 6 [2,3,5,5,17,43,59,283,2579363824799] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime2579363824799
  · decide +kernel

private theorem prime16703 : Nat.Prime 16703 := by
  apply lucas_prime _ 5 [2,7,1193] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime155581 : Nat.Prime 155581 := by
  apply lucas_prime _ 6 [2,2,3,5,2593] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime413141 : Nat.Prime 413141 := by
  apply lucas_prime _ 3 [2,2,5,7,13,227] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime148730761 : Nat.Prime 148730761 := by
  apply lucas_prime _ 31 [2,2,2,3,3,5,413141] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime413141
  · decide +kernel

private theorem prime6246691963 : Nat.Prime 6246691963 := by
  apply lucas_prime _ 7 [2,3,7,148730761] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · exact prime148730761
  · decide +kernel

private theorem prime264957899748706583 : Nat.Prime 264957899748706583 := by
  apply lucas_prime _ 5 [2,11,17,19,47,127,6246691963] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime6246691963
  · decide +kernel

private theorem prime785865130654663725179 : Nat.Prime 785865130654663725179 := by
  apply lucas_prime _ 2 [2,1483,264957899748706583] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl)
    · norm_num
    · norm_num
    · exact prime264957899748706583
  · decide +kernel

private theorem prime19807040628566084398385987839 : Nat.Prime 19807040628566084398385987839 := by
  apply lucas_prime _ 3 [2,3,3,3,3,155581,785865130654663725179] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime155581
    · exact prime785865130654663725179
  · decide +kernel

private theorem prime65921 : Nat.Prime 65921 := by
  apply lucas_prime _ 3 [2,2,2,2,2,2,2,5,103] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime26849 : Nat.Prime 26849 := by
  apply lucas_prime _ 3 [2,2,2,2,2,839] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime17179869631 : Nat.Prime 17179869631 := by
  apply lucas_prime _ 13 [2,3,5,7,11,277,26849] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime26849
  · decide +kernel

private theorem prime237069541 : Nat.Prime 237069541 := by
  apply lucas_prime _ 13 [2,2,3,3,5,593,2221] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime3031319 : Nat.Prime 3031319 := by
  apply lucas_prime _ 7 [2,307,4937] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime90939571 : Nat.Prime 90939571 := by
  apply lucas_prime _ 2 [2,3,5,3031319] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · exact prime3031319
  · decide +kernel

private theorem prime884738338673500213619 : Nat.Prime 884738338673500213619 := by
  apply lucas_prime _ 2 [2,17,17,71,90939571,237069541] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime90939571
    · exact prime237069541
  · decide +kernel

private theorem prime644089510554308155514633 : Nat.Prime 644089510554308155514633 := by
  apply lucas_prime _ 3 [2,2,2,7,13,884738338673500213619] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime884738338673500213619
  · decide +kernel

private theorem prime1237940039285380274899124627 : Nat.Prime 1237940039285380274899124627 := by
  apply lucas_prime _ 2 [2,31,31,644089510554308155514633] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · exact prime644089510554308155514633
  · decide +kernel

private theorem prime79589 : Nat.Prime 79589 := by
  apply lucas_prime _ 2 [2,2,101,197] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime159179 : Nat.Prime 159179 := by
  apply lucas_prime _ 2 [2,79589] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl)
    · norm_num
    · exact prime79589
  · decide +kernel

private theorem prime4294967779 : Nat.Prime 4294967779 := by
  apply lucas_prime _ 3 [2,3,3,1499,159179] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime159179
  · decide +kernel

private theorem prime32831 : Nat.Prime 32831 := by
  apply lucas_prime _ 13 [2,5,7,7,67] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime262649 : Nat.Prime 262649 := by
  apply lucas_prime _ 3 [2,2,2,32831] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · exact prime32831
  · decide +kernel

private theorem prime33023 : Nat.Prime 33023 := by
  apply lucas_prime _ 5 [2,11,19,79] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime66047 : Nat.Prime 66047 := by
  apply lucas_prime _ 5 [2,33023] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl)
    · norm_num
    · exact prime33023
  · decide +kernel

private theorem prime16901 : Nat.Prime 16901 := by
  apply lucas_prime _ 2 [2,2,5,5,13,13] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime16903 : Nat.Prime 16903 := by
  apply lucas_prime _ 3 [2,3,3,3,313] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime66067 : Nat.Prime 66067 := by
  apply lucas_prime _ 3 [2,3,7,11,11,13] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime262697 : Nat.Prime 262697 := by
  apply lucas_prime _ 3 [2,2,2,7,4691] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime6361 : Nat.Prime 6361 := by
  apply lucas_prime _ 19 [2,2,2,3,5,53] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime10915477 : Nat.Prime 10915477 := by
  apply lucas_prime _ 2 [2,2,3,11,13,6361] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime6361
  · decide +kernel

private theorem prime52896401543 : Nat.Prime 52896401543 := by
  apply lucas_prime _ 5 [2,2423,10915477] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl)
    · norm_num
    · norm_num
    · exact prime10915477
  · decide +kernel

private theorem prime4503599627371021 : Nat.Prime 4503599627371021 := by
  apply lucas_prime _ 2 [2,2,3,3,5,11,43,52896401543] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime52896401543
  · decide +kernel

private theorem prime262747 : Nat.Prime 262747 := by
  apply lucas_prime _ 2 [2,3,3,11,1327] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime524591 : Nat.Prime 524591 := by
  apply lucas_prime _ 7 [2,5,11,19,251] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime1049183 : Nat.Prime 1049183 := by
  apply lucas_prime _ 5 [2,524591] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl)
    · norm_num
    · exact prime524591
  · decide +kernel

private def large : List ℕ := [65633,
  67108981,
  288230376151711849,
  4398046511269,
  16603,
  65761,
  288230376151711933,
  262411,
  1073742091,
  16673,
  65837,
  4722366482869645213951,
  16703,
  19807040628566084398385987839,
  65921,
  17179869631,
  1237940039285380274899124627,
  4294967779,
  262649,
  66047,
  16901,
  16903,
  66067,
  262697,
  4503599627371021,
  262747,
  1049183]

private theorem large_prime : ∀ p ∈ large, Nat.Prime p := by
  simp only [large, List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact prime65633
  · exact prime67108981
  · exact prime288230376151711849
  · exact prime4398046511269
  · exact prime16603
  · exact prime65761
  · exact prime288230376151711933
  · exact prime262411
  · exact prime1073742091
  · exact prime16673
  · exact prime65837
  · exact prime4722366482869645213951
  · exact prime16703
  · exact prime19807040628566084398385987839
  · exact prime65921
  · exact prime17179869631
  · exact prime1237940039285380274899124627
  · exact prime4294967779
  · exact prime262649
  · exact prime66047
  · exact prime16901
  · exact prime16903
  · exact prime66067
  · exact prime262697
  · exact prime4503599627371021
  · exact prime262747
  · exact prime1049183

-- The six bits at offset 6*m give the exponent index k.
private def packed : ℕ := 0x400041000410020001410810090842010001000c10020400011000410020436400880000430010401010870020801411860470c800010f081040083002003b010010024010011031010020001000c10400430040030800010c50400040c30400821c00400c20400430050020800c10020430010c0b800020420401820230430811c01000040060413810c008420400010008100004400104008101c0431c00021800400020020410810140840c10000800010420400020c004101c00510008100004c0810000830010020811411c0080004000040081040043002005080001003040000000000000000000000000000000000000000000

private def trial (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p ≤ 5000) && (List.range' 2 69).all (fun d => decide (p ≤ d ∨ p % d ≠ 0))

private theorem trial_prime {p : ℕ} (h : trial p = true) : p.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlo, hhi⟩, hall⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
  have hmin := (Nat.minFac_prime (by omega : p ≠ 1)).two_le
  have hb : p.minFac < 71 := by nlinarith
  have hm : p.minFac < p := by nlinarith
  have hd := List.all_eq_true.mp hall p.minFac (by rw [List.mem_range'_1]; omega)
  exact (of_decide_eq_true hd).resolve_left (not_le.mpr hm) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

private def check (m : ℕ) : Bool :=
  let k := (packed >>> (6 * m)) % 64
  let j := (m - k) / 3
  let e := (m - k) % 3
  let p := 4 ^ (k + 1) + (6 * j + 1 + 2 * e)
  decide (m = k + 3 * j + e ∧ e < 2 ∧ (p ∈ large ∨ trial p = true))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem verified : (List.range' 29 301).all check = true := by decide +kernel

theorem OMA.solution : OMA.R_OeisA231201_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi
  have h := List.all_eq_true.mp verified m (by rw [List.mem_range'_1]; omega)
  simp only [check, decide_eq_true_eq] at h
  obtain ⟨heq, he, hp⟩ := h
  let k := (packed >>> (6 * m)) % 64
  refine ⟨k, (m - k) / 3, ⟨(m - k) % 3, he⟩, heq, ?_⟩
  exact hp.elim (large_prime _) trial_prime
