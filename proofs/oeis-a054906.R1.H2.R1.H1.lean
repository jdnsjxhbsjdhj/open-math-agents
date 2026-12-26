import OMAReductions.R_oeis_a054906_R1_H2_R1

-- Credit: @vavo

open OMA.S_oeis_a054906 ArithmeticFunction

private lemma ps {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  simpa [Finset.sum_range_succ, Nat.add_comm] using
    (sigma_one_apply_prime_pow (i := 1) hp)

private def gap (n b : ℕ) : Prop :=
  ∀ x : ℕ, 0 < x → x < b → sigma 1 (x + 2*n) ≠ sigma 1 x + 2*n

private lemma start (n : ℕ) : gap n 1 := by
  intro x hx hx'
  omega

private lemma more {n b : ℕ} (h : gap n b) {u v : ℕ}
    (e : sigma 1 b = u) (f : sigma 1 (b+2*n) = v) (hne : v ≠ u+2*n) :
    gap n (b+1) := by
  intro x hx hb
  by_cases he : x = b
  · rw [he, e, f]
    exact hne
  · exact h x hx (by omega)

private lemma finish (n p : ℕ) (hp : p.Prime) (hq : (p+2*n).Prime)
    (h : gap n p) : aSigma n = aPrime n := by
  have eq (x : ℕ) (a : x.Prime) (b : (x+2*n).Prime) :
      sigma 1 (x+2*n) = sigma 1 x + 2*n := by
    rw [ps a, ps b]
    omega
  unfold aSigma aPrime
  have a : IsLeast {x : ℕ | 0 < x ∧ sigma 1 (x+2*n) = sigma 1 x + 2*n} p := by
    refine ⟨⟨hp.pos, eq p hp hq⟩, ?_⟩
    intro x hx
    exact le_of_not_gt fun lt => h x hx.1 lt hx.2
  have b : IsLeast {x : ℕ | x.Prime ∧ (x+2*n).Prime} p := by
    refine ⟨⟨hp, hq⟩, ?_⟩
    intro x hx
    exact le_of_not_gt fun lt => h x hx.1.pos lt (eq x hx.1 hx.2)
  exact a.csInf_eq.trans b.csInf_eq.symm

private lemma s1 : sigma 1 1 = 1 := by simp
private lemma s3 : sigma 1 3 = 4 := ps (by norm_num)
private lemma s2 : sigma 1 2 = 3 := ps (by norm_num)
private lemma s4 : sigma 1 4 = 7 := by
  rw [show 4 = 2^2 by decide]
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2)]
  decide
private lemma s5 : sigma 1 5 = 6 := ps (by norm_num)
private lemma s6 : sigma 1 6 = 12 := by
  change sigma 1 (2*3) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 3), s2, s3]
  decide
private lemma s7 : sigma 1 7 = 8 := ps (by norm_num)
private lemma s8 : sigma 1 8 = 15 := by
  rw [show 8 = 2^3 by decide]
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2)]
  decide
private lemma s9 : sigma 1 9 = 13 := by
  rw [show 9 = 3^2 by decide]
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3)]
  decide
private lemma s10 : sigma 1 10 = 18 := by
  change sigma 1 (2*5) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 5), s2, s5]
  decide
private lemma s11 : sigma 1 11 = 12 := ps (by norm_num)
private lemma s12 : sigma 1 12 = 28 := by
  change sigma 1 (4*3) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 3), s4, s3]
  decide
private lemma s13 : sigma 1 13 = 14 := ps (by norm_num)
private lemma s14 : sigma 1 14 = 24 := by
  change sigma 1 (2*7) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 7), s2, s7]
  decide
private lemma s15 : sigma 1 15 = 24 := by
  change sigma 1 (3*5) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 5), s3, s5]
  decide
private lemma s16 : sigma 1 16 = 31 := by
  rw [show 16 = 2^4 by decide]
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2)]
  decide
private lemma s17 : sigma 1 17 = 18 := ps (by norm_num)
private lemma s18 : sigma 1 18 = 39 := by
  change sigma 1 (2*9) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 9), s2, s9]
  decide
private lemma s19 : sigma 1 19 = 20 := ps (by norm_num)
private lemma s20 : sigma 1 20 = 42 := by
  change sigma 1 (4*5) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 5), s4, s5]
  decide
private lemma s21 : sigma 1 21 = 32 := by
  change sigma 1 (3*7) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 7), s3, s7]
  decide
private lemma s22 : sigma 1 22 = 36 := by
  change sigma 1 (2*11) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 11), s2, s11]
  decide
private lemma s23 : sigma 1 23 = 24 := ps (by norm_num)
private lemma s24 : sigma 1 24 = 60 := by
  change sigma 1 (8*3) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 3), s8, s3]
  decide
private lemma s25 : sigma 1 25 = 31 := by
  rw [show 25 = 5^2 by decide]
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
  decide
private lemma s26 : sigma 1 26 = 42 := by
  change sigma 1 (2*13) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 13), s2, s13]
  decide
private lemma s27 : sigma 1 27 = 40 := by
  rw [show 27 = 3^3 by decide]
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3)]
  decide
private lemma s28 : sigma 1 28 = 56 := by
  change sigma 1 (4*7) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 7), s4, s7]
  decide
private lemma s29 : sigma 1 29 = 30 := ps (by norm_num)
private lemma s30 : sigma 1 30 = 72 := by
  change sigma 1 (2*15) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 15), s2, s15]
  decide
private lemma s31 : sigma 1 31 = 32 := ps (by norm_num)
private lemma s32 : sigma 1 32 = 63 := by
  rw [show 32 = 2^5 by decide]
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2)]
  decide
private lemma s33 : sigma 1 33 = 48 := by
  change sigma 1 (3*11) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 11), s3, s11]
  decide
private lemma s34 : sigma 1 34 = 54 := by
  change sigma 1 (2*17) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 17), s2, s17]
  decide
private lemma s35 : sigma 1 35 = 48 := by
  change sigma 1 (5*7) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 7), s5, s7]
  decide
private lemma s36 : sigma 1 36 = 91 := by
  change sigma 1 (4*9) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 9), s4, s9]
  decide
private lemma s37 : sigma 1 37 = 38 := ps (by norm_num)
private lemma s38 : sigma 1 38 = 60 := by
  change sigma 1 (2*19) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 19), s2, s19]
  decide
private lemma s39 : sigma 1 39 = 56 := by
  change sigma 1 (3*13) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 13), s3, s13]
  decide
private lemma s40 : sigma 1 40 = 90 := by
  change sigma 1 (8*5) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 5), s8, s5]
  decide
private lemma s41 : sigma 1 41 = 42 := ps (by norm_num)
private lemma s42 : sigma 1 42 = 96 := by
  change sigma 1 (2*21) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 21), s2, s21]
  decide
private lemma s43 : sigma 1 43 = 44 := ps (by norm_num)
private lemma s44 : sigma 1 44 = 84 := by
  change sigma 1 (4*11) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 11), s4, s11]
  decide
private lemma s45 : sigma 1 45 = 78 := by
  change sigma 1 (9*5) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 5), s9, s5]
  decide
private lemma s46 : sigma 1 46 = 72 := by
  change sigma 1 (2*23) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 23), s2, s23]
  decide
private lemma s47 : sigma 1 47 = 48 := ps (by norm_num)
private lemma s48 : sigma 1 48 = 124 := by
  change sigma 1 (16*3) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 16 3), s16, s3]
  decide
private lemma s49 : sigma 1 49 = 57 := by
  rw [show 49 = 7^2 by decide]
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
  decide
private lemma s50 : sigma 1 50 = 93 := by
  change sigma 1 (2*25) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 25), s2, s25]
  decide
private lemma s51 : sigma 1 51 = 72 := by
  change sigma 1 (3*17) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 17), s3, s17]
  decide
private lemma s52 : sigma 1 52 = 98 := by
  change sigma 1 (4*13) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 13), s4, s13]
  decide
private lemma s53 : sigma 1 53 = 54 := ps (by norm_num)
private lemma s54 : sigma 1 54 = 120 := by
  change sigma 1 (2*27) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 27), s2, s27]
  decide
private lemma s55 : sigma 1 55 = 72 := by
  change sigma 1 (5*11) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 11), s5, s11]
  decide
private lemma s56 : sigma 1 56 = 120 := by
  change sigma 1 (8*7) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 7), s8, s7]
  decide
private lemma s57 : sigma 1 57 = 80 := by
  change sigma 1 (3*19) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 19), s3, s19]
  decide
private lemma s58 : sigma 1 58 = 90 := by
  change sigma 1 (2*29) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 29), s2, s29]
  decide
private lemma s59 : sigma 1 59 = 60 := ps (by norm_num)
private lemma s60 : sigma 1 60 = 168 := by
  change sigma 1 (4*15) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 15), s4, s15]
  decide
private lemma s61 : sigma 1 61 = 62 := ps (by norm_num)
private lemma s62 : sigma 1 62 = 96 := by
  change sigma 1 (2*31) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 31), s2, s31]
  decide
private lemma s63 : sigma 1 63 = 104 := by
  change sigma 1 (9*7) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 7), s9, s7]
  decide
private lemma s64 : sigma 1 64 = 127 := by
  rw [show 64 = 2^6 by decide]
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2)]
  decide
private lemma s65 : sigma 1 65 = 84 := by
  change sigma 1 (5*13) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 13), s5, s13]
  decide
private lemma s66 : sigma 1 66 = 144 := by
  change sigma 1 (2*33) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 33), s2, s33]
  decide
private lemma s67 : sigma 1 67 = 68 := ps (by norm_num)
private lemma s68 : sigma 1 68 = 126 := by
  change sigma 1 (4*17) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 17), s4, s17]
  decide
private lemma s69 : sigma 1 69 = 96 := by
  change sigma 1 (3*23) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 23), s3, s23]
  decide
private lemma s70 : sigma 1 70 = 144 := by
  change sigma 1 (2*35) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 35), s2, s35]
  decide
private lemma s71 : sigma 1 71 = 72 := ps (by norm_num)
private lemma s72 : sigma 1 72 = 195 := by
  change sigma 1 (8*9) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 9), s8, s9]
  decide
private lemma s73 : sigma 1 73 = 74 := ps (by norm_num)
private lemma s74 : sigma 1 74 = 114 := by
  change sigma 1 (2*37) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 37), s2, s37]
  decide
private lemma s75 : sigma 1 75 = 124 := by
  change sigma 1 (3*25) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 25), s3, s25]
  decide
private lemma s76 : sigma 1 76 = 140 := by
  change sigma 1 (4*19) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 19), s4, s19]
  decide
private lemma s77 : sigma 1 77 = 96 := by
  change sigma 1 (7*11) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 7 11), s7, s11]
  decide
private lemma s78 : sigma 1 78 = 168 := by
  change sigma 1 (2*39) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 39), s2, s39]
  decide
private lemma s79 : sigma 1 79 = 80 := ps (by norm_num)
private lemma s80 : sigma 1 80 = 186 := by
  change sigma 1 (16*5) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 16 5), s16, s5]
  decide
private lemma s81 : sigma 1 81 = 121 := by
  rw [show 81 = 3^4 by decide]
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3)]
  decide
private lemma s82 : sigma 1 82 = 126 := by
  change sigma 1 (2*41) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 41), s2, s41]
  decide
private lemma s83 : sigma 1 83 = 84 := ps (by norm_num)
private lemma s84 : sigma 1 84 = 224 := by
  change sigma 1 (4*21) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 21), s4, s21]
  decide
private lemma s85 : sigma 1 85 = 108 := by
  change sigma 1 (5*17) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 17), s5, s17]
  decide
private lemma s86 : sigma 1 86 = 132 := by
  change sigma 1 (2*43) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 43), s2, s43]
  decide
private lemma s87 : sigma 1 87 = 120 := by
  change sigma 1 (3*29) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 29), s3, s29]
  decide
private lemma s88 : sigma 1 88 = 180 := by
  change sigma 1 (8*11) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 11), s8, s11]
  decide
private lemma s89 : sigma 1 89 = 90 := ps (by norm_num)
private lemma s90 : sigma 1 90 = 234 := by
  change sigma 1 (2*45) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 45), s2, s45]
  decide
private lemma s91 : sigma 1 91 = 112 := by
  change sigma 1 (7*13) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 7 13), s7, s13]
  decide
private lemma s92 : sigma 1 92 = 168 := by
  change sigma 1 (4*23) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 23), s4, s23]
  decide
private lemma s93 : sigma 1 93 = 128 := by
  change sigma 1 (3*31) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 31), s3, s31]
  decide
private lemma s94 : sigma 1 94 = 144 := by
  change sigma 1 (2*47) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 47), s2, s47]
  decide
private lemma s95 : sigma 1 95 = 120 := by
  change sigma 1 (5*19) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 19), s5, s19]
  decide
private lemma s96 : sigma 1 96 = 252 := by
  change sigma 1 (32*3) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 32 3), s32, s3]
  decide
private lemma s97 : sigma 1 97 = 98 := ps (by norm_num)
private lemma s98 : sigma 1 98 = 171 := by
  change sigma 1 (2*49) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 49), s2, s49]
  decide
private lemma s99 : sigma 1 99 = 156 := by
  change sigma 1 (9*11) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 11), s9, s11]
  decide
private lemma s100 : sigma 1 100 = 217 := by
  change sigma 1 (4*25) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 25), s4, s25]
  decide
private lemma s101 : sigma 1 101 = 102 := ps (by norm_num)
private lemma s102 : sigma 1 102 = 216 := by
  change sigma 1 (2*51) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 51), s2, s51]
  decide
private lemma s103 : sigma 1 103 = 104 := ps (by norm_num)
private lemma s104 : sigma 1 104 = 210 := by
  change sigma 1 (8*13) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 13), s8, s13]
  decide
private lemma s105 : sigma 1 105 = 192 := by
  change sigma 1 (3*35) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 35), s3, s35]
  decide
private lemma s106 : sigma 1 106 = 162 := by
  change sigma 1 (2*53) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 53), s2, s53]
  decide
private lemma s107 : sigma 1 107 = 108 := ps (by norm_num)
private lemma s108 : sigma 1 108 = 280 := by
  change sigma 1 (4*27) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 27), s4, s27]
  decide
private lemma s109 : sigma 1 109 = 110 := ps (by norm_num)
private lemma s110 : sigma 1 110 = 216 := by
  change sigma 1 (2*55) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 55), s2, s55]
  decide
private lemma s111 : sigma 1 111 = 152 := by
  change sigma 1 (3*37) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 37), s3, s37]
  decide
private lemma s112 : sigma 1 112 = 248 := by
  change sigma 1 (16*7) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 16 7), s16, s7]
  decide
private lemma s113 : sigma 1 113 = 114 := ps (by norm_num)
private lemma s114 : sigma 1 114 = 240 := by
  change sigma 1 (2*57) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 57), s2, s57]
  decide
private lemma s115 : sigma 1 115 = 144 := by
  change sigma 1 (5*23) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 23), s5, s23]
  decide
private lemma s116 : sigma 1 116 = 210 := by
  change sigma 1 (4*29) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 29), s4, s29]
  decide
private lemma s117 : sigma 1 117 = 182 := by
  change sigma 1 (9*13) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 13), s9, s13]
  decide
private lemma s118 : sigma 1 118 = 180 := by
  change sigma 1 (2*59) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 59), s2, s59]
  decide
private lemma s119 : sigma 1 119 = 144 := by
  change sigma 1 (7*17) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 7 17), s7, s17]
  decide
private lemma s120 : sigma 1 120 = 360 := by
  change sigma 1 (8*15) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 15), s8, s15]
  decide
private lemma s121 : sigma 1 121 = 133 := by
  rw [show 121 = 11^2 by decide]
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
  decide
private lemma s122 : sigma 1 122 = 186 := by
  change sigma 1 (2*61) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 61), s2, s61]
  decide
private lemma s123 : sigma 1 123 = 168 := by
  change sigma 1 (3*41) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 41), s3, s41]
  decide
private lemma s124 : sigma 1 124 = 224 := by
  change sigma 1 (4*31) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 31), s4, s31]
  decide
private lemma s125 : sigma 1 125 = 156 := by
  rw [show 125 = 5^3 by decide]
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
  decide
private lemma s126 : sigma 1 126 = 312 := by
  change sigma 1 (2*63) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 63), s2, s63]
  decide
private lemma s127 : sigma 1 127 = 128 := ps (by norm_num)
private lemma s128 : sigma 1 128 = 255 := by
  rw [show 128 = 2^7 by decide]
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2)]
  decide
private lemma s129 : sigma 1 129 = 176 := by
  change sigma 1 (3*43) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 43), s3, s43]
  decide
private lemma s130 : sigma 1 130 = 252 := by
  change sigma 1 (2*65) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 65), s2, s65]
  decide
private lemma s131 : sigma 1 131 = 132 := ps (by norm_num)
private lemma s132 : sigma 1 132 = 336 := by
  change sigma 1 (4*33) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 33), s4, s33]
  decide
private lemma s133 : sigma 1 133 = 160 := by
  change sigma 1 (7*19) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 7 19), s7, s19]
  decide
private lemma s134 : sigma 1 134 = 204 := by
  change sigma 1 (2*67) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 67), s2, s67]
  decide
private lemma s135 : sigma 1 135 = 240 := by
  change sigma 1 (27*5) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 27 5), s27, s5]
  decide
private lemma s136 : sigma 1 136 = 270 := by
  change sigma 1 (8*17) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 17), s8, s17]
  decide
private lemma s137 : sigma 1 137 = 138 := ps (by norm_num)
private lemma s138 : sigma 1 138 = 288 := by
  change sigma 1 (2*69) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 69), s2, s69]
  decide
private lemma s139 : sigma 1 139 = 140 := ps (by norm_num)
private lemma s140 : sigma 1 140 = 336 := by
  change sigma 1 (4*35) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 35), s4, s35]
  decide
private lemma s141 : sigma 1 141 = 192 := by
  change sigma 1 (3*47) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 47), s3, s47]
  decide
private lemma s142 : sigma 1 142 = 216 := by
  change sigma 1 (2*71) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 71), s2, s71]
  decide
private lemma s143 : sigma 1 143 = 168 := by
  change sigma 1 (11*13) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 11 13), s11, s13]
  decide
private lemma s144 : sigma 1 144 = 403 := by
  change sigma 1 (16*9) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 16 9), s16, s9]
  decide
private lemma s145 : sigma 1 145 = 180 := by
  change sigma 1 (5*29) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 29), s5, s29]
  decide
private lemma s146 : sigma 1 146 = 222 := by
  change sigma 1 (2*73) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 73), s2, s73]
  decide
private lemma s147 : sigma 1 147 = 228 := by
  change sigma 1 (3*49) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 49), s3, s49]
  decide
private lemma s148 : sigma 1 148 = 266 := by
  change sigma 1 (4*37) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 37), s4, s37]
  decide
private lemma s149 : sigma 1 149 = 150 := ps (by norm_num)
private lemma s150 : sigma 1 150 = 372 := by
  change sigma 1 (2*75) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 75), s2, s75]
  decide
private lemma s151 : sigma 1 151 = 152 := ps (by norm_num)
private lemma s152 : sigma 1 152 = 300 := by
  change sigma 1 (8*19) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 19), s8, s19]
  decide
private lemma s153 : sigma 1 153 = 234 := by
  change sigma 1 (9*17) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 17), s9, s17]
  decide
private lemma s154 : sigma 1 154 = 288 := by
  change sigma 1 (2*77) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 77), s2, s77]
  decide
private lemma s155 : sigma 1 155 = 192 := by
  change sigma 1 (5*31) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 31), s5, s31]
  decide
private lemma s156 : sigma 1 156 = 392 := by
  change sigma 1 (4*39) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 39), s4, s39]
  decide
private lemma s157 : sigma 1 157 = 158 := ps (by norm_num)
private lemma s158 : sigma 1 158 = 240 := by
  change sigma 1 (2*79) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 79), s2, s79]
  decide
private lemma s159 : sigma 1 159 = 216 := by
  change sigma 1 (3*53) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 53), s3, s53]
  decide
private lemma s160 : sigma 1 160 = 378 := by
  change sigma 1 (32*5) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 32 5), s32, s5]
  decide
private lemma s161 : sigma 1 161 = 192 := by
  change sigma 1 (7*23) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 7 23), s7, s23]
  decide
private lemma s162 : sigma 1 162 = 363 := by
  change sigma 1 (2*81) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 81), s2, s81]
  decide
private lemma s163 : sigma 1 163 = 164 := ps (by norm_num)
private lemma s164 : sigma 1 164 = 294 := by
  change sigma 1 (4*41) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 41), s4, s41]
  decide
private lemma s165 : sigma 1 165 = 288 := by
  change sigma 1 (3*55) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 55), s3, s55]
  decide
private lemma s166 : sigma 1 166 = 252 := by
  change sigma 1 (2*83) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 83), s2, s83]
  decide
private lemma s167 : sigma 1 167 = 168 := ps (by norm_num)
private lemma s168 : sigma 1 168 = 480 := by
  change sigma 1 (8*21) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 21), s8, s21]
  decide
private lemma s169 : sigma 1 169 = 183 := by
  rw [show 169 = 13^2 by decide]
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13)]
  decide
private lemma s170 : sigma 1 170 = 324 := by
  change sigma 1 (2*85) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 85), s2, s85]
  decide
private lemma s171 : sigma 1 171 = 260 := by
  change sigma 1 (9*19) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 19), s9, s19]
  decide
private lemma s172 : sigma 1 172 = 308 := by
  change sigma 1 (4*43) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 43), s4, s43]
  decide
private lemma s173 : sigma 1 173 = 174 := ps (by norm_num)
private lemma s174 : sigma 1 174 = 360 := by
  change sigma 1 (2*87) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 87), s2, s87]
  decide
private lemma s175 : sigma 1 175 = 248 := by
  change sigma 1 (25*7) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 25 7), s25, s7]
  decide
private lemma s176 : sigma 1 176 = 372 := by
  change sigma 1 (16*11) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 16 11), s16, s11]
  decide
private lemma s177 : sigma 1 177 = 240 := by
  change sigma 1 (3*59) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 59), s3, s59]
  decide
private lemma s178 : sigma 1 178 = 270 := by
  change sigma 1 (2*89) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 89), s2, s89]
  decide
private lemma s179 : sigma 1 179 = 180 := ps (by norm_num)
private lemma s180 : sigma 1 180 = 546 := by
  change sigma 1 (4*45) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 45), s4, s45]
  decide
private lemma s181 : sigma 1 181 = 182 := ps (by norm_num)
private lemma s182 : sigma 1 182 = 336 := by
  change sigma 1 (2*91) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 91), s2, s91]
  decide
private lemma s183 : sigma 1 183 = 248 := by
  change sigma 1 (3*61) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 61), s3, s61]
  decide
private lemma s184 : sigma 1 184 = 360 := by
  change sigma 1 (8*23) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 23), s8, s23]
  decide
private lemma s185 : sigma 1 185 = 228 := by
  change sigma 1 (5*37) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 37), s5, s37]
  decide
private lemma s186 : sigma 1 186 = 384 := by
  change sigma 1 (2*93) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 93), s2, s93]
  decide
private lemma s187 : sigma 1 187 = 216 := by
  change sigma 1 (11*17) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 11 17), s11, s17]
  decide
private lemma s188 : sigma 1 188 = 336 := by
  change sigma 1 (4*47) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 47), s4, s47]
  decide
private lemma s189 : sigma 1 189 = 320 := by
  change sigma 1 (27*7) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 27 7), s27, s7]
  decide
private lemma s190 : sigma 1 190 = 360 := by
  change sigma 1 (2*95) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 95), s2, s95]
  decide
private lemma s191 : sigma 1 191 = 192 := ps (by norm_num)
private lemma s192 : sigma 1 192 = 508 := by
  change sigma 1 (64*3) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 64 3), s64, s3]
  decide
private lemma s193 : sigma 1 193 = 194 := ps (by norm_num)
private lemma s194 : sigma 1 194 = 294 := by
  change sigma 1 (2*97) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 97), s2, s97]
  decide
private lemma s195 : sigma 1 195 = 336 := by
  change sigma 1 (3*65) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 65), s3, s65]
  decide
private lemma s196 : sigma 1 196 = 399 := by
  change sigma 1 (4*49) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 49), s4, s49]
  decide
private lemma s197 : sigma 1 197 = 198 := ps (by norm_num)
private lemma s198 : sigma 1 198 = 468 := by
  change sigma 1 (2*99) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 99), s2, s99]
  decide
private lemma s199 : sigma 1 199 = 200 := ps (by norm_num)
private lemma s200 : sigma 1 200 = 465 := by
  change sigma 1 (8*25) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 25), s8, s25]
  decide
private lemma s201 : sigma 1 201 = 272 := by
  change sigma 1 (3*67) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 67), s3, s67]
  decide
private lemma s202 : sigma 1 202 = 306 := by
  change sigma 1 (2*101) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 101), s2, s101]
  decide
private lemma s203 : sigma 1 203 = 240 := by
  change sigma 1 (7*29) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 7 29), s7, s29]
  decide
private lemma s204 : sigma 1 204 = 504 := by
  change sigma 1 (4*51) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 51), s4, s51]
  decide
private lemma s205 : sigma 1 205 = 252 := by
  change sigma 1 (5*41) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 41), s5, s41]
  decide
private lemma s206 : sigma 1 206 = 312 := by
  change sigma 1 (2*103) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 103), s2, s103]
  decide
private lemma s207 : sigma 1 207 = 312 := by
  change sigma 1 (9*23) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 23), s9, s23]
  decide
private lemma s208 : sigma 1 208 = 434 := by
  change sigma 1 (16*13) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 16 13), s16, s13]
  decide
private lemma s209 : sigma 1 209 = 240 := by
  change sigma 1 (11*19) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 11 19), s11, s19]
  decide
private lemma s210 : sigma 1 210 = 576 := by
  change sigma 1 (2*105) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 105), s2, s105]
  decide
private lemma s211 : sigma 1 211 = 212 := ps (by norm_num)
private lemma s212 : sigma 1 212 = 378 := by
  change sigma 1 (4*53) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 53), s4, s53]
  decide
private lemma s213 : sigma 1 213 = 288 := by
  change sigma 1 (3*71) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 71), s3, s71]
  decide
private lemma s214 : sigma 1 214 = 324 := by
  change sigma 1 (2*107) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 107), s2, s107]
  decide
private lemma s215 : sigma 1 215 = 264 := by
  change sigma 1 (5*43) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 43), s5, s43]
  decide
private lemma s216 : sigma 1 216 = 600 := by
  change sigma 1 (8*27) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 27), s8, s27]
  decide
private lemma s217 : sigma 1 217 = 256 := by
  change sigma 1 (7*31) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 7 31), s7, s31]
  decide
private lemma s218 : sigma 1 218 = 330 := by
  change sigma 1 (2*109) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 109), s2, s109]
  decide
private lemma s219 : sigma 1 219 = 296 := by
  change sigma 1 (3*73) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 73), s3, s73]
  decide
private lemma s220 : sigma 1 220 = 504 := by
  change sigma 1 (4*55) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 55), s4, s55]
  decide
private lemma s221 : sigma 1 221 = 252 := by
  change sigma 1 (13*17) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 13 17), s13, s17]
  decide
private lemma s222 : sigma 1 222 = 456 := by
  change sigma 1 (2*111) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 111), s2, s111]
  decide
private lemma s223 : sigma 1 223 = 224 := ps (by norm_num)
private lemma s224 : sigma 1 224 = 504 := by
  change sigma 1 (32*7) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 32 7), s32, s7]
  decide
private lemma s225 : sigma 1 225 = 403 := by
  change sigma 1 (9*25) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 25), s9, s25]
  decide
private lemma s226 : sigma 1 226 = 342 := by
  change sigma 1 (2*113) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 113), s2, s113]
  decide
private lemma s227 : sigma 1 227 = 228 := ps (by norm_num)
private lemma s228 : sigma 1 228 = 560 := by
  change sigma 1 (4*57) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 57), s4, s57]
  decide
private lemma s229 : sigma 1 229 = 230 := ps (by norm_num)
private lemma s230 : sigma 1 230 = 432 := by
  change sigma 1 (2*115) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 115), s2, s115]
  decide
private lemma s231 : sigma 1 231 = 384 := by
  change sigma 1 (3*77) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 77), s3, s77]
  decide
private lemma s232 : sigma 1 232 = 450 := by
  change sigma 1 (8*29) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 29), s8, s29]
  decide
private lemma s233 : sigma 1 233 = 234 := ps (by norm_num)
private lemma s234 : sigma 1 234 = 546 := by
  change sigma 1 (2*117) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 117), s2, s117]
  decide
private lemma s235 : sigma 1 235 = 288 := by
  change sigma 1 (5*47) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 47), s5, s47]
  decide
private lemma s236 : sigma 1 236 = 420 := by
  change sigma 1 (4*59) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 59), s4, s59]
  decide
private lemma s237 : sigma 1 237 = 320 := by
  change sigma 1 (3*79) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 79), s3, s79]
  decide
private lemma s238 : sigma 1 238 = 432 := by
  change sigma 1 (2*119) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 119), s2, s119]
  decide
private lemma s239 : sigma 1 239 = 240 := ps (by norm_num)
private lemma s240 : sigma 1 240 = 744 := by
  change sigma 1 (16*15) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 16 15), s16, s15]
  decide
private lemma s241 : sigma 1 241 = 242 := ps (by norm_num)
private lemma s242 : sigma 1 242 = 399 := by
  change sigma 1 (2*121) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 121), s2, s121]
  decide
private lemma s243 : sigma 1 243 = 364 := by
  rw [show 243 = 3^5 by decide]
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3)]
  decide
private lemma s244 : sigma 1 244 = 434 := by
  change sigma 1 (4*61) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 61), s4, s61]
  decide
private lemma s245 : sigma 1 245 = 342 := by
  change sigma 1 (5*49) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 49), s5, s49]
  decide
private lemma s246 : sigma 1 246 = 504 := by
  change sigma 1 (2*123) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 123), s2, s123]
  decide
private lemma s247 : sigma 1 247 = 280 := by
  change sigma 1 (13*19) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 13 19), s13, s19]
  decide
private lemma s248 : sigma 1 248 = 480 := by
  change sigma 1 (8*31) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 31), s8, s31]
  decide
private lemma s249 : sigma 1 249 = 336 := by
  change sigma 1 (3*83) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 83), s3, s83]
  decide
private lemma s250 : sigma 1 250 = 468 := by
  change sigma 1 (2*125) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 125), s2, s125]
  decide
private lemma s251 : sigma 1 251 = 252 := ps (by norm_num)
private lemma s252 : sigma 1 252 = 728 := by
  change sigma 1 (4*63) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 63), s4, s63]
  decide
private lemma s253 : sigma 1 253 = 288 := by
  change sigma 1 (11*23) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 11 23), s11, s23]
  decide
private lemma s254 : sigma 1 254 = 384 := by
  change sigma 1 (2*127) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 127), s2, s127]
  decide
private lemma s255 : sigma 1 255 = 432 := by
  change sigma 1 (3*85) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 85), s3, s85]
  decide
private lemma s256 : sigma 1 256 = 511 := by
  rw [show 256 = 2^8 by decide]
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2)]
  decide
private lemma s257 : sigma 1 257 = 258 := ps (by norm_num)
private lemma s258 : sigma 1 258 = 528 := by
  change sigma 1 (2*129) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 129), s2, s129]
  decide
private lemma s259 : sigma 1 259 = 304 := by
  change sigma 1 (7*37) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 7 37), s7, s37]
  decide
private lemma s260 : sigma 1 260 = 588 := by
  change sigma 1 (4*65) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 65), s4, s65]
  decide
private lemma s261 : sigma 1 261 = 390 := by
  change sigma 1 (9*29) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 29), s9, s29]
  decide
private lemma s262 : sigma 1 262 = 396 := by
  change sigma 1 (2*131) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 131), s2, s131]
  decide
private lemma s263 : sigma 1 263 = 264 := ps (by norm_num)
private lemma s264 : sigma 1 264 = 720 := by
  change sigma 1 (8*33) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 33), s8, s33]
  decide
private lemma s265 : sigma 1 265 = 324 := by
  change sigma 1 (5*53) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 53), s5, s53]
  decide
private lemma s266 : sigma 1 266 = 480 := by
  change sigma 1 (2*133) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 133), s2, s133]
  decide
private lemma s267 : sigma 1 267 = 360 := by
  change sigma 1 (3*89) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 89), s3, s89]
  decide
private lemma s268 : sigma 1 268 = 476 := by
  change sigma 1 (4*67) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 67), s4, s67]
  decide
private lemma s269 : sigma 1 269 = 270 := ps (by norm_num)
private lemma s270 : sigma 1 270 = 720 := by
  change sigma 1 (2*135) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 135), s2, s135]
  decide
private lemma s271 : sigma 1 271 = 272 := ps (by norm_num)
private lemma s272 : sigma 1 272 = 558 := by
  change sigma 1 (16*17) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 16 17), s16, s17]
  decide
private lemma s273 : sigma 1 273 = 448 := by
  change sigma 1 (3*91) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 91), s3, s91]
  decide
private lemma s274 : sigma 1 274 = 414 := by
  change sigma 1 (2*137) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 137), s2, s137]
  decide
private lemma s275 : sigma 1 275 = 372 := by
  change sigma 1 (25*11) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 25 11), s25, s11]
  decide
private lemma s276 : sigma 1 276 = 672 := by
  change sigma 1 (4*69) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 69), s4, s69]
  decide
private lemma s277 : sigma 1 277 = 278 := ps (by norm_num)
private lemma s278 : sigma 1 278 = 420 := by
  change sigma 1 (2*139) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 139), s2, s139]
  decide
private lemma s279 : sigma 1 279 = 416 := by
  change sigma 1 (9*31) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 31), s9, s31]
  decide
private lemma s280 : sigma 1 280 = 720 := by
  change sigma 1 (8*35) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 35), s8, s35]
  decide
private lemma s281 : sigma 1 281 = 282 := ps (by norm_num)
private lemma s282 : sigma 1 282 = 576 := by
  change sigma 1 (2*141) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 141), s2, s141]
  decide
private lemma s283 : sigma 1 283 = 284 := ps (by norm_num)
private lemma s284 : sigma 1 284 = 504 := by
  change sigma 1 (4*71) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 71), s4, s71]
  decide
private lemma s285 : sigma 1 285 = 480 := by
  change sigma 1 (3*95) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 95), s3, s95]
  decide
private lemma s286 : sigma 1 286 = 504 := by
  change sigma 1 (2*143) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 143), s2, s143]
  decide
private lemma s287 : sigma 1 287 = 336 := by
  change sigma 1 (7*41) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 7 41), s7, s41]
  decide
private lemma s288 : sigma 1 288 = 819 := by
  change sigma 1 (32*9) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 32 9), s32, s9]
  decide
private lemma s289 : sigma 1 289 = 307 := by
  rw [show 289 = 17^2 by decide]
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 17)]
  decide
private lemma s290 : sigma 1 290 = 540 := by
  change sigma 1 (2*145) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 145), s2, s145]
  decide
private lemma s291 : sigma 1 291 = 392 := by
  change sigma 1 (3*97) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 97), s3, s97]
  decide
private lemma s292 : sigma 1 292 = 518 := by
  change sigma 1 (4*73) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 73), s4, s73]
  decide
private lemma s293 : sigma 1 293 = 294 := ps (by norm_num)
private lemma s294 : sigma 1 294 = 684 := by
  change sigma 1 (2*147) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 147), s2, s147]
  decide
private lemma s295 : sigma 1 295 = 360 := by
  change sigma 1 (5*59) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 59), s5, s59]
  decide
private lemma s296 : sigma 1 296 = 570 := by
  change sigma 1 (8*37) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 37), s8, s37]
  decide
private lemma s297 : sigma 1 297 = 480 := by
  change sigma 1 (27*11) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 27 11), s27, s11]
  decide
private lemma s298 : sigma 1 298 = 450 := by
  change sigma 1 (2*149) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 149), s2, s149]
  decide
private lemma s299 : sigma 1 299 = 336 := by
  change sigma 1 (13*23) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 13 23), s13, s23]
  decide
private lemma s300 : sigma 1 300 = 868 := by
  change sigma 1 (4*75) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 75), s4, s75]
  decide
private lemma s301 : sigma 1 301 = 352 := by
  change sigma 1 (7*43) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 7 43), s7, s43]
  decide
private lemma s302 : sigma 1 302 = 456 := by
  change sigma 1 (2*151) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 151), s2, s151]
  decide
private lemma s303 : sigma 1 303 = 408 := by
  change sigma 1 (3*101) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 101), s3, s101]
  decide
private lemma s304 : sigma 1 304 = 620 := by
  change sigma 1 (16*19) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 16 19), s16, s19]
  decide
private lemma s305 : sigma 1 305 = 372 := by
  change sigma 1 (5*61) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 61), s5, s61]
  decide
private lemma s306 : sigma 1 306 = 702 := by
  change sigma 1 (2*153) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 153), s2, s153]
  decide
private lemma s307 : sigma 1 307 = 308 := ps (by norm_num)
private lemma s308 : sigma 1 308 = 672 := by
  change sigma 1 (4*77) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 77), s4, s77]
  decide
private lemma s309 : sigma 1 309 = 416 := by
  change sigma 1 (3*103) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 103), s3, s103]
  decide
private lemma s310 : sigma 1 310 = 576 := by
  change sigma 1 (2*155) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 155), s2, s155]
  decide
private lemma s311 : sigma 1 311 = 312 := ps (by norm_num)
private lemma s312 : sigma 1 312 = 840 := by
  change sigma 1 (8*39) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 39), s8, s39]
  decide
private lemma s313 : sigma 1 313 = 314 := ps (by norm_num)
private lemma s314 : sigma 1 314 = 474 := by
  change sigma 1 (2*157) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 157), s2, s157]
  decide
private lemma s315 : sigma 1 315 = 624 := by
  change sigma 1 (9*35) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 35), s9, s35]
  decide
private lemma s316 : sigma 1 316 = 560 := by
  change sigma 1 (4*79) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 79), s4, s79]
  decide
private lemma s317 : sigma 1 317 = 318 := ps (by norm_num)
private lemma s318 : sigma 1 318 = 648 := by
  change sigma 1 (2*159) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 159), s2, s159]
  decide
private lemma s319 : sigma 1 319 = 360 := by
  change sigma 1 (11*29) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 11 29), s11, s29]
  decide
private lemma s320 : sigma 1 320 = 762 := by
  change sigma 1 (64*5) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 64 5), s64, s5]
  decide
private lemma s321 : sigma 1 321 = 432 := by
  change sigma 1 (3*107) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 107), s3, s107]
  decide
private lemma s322 : sigma 1 322 = 576 := by
  change sigma 1 (2*161) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 161), s2, s161]
  decide
private lemma s323 : sigma 1 323 = 360 := by
  change sigma 1 (17*19) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 17 19), s17, s19]
  decide
private lemma s324 : sigma 1 324 = 847 := by
  change sigma 1 (4*81) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 81), s4, s81]
  decide
private lemma s325 : sigma 1 325 = 434 := by
  change sigma 1 (25*13) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 25 13), s25, s13]
  decide
private lemma s326 : sigma 1 326 = 492 := by
  change sigma 1 (2*163) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 163), s2, s163]
  decide
private lemma s327 : sigma 1 327 = 440 := by
  change sigma 1 (3*109) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 109), s3, s109]
  decide
private lemma s328 : sigma 1 328 = 630 := by
  change sigma 1 (8*41) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 41), s8, s41]
  decide
private lemma s329 : sigma 1 329 = 384 := by
  change sigma 1 (7*47) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 7 47), s7, s47]
  decide
private lemma s330 : sigma 1 330 = 864 := by
  change sigma 1 (2*165) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 165), s2, s165]
  decide
private lemma s331 : sigma 1 331 = 332 := ps (by norm_num)
private lemma s332 : sigma 1 332 = 588 := by
  change sigma 1 (4*83) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 83), s4, s83]
  decide
private lemma s333 : sigma 1 333 = 494 := by
  change sigma 1 (9*37) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 37), s9, s37]
  decide
private lemma s334 : sigma 1 334 = 504 := by
  change sigma 1 (2*167) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 167), s2, s167]
  decide
private lemma s335 : sigma 1 335 = 408 := by
  change sigma 1 (5*67) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 67), s5, s67]
  decide
private lemma s336 : sigma 1 336 = 992 := by
  change sigma 1 (16*21) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 16 21), s16, s21]
  decide
private lemma s337 : sigma 1 337 = 338 := ps (by norm_num)
private lemma s338 : sigma 1 338 = 549 := by
  change sigma 1 (2*169) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 169), s2, s169]
  decide
private lemma s339 : sigma 1 339 = 456 := by
  change sigma 1 (3*113) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 113), s3, s113]
  decide
private lemma s340 : sigma 1 340 = 756 := by
  change sigma 1 (4*85) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 85), s4, s85]
  decide
private lemma s341 : sigma 1 341 = 384 := by
  change sigma 1 (11*31) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 11 31), s11, s31]
  decide
private lemma s342 : sigma 1 342 = 780 := by
  change sigma 1 (2*171) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 171), s2, s171]
  decide
private lemma s343 : sigma 1 343 = 400 := by
  rw [show 343 = 7^3 by decide]
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
  decide
private lemma s344 : sigma 1 344 = 660 := by
  change sigma 1 (8*43) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 43), s8, s43]
  decide
private lemma s345 : sigma 1 345 = 576 := by
  change sigma 1 (3*115) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 115), s3, s115]
  decide
private lemma s346 : sigma 1 346 = 522 := by
  change sigma 1 (2*173) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 173), s2, s173]
  decide
private lemma s347 : sigma 1 347 = 348 := ps (by norm_num)
private lemma s348 : sigma 1 348 = 840 := by
  change sigma 1 (4*87) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 87), s4, s87]
  decide
private lemma s349 : sigma 1 349 = 350 := ps (by norm_num)
private lemma s350 : sigma 1 350 = 744 := by
  change sigma 1 (2*175) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 175), s2, s175]
  decide
private lemma s351 : sigma 1 351 = 560 := by
  change sigma 1 (27*13) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 27 13), s27, s13]
  decide
private lemma s352 : sigma 1 352 = 756 := by
  change sigma 1 (32*11) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 32 11), s32, s11]
  decide
private lemma s353 : sigma 1 353 = 354 := ps (by norm_num)
private lemma s354 : sigma 1 354 = 720 := by
  change sigma 1 (2*177) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 177), s2, s177]
  decide
private lemma s355 : sigma 1 355 = 432 := by
  change sigma 1 (5*71) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 71), s5, s71]
  decide
private lemma s356 : sigma 1 356 = 630 := by
  change sigma 1 (4*89) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 89), s4, s89]
  decide
private lemma s357 : sigma 1 357 = 576 := by
  change sigma 1 (3*119) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 119), s3, s119]
  decide
private lemma s358 : sigma 1 358 = 540 := by
  change sigma 1 (2*179) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 179), s2, s179]
  decide
private lemma s359 : sigma 1 359 = 360 := ps (by norm_num)
private lemma s360 : sigma 1 360 = 1170 := by
  change sigma 1 (8*45) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 45), s8, s45]
  decide
private lemma s361 : sigma 1 361 = 381 := by
  rw [show 361 = 19^2 by decide]
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 19)]
  decide
private lemma s362 : sigma 1 362 = 546 := by
  change sigma 1 (2*181) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 181), s2, s181]
  decide
private lemma s363 : sigma 1 363 = 532 := by
  change sigma 1 (3*121) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 121), s3, s121]
  decide
private lemma s364 : sigma 1 364 = 784 := by
  change sigma 1 (4*91) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 91), s4, s91]
  decide
private lemma s365 : sigma 1 365 = 444 := by
  change sigma 1 (5*73) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 73), s5, s73]
  decide
private lemma s366 : sigma 1 366 = 744 := by
  change sigma 1 (2*183) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 183), s2, s183]
  decide
private lemma s367 : sigma 1 367 = 368 := ps (by norm_num)
private lemma s368 : sigma 1 368 = 744 := by
  change sigma 1 (16*23) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 16 23), s16, s23]
  decide
private lemma s369 : sigma 1 369 = 546 := by
  change sigma 1 (9*41) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 41), s9, s41]
  decide
private lemma s370 : sigma 1 370 = 684 := by
  change sigma 1 (2*185) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 185), s2, s185]
  decide
private lemma s371 : sigma 1 371 = 432 := by
  change sigma 1 (7*53) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 7 53), s7, s53]
  decide
private lemma s372 : sigma 1 372 = 896 := by
  change sigma 1 (4*93) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 93), s4, s93]
  decide
private lemma s373 : sigma 1 373 = 374 := ps (by norm_num)
private lemma s374 : sigma 1 374 = 648 := by
  change sigma 1 (2*187) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 187), s2, s187]
  decide
private lemma s375 : sigma 1 375 = 624 := by
  change sigma 1 (3*125) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 125), s3, s125]
  decide
private lemma s376 : sigma 1 376 = 720 := by
  change sigma 1 (8*47) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 47), s8, s47]
  decide
private lemma s377 : sigma 1 377 = 420 := by
  change sigma 1 (13*29) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 13 29), s13, s29]
  decide
private lemma s378 : sigma 1 378 = 960 := by
  change sigma 1 (2*189) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 189), s2, s189]
  decide
private lemma s379 : sigma 1 379 = 380 := ps (by norm_num)
private lemma s380 : sigma 1 380 = 840 := by
  change sigma 1 (4*95) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 95), s4, s95]
  decide
private lemma s381 : sigma 1 381 = 512 := by
  change sigma 1 (3*127) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 127), s3, s127]
  decide
private lemma s382 : sigma 1 382 = 576 := by
  change sigma 1 (2*191) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 191), s2, s191]
  decide
private lemma s383 : sigma 1 383 = 384 := ps (by norm_num)
private lemma s384 : sigma 1 384 = 1020 := by
  change sigma 1 (128*3) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 128 3), s128, s3]
  decide
private lemma s385 : sigma 1 385 = 576 := by
  change sigma 1 (5*77) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 77), s5, s77]
  decide
private lemma s386 : sigma 1 386 = 582 := by
  change sigma 1 (2*193) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 193), s2, s193]
  decide
private lemma s387 : sigma 1 387 = 572 := by
  change sigma 1 (9*43) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 43), s9, s43]
  decide
private lemma s388 : sigma 1 388 = 686 := by
  change sigma 1 (4*97) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 97), s4, s97]
  decide
private lemma s389 : sigma 1 389 = 390 := ps (by norm_num)
private lemma s390 : sigma 1 390 = 1008 := by
  change sigma 1 (2*195) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 195), s2, s195]
  decide
private lemma s391 : sigma 1 391 = 432 := by
  change sigma 1 (17*23) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 17 23), s17, s23]
  decide
private lemma s392 : sigma 1 392 = 855 := by
  change sigma 1 (8*49) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 49), s8, s49]
  decide
private lemma s393 : sigma 1 393 = 528 := by
  change sigma 1 (3*131) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 131), s3, s131]
  decide
private lemma s394 : sigma 1 394 = 594 := by
  change sigma 1 (2*197) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 197), s2, s197]
  decide
private lemma s395 : sigma 1 395 = 480 := by
  change sigma 1 (5*79) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 79), s5, s79]
  decide
private lemma s396 : sigma 1 396 = 1092 := by
  change sigma 1 (4*99) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 99), s4, s99]
  decide
private lemma s397 : sigma 1 397 = 398 := ps (by norm_num)
private lemma s398 : sigma 1 398 = 600 := by
  change sigma 1 (2*199) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 199), s2, s199]
  decide
private lemma s399 : sigma 1 399 = 640 := by
  change sigma 1 (3*133) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 133), s3, s133]
  decide
private lemma s400 : sigma 1 400 = 961 := by
  change sigma 1 (16*25) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 16 25), s16, s25]
  decide
private lemma s401 : sigma 1 401 = 402 := ps (by norm_num)
private lemma s402 : sigma 1 402 = 816 := by
  change sigma 1 (2*201) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 201), s2, s201]
  decide
private lemma s403 : sigma 1 403 = 448 := by
  change sigma 1 (13*31) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 13 31), s13, s31]
  decide
private lemma s404 : sigma 1 404 = 714 := by
  change sigma 1 (4*101) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 101), s4, s101]
  decide
private lemma s405 : sigma 1 405 = 726 := by
  change sigma 1 (81*5) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 81 5), s81, s5]
  decide
private lemma s406 : sigma 1 406 = 720 := by
  change sigma 1 (2*203) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 203), s2, s203]
  decide
private lemma s407 : sigma 1 407 = 456 := by
  change sigma 1 (11*37) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 11 37), s11, s37]
  decide
private lemma s408 : sigma 1 408 = 1080 := by
  change sigma 1 (8*51) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 51), s8, s51]
  decide
private lemma s409 : sigma 1 409 = 410 := ps (by norm_num)
private lemma s410 : sigma 1 410 = 756 := by
  change sigma 1 (2*205) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 205), s2, s205]
  decide
private lemma s411 : sigma 1 411 = 552 := by
  change sigma 1 (3*137) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 137), s3, s137]
  decide
private lemma s412 : sigma 1 412 = 728 := by
  change sigma 1 (4*103) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 103), s4, s103]
  decide
private lemma s413 : sigma 1 413 = 480 := by
  change sigma 1 (7*59) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 7 59), s7, s59]
  decide
private lemma s414 : sigma 1 414 = 936 := by
  change sigma 1 (2*207) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 207), s2, s207]
  decide
private lemma s415 : sigma 1 415 = 504 := by
  change sigma 1 (5*83) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 83), s5, s83]
  decide
private lemma s416 : sigma 1 416 = 882 := by
  change sigma 1 (32*13) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 32 13), s32, s13]
  decide
private lemma s417 : sigma 1 417 = 560 := by
  change sigma 1 (3*139) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 139), s3, s139]
  decide
private lemma s418 : sigma 1 418 = 720 := by
  change sigma 1 (2*209) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 209), s2, s209]
  decide
private lemma s419 : sigma 1 419 = 420 := ps (by norm_num)
private lemma s420 : sigma 1 420 = 1344 := by
  change sigma 1 (4*105) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 105), s4, s105]
  decide
private lemma s421 : sigma 1 421 = 422 := ps (by norm_num)
private lemma s422 : sigma 1 422 = 636 := by
  change sigma 1 (2*211) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 211), s2, s211]
  decide
private lemma s423 : sigma 1 423 = 624 := by
  change sigma 1 (9*47) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 47), s9, s47]
  decide
private lemma s424 : sigma 1 424 = 810 := by
  change sigma 1 (8*53) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 53), s8, s53]
  decide
private lemma s425 : sigma 1 425 = 558 := by
  change sigma 1 (25*17) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 25 17), s25, s17]
  decide
private lemma s426 : sigma 1 426 = 864 := by
  change sigma 1 (2*213) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 213), s2, s213]
  decide
private lemma s427 : sigma 1 427 = 496 := by
  change sigma 1 (7*61) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 7 61), s7, s61]
  decide
private lemma s428 : sigma 1 428 = 756 := by
  change sigma 1 (4*107) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 107), s4, s107]
  decide
private lemma s429 : sigma 1 429 = 672 := by
  change sigma 1 (3*143) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 143), s3, s143]
  decide
private lemma s430 : sigma 1 430 = 792 := by
  change sigma 1 (2*215) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 215), s2, s215]
  decide
private lemma s431 : sigma 1 431 = 432 := ps (by norm_num)
private lemma s432 : sigma 1 432 = 1240 := by
  change sigma 1 (16*27) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 16 27), s16, s27]
  decide
private lemma s433 : sigma 1 433 = 434 := ps (by norm_num)
private lemma s434 : sigma 1 434 = 768 := by
  change sigma 1 (2*217) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 217), s2, s217]
  decide
private lemma s435 : sigma 1 435 = 720 := by
  change sigma 1 (3*145) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 145), s3, s145]
  decide
private lemma s436 : sigma 1 436 = 770 := by
  change sigma 1 (4*109) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 109), s4, s109]
  decide
private lemma s437 : sigma 1 437 = 480 := by
  change sigma 1 (19*23) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 19 23), s19, s23]
  decide
private lemma s438 : sigma 1 438 = 888 := by
  change sigma 1 (2*219) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 219), s2, s219]
  decide
private lemma s439 : sigma 1 439 = 440 := ps (by norm_num)
private lemma s440 : sigma 1 440 = 1080 := by
  change sigma 1 (8*55) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 55), s8, s55]
  decide
private lemma s441 : sigma 1 441 = 741 := by
  change sigma 1 (9*49) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 49), s9, s49]
  decide
private lemma s442 : sigma 1 442 = 756 := by
  change sigma 1 (2*221) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 221), s2, s221]
  decide
private lemma s443 : sigma 1 443 = 444 := ps (by norm_num)
private lemma s444 : sigma 1 444 = 1064 := by
  change sigma 1 (4*111) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 111), s4, s111]
  decide
private lemma s445 : sigma 1 445 = 540 := by
  change sigma 1 (5*89) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 89), s5, s89]
  decide
private lemma s446 : sigma 1 446 = 672 := by
  change sigma 1 (2*223) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 223), s2, s223]
  decide
private lemma s447 : sigma 1 447 = 600 := by
  change sigma 1 (3*149) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 149), s3, s149]
  decide
private lemma s448 : sigma 1 448 = 1016 := by
  change sigma 1 (64*7) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 64 7), s64, s7]
  decide
private lemma s449 : sigma 1 449 = 450 := ps (by norm_num)
private lemma s450 : sigma 1 450 = 1209 := by
  change sigma 1 (2*225) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 225), s2, s225]
  decide
private lemma s451 : sigma 1 451 = 504 := by
  change sigma 1 (11*41) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 11 41), s11, s41]
  decide
private lemma s452 : sigma 1 452 = 798 := by
  change sigma 1 (4*113) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 113), s4, s113]
  decide
private lemma s453 : sigma 1 453 = 608 := by
  change sigma 1 (3*151) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 151), s3, s151]
  decide
private lemma s454 : sigma 1 454 = 684 := by
  change sigma 1 (2*227) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 227), s2, s227]
  decide
private lemma s455 : sigma 1 455 = 672 := by
  change sigma 1 (5*91) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 91), s5, s91]
  decide
private lemma s456 : sigma 1 456 = 1200 := by
  change sigma 1 (8*57) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 57), s8, s57]
  decide
private lemma s457 : sigma 1 457 = 458 := ps (by norm_num)
private lemma s458 : sigma 1 458 = 690 := by
  change sigma 1 (2*229) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 229), s2, s229]
  decide
private lemma s459 : sigma 1 459 = 720 := by
  change sigma 1 (27*17) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 27 17), s27, s17]
  decide
private lemma s460 : sigma 1 460 = 1008 := by
  change sigma 1 (4*115) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 115), s4, s115]
  decide
private lemma s461 : sigma 1 461 = 462 := ps (by norm_num)
private lemma s462 : sigma 1 462 = 1152 := by
  change sigma 1 (2*231) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 231), s2, s231]
  decide
private lemma s463 : sigma 1 463 = 464 := ps (by norm_num)
private lemma s464 : sigma 1 464 = 930 := by
  change sigma 1 (16*29) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 16 29), s16, s29]
  decide
private lemma s465 : sigma 1 465 = 768 := by
  change sigma 1 (3*155) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 155), s3, s155]
  decide
private lemma s466 : sigma 1 466 = 702 := by
  change sigma 1 (2*233) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 233), s2, s233]
  decide
private lemma s467 : sigma 1 467 = 468 := ps (by norm_num)
private lemma s468 : sigma 1 468 = 1274 := by
  change sigma 1 (4*117) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 117), s4, s117]
  decide
private lemma s469 : sigma 1 469 = 544 := by
  change sigma 1 (7*67) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 7 67), s7, s67]
  decide
private lemma s470 : sigma 1 470 = 864 := by
  change sigma 1 (2*235) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 235), s2, s235]
  decide
private lemma s471 : sigma 1 471 = 632 := by
  change sigma 1 (3*157) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 157), s3, s157]
  decide
private lemma s472 : sigma 1 472 = 900 := by
  change sigma 1 (8*59) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 59), s8, s59]
  decide
private lemma s473 : sigma 1 473 = 528 := by
  change sigma 1 (11*43) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 11 43), s11, s43]
  decide
private lemma s474 : sigma 1 474 = 960 := by
  change sigma 1 (2*237) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 237), s2, s237]
  decide
private lemma s475 : sigma 1 475 = 620 := by
  change sigma 1 (25*19) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 25 19), s25, s19]
  decide
private lemma s476 : sigma 1 476 = 1008 := by
  change sigma 1 (4*119) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 119), s4, s119]
  decide
private lemma s477 : sigma 1 477 = 702 := by
  change sigma 1 (9*53) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 53), s9, s53]
  decide
private lemma s478 : sigma 1 478 = 720 := by
  change sigma 1 (2*239) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 239), s2, s239]
  decide
private lemma s479 : sigma 1 479 = 480 := ps (by norm_num)
private lemma s480 : sigma 1 480 = 1512 := by
  change sigma 1 (32*15) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 32 15), s32, s15]
  decide
private lemma s481 : sigma 1 481 = 532 := by
  change sigma 1 (13*37) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 13 37), s13, s37]
  decide
private lemma s482 : sigma 1 482 = 726 := by
  change sigma 1 (2*241) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 241), s2, s241]
  decide
private lemma s483 : sigma 1 483 = 768 := by
  change sigma 1 (3*161) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 161), s3, s161]
  decide
private lemma s484 : sigma 1 484 = 931 := by
  change sigma 1 (4*121) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 121), s4, s121]
  decide
private lemma s485 : sigma 1 485 = 588 := by
  change sigma 1 (5*97) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 97), s5, s97]
  decide
private lemma s486 : sigma 1 486 = 1092 := by
  change sigma 1 (2*243) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 243), s2, s243]
  decide
private lemma s487 : sigma 1 487 = 488 := ps (by norm_num)
private lemma s488 : sigma 1 488 = 930 := by
  change sigma 1 (8*61) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 61), s8, s61]
  decide
private lemma s489 : sigma 1 489 = 656 := by
  change sigma 1 (3*163) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 163), s3, s163]
  decide
private lemma s490 : sigma 1 490 = 1026 := by
  change sigma 1 (2*245) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 245), s2, s245]
  decide
private lemma s491 : sigma 1 491 = 492 := ps (by norm_num)
private lemma s492 : sigma 1 492 = 1176 := by
  change sigma 1 (4*123) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 123), s4, s123]
  decide
private lemma s493 : sigma 1 493 = 540 := by
  change sigma 1 (17*29) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 17 29), s17, s29]
  decide
private lemma s494 : sigma 1 494 = 840 := by
  change sigma 1 (2*247) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 247), s2, s247]
  decide
private lemma s495 : sigma 1 495 = 936 := by
  change sigma 1 (9*55) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 55), s9, s55]
  decide
private lemma s496 : sigma 1 496 = 992 := by
  change sigma 1 (16*31) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 16 31), s16, s31]
  decide
private lemma s497 : sigma 1 497 = 576 := by
  change sigma 1 (7*71) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 7 71), s7, s71]
  decide
private lemma s498 : sigma 1 498 = 1008 := by
  change sigma 1 (2*249) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 249), s2, s249]
  decide
private lemma s499 : sigma 1 499 = 500 := ps (by norm_num)
private lemma s500 : sigma 1 500 = 1092 := by
  change sigma 1 (4*125) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 125), s4, s125]
  decide
private lemma s501 : sigma 1 501 = 672 := by
  change sigma 1 (3*167) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 167), s3, s167]
  decide
private lemma s502 : sigma 1 502 = 756 := by
  change sigma 1 (2*251) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 251), s2, s251]
  decide
private lemma s503 : sigma 1 503 = 504 := ps (by norm_num)
private lemma s504 : sigma 1 504 = 1560 := by
  change sigma 1 (8*63) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 63), s8, s63]
  decide
private lemma s505 : sigma 1 505 = 612 := by
  change sigma 1 (5*101) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 101), s5, s101]
  decide
private lemma s506 : sigma 1 506 = 864 := by
  change sigma 1 (2*253) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 253), s2, s253]
  decide
private lemma s507 : sigma 1 507 = 732 := by
  change sigma 1 (3*169) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 169), s3, s169]
  decide
private lemma s508 : sigma 1 508 = 896 := by
  change sigma 1 (4*127) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 127), s4, s127]
  decide
private lemma s509 : sigma 1 509 = 510 := ps (by norm_num)
private lemma s510 : sigma 1 510 = 1296 := by
  change sigma 1 (2*255) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 255), s2, s255]
  decide
private lemma s511 : sigma 1 511 = 592 := by
  change sigma 1 (7*73) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 7 73), s7, s73]
  decide
private lemma s512 : sigma 1 512 = 1023 := by
  rw [show 512 = 2^9 by decide]
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2)]
  decide
private lemma s513 : sigma 1 513 = 800 := by
  change sigma 1 (27*19) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 27 19), s27, s19]
  decide
private lemma s514 : sigma 1 514 = 774 := by
  change sigma 1 (2*257) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 257), s2, s257]
  decide
private lemma s515 : sigma 1 515 = 624 := by
  change sigma 1 (5*103) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 103), s5, s103]
  decide
private lemma s516 : sigma 1 516 = 1232 := by
  change sigma 1 (4*129) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 129), s4, s129]
  decide
private lemma s517 : sigma 1 517 = 576 := by
  change sigma 1 (11*47) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 11 47), s11, s47]
  decide
private lemma s518 : sigma 1 518 = 912 := by
  change sigma 1 (2*259) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 259), s2, s259]
  decide
private lemma s519 : sigma 1 519 = 696 := by
  change sigma 1 (3*173) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 173), s3, s173]
  decide
private lemma s520 : sigma 1 520 = 1260 := by
  change sigma 1 (8*65) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 65), s8, s65]
  decide
private lemma s521 : sigma 1 521 = 522 := ps (by norm_num)
private lemma s522 : sigma 1 522 = 1170 := by
  change sigma 1 (2*261) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 261), s2, s261]
  decide
private lemma s523 : sigma 1 523 = 524 := ps (by norm_num)
private lemma s524 : sigma 1 524 = 924 := by
  change sigma 1 (4*131) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 131), s4, s131]
  decide
private lemma s525 : sigma 1 525 = 992 := by
  change sigma 1 (3*175) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 175), s3, s175]
  decide
private lemma s526 : sigma 1 526 = 792 := by
  change sigma 1 (2*263) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 263), s2, s263]
  decide
private lemma s527 : sigma 1 527 = 576 := by
  change sigma 1 (17*31) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 17 31), s17, s31]
  decide
private lemma s528 : sigma 1 528 = 1488 := by
  change sigma 1 (16*33) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 16 33), s16, s33]
  decide
private lemma s529 : sigma 1 529 = 553 := by
  rw [show 529 = 23^2 by decide]
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 23)]
  decide
private lemma s530 : sigma 1 530 = 972 := by
  change sigma 1 (2*265) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 265), s2, s265]
  decide
private lemma s531 : sigma 1 531 = 780 := by
  change sigma 1 (9*59) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 59), s9, s59]
  decide
private lemma s532 : sigma 1 532 = 1120 := by
  change sigma 1 (4*133) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 133), s4, s133]
  decide
private lemma s533 : sigma 1 533 = 588 := by
  change sigma 1 (13*41) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 13 41), s13, s41]
  decide
private lemma s534 : sigma 1 534 = 1080 := by
  change sigma 1 (2*267) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 267), s2, s267]
  decide
private lemma s535 : sigma 1 535 = 648 := by
  change sigma 1 (5*107) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 107), s5, s107]
  decide
private lemma s536 : sigma 1 536 = 1020 := by
  change sigma 1 (8*67) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 67), s8, s67]
  decide
private lemma s537 : sigma 1 537 = 720 := by
  change sigma 1 (3*179) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 179), s3, s179]
  decide
private lemma s538 : sigma 1 538 = 810 := by
  change sigma 1 (2*269) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 269), s2, s269]
  decide
private lemma s539 : sigma 1 539 = 684 := by
  change sigma 1 (49*11) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 49 11), s49, s11]
  decide
private lemma s540 : sigma 1 540 = 1680 := by
  change sigma 1 (4*135) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 135), s4, s135]
  decide
private lemma s541 : sigma 1 541 = 542 := ps (by norm_num)
private lemma s542 : sigma 1 542 = 816 := by
  change sigma 1 (2*271) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 271), s2, s271]
  decide
private lemma s543 : sigma 1 543 = 728 := by
  change sigma 1 (3*181) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 181), s3, s181]
  decide
private lemma s544 : sigma 1 544 = 1134 := by
  change sigma 1 (32*17) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 32 17), s32, s17]
  decide
private lemma s545 : sigma 1 545 = 660 := by
  change sigma 1 (5*109) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 109), s5, s109]
  decide
private lemma s546 : sigma 1 546 = 1344 := by
  change sigma 1 (2*273) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 273), s2, s273]
  decide
private lemma s547 : sigma 1 547 = 548 := ps (by norm_num)
private lemma s548 : sigma 1 548 = 966 := by
  change sigma 1 (4*137) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 137), s4, s137]
  decide
private lemma s549 : sigma 1 549 = 806 := by
  change sigma 1 (9*61) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 61), s9, s61]
  decide
private lemma s550 : sigma 1 550 = 1116 := by
  change sigma 1 (2*275) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 275), s2, s275]
  decide
private lemma s551 : sigma 1 551 = 600 := by
  change sigma 1 (19*29) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 19 29), s19, s29]
  decide
private lemma s552 : sigma 1 552 = 1440 := by
  change sigma 1 (8*69) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 69), s8, s69]
  decide
private lemma s553 : sigma 1 553 = 640 := by
  change sigma 1 (7*79) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 7 79), s7, s79]
  decide
private lemma s554 : sigma 1 554 = 834 := by
  change sigma 1 (2*277) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 277), s2, s277]
  decide
private lemma s555 : sigma 1 555 = 912 := by
  change sigma 1 (3*185) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 185), s3, s185]
  decide
private lemma s556 : sigma 1 556 = 980 := by
  change sigma 1 (4*139) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 139), s4, s139]
  decide
private lemma s557 : sigma 1 557 = 558 := ps (by norm_num)
private lemma s558 : sigma 1 558 = 1248 := by
  change sigma 1 (2*279) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 279), s2, s279]
  decide
private lemma s559 : sigma 1 559 = 616 := by
  change sigma 1 (13*43) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 13 43), s13, s43]
  decide
private lemma s560 : sigma 1 560 = 1488 := by
  change sigma 1 (16*35) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 16 35), s16, s35]
  decide
private lemma s561 : sigma 1 561 = 864 := by
  change sigma 1 (3*187) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 187), s3, s187]
  decide
private lemma s562 : sigma 1 562 = 846 := by
  change sigma 1 (2*281) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 281), s2, s281]
  decide
private lemma s563 : sigma 1 563 = 564 := ps (by norm_num)
private lemma s564 : sigma 1 564 = 1344 := by
  change sigma 1 (4*141) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 141), s4, s141]
  decide
private lemma s565 : sigma 1 565 = 684 := by
  change sigma 1 (5*113) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 113), s5, s113]
  decide
private lemma s566 : sigma 1 566 = 852 := by
  change sigma 1 (2*283) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 283), s2, s283]
  decide
private lemma s567 : sigma 1 567 = 968 := by
  change sigma 1 (81*7) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 81 7), s81, s7]
  decide
private lemma s568 : sigma 1 568 = 1080 := by
  change sigma 1 (8*71) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 71), s8, s71]
  decide
private lemma s569 : sigma 1 569 = 570 := ps (by norm_num)
private lemma s570 : sigma 1 570 = 1440 := by
  change sigma 1 (2*285) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 285), s2, s285]
  decide
private lemma s571 : sigma 1 571 = 572 := ps (by norm_num)
private lemma s572 : sigma 1 572 = 1176 := by
  change sigma 1 (4*143) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 143), s4, s143]
  decide
private lemma s573 : sigma 1 573 = 768 := by
  change sigma 1 (3*191) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 191), s3, s191]
  decide
private lemma s574 : sigma 1 574 = 1008 := by
  change sigma 1 (2*287) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 287), s2, s287]
  decide
private lemma s575 : sigma 1 575 = 744 := by
  change sigma 1 (25*23) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 25 23), s25, s23]
  decide
private lemma s576 : sigma 1 576 = 1651 := by
  change sigma 1 (64*9) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 64 9), s64, s9]
  decide
private lemma s577 : sigma 1 577 = 578 := ps (by norm_num)
private lemma s578 : sigma 1 578 = 921 := by
  change sigma 1 (2*289) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 289), s2, s289]
  decide
private lemma s579 : sigma 1 579 = 776 := by
  change sigma 1 (3*193) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 193), s3, s193]
  decide
private lemma s580 : sigma 1 580 = 1260 := by
  change sigma 1 (4*145) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 145), s4, s145]
  decide
private lemma s581 : sigma 1 581 = 672 := by
  change sigma 1 (7*83) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 7 83), s7, s83]
  decide
private lemma s582 : sigma 1 582 = 1176 := by
  change sigma 1 (2*291) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 291), s2, s291]
  decide
private lemma s583 : sigma 1 583 = 648 := by
  change sigma 1 (11*53) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 11 53), s11, s53]
  decide
private lemma s584 : sigma 1 584 = 1110 := by
  change sigma 1 (8*73) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 73), s8, s73]
  decide
private lemma s585 : sigma 1 585 = 1092 := by
  change sigma 1 (9*65) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 65), s9, s65]
  decide
private lemma s586 : sigma 1 586 = 882 := by
  change sigma 1 (2*293) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 293), s2, s293]
  decide
private lemma s587 : sigma 1 587 = 588 := ps (by norm_num)
private lemma s588 : sigma 1 588 = 1596 := by
  change sigma 1 (4*147) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 147), s4, s147]
  decide
private lemma s589 : sigma 1 589 = 640 := by
  change sigma 1 (19*31) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 19 31), s19, s31]
  decide
private lemma s590 : sigma 1 590 = 1080 := by
  change sigma 1 (2*295) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 295), s2, s295]
  decide
private lemma s591 : sigma 1 591 = 792 := by
  change sigma 1 (3*197) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 197), s3, s197]
  decide
private lemma s592 : sigma 1 592 = 1178 := by
  change sigma 1 (16*37) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 16 37), s16, s37]
  decide
private lemma s593 : sigma 1 593 = 594 := ps (by norm_num)
private lemma s594 : sigma 1 594 = 1440 := by
  change sigma 1 (2*297) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 297), s2, s297]
  decide
private lemma s595 : sigma 1 595 = 864 := by
  change sigma 1 (5*119) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 119), s5, s119]
  decide
private lemma s596 : sigma 1 596 = 1050 := by
  change sigma 1 (4*149) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 149), s4, s149]
  decide
private lemma s597 : sigma 1 597 = 800 := by
  change sigma 1 (3*199) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 199), s3, s199]
  decide
private lemma s598 : sigma 1 598 = 1008 := by
  change sigma 1 (2*299) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 299), s2, s299]
  decide
private lemma s599 : sigma 1 599 = 600 := ps (by norm_num)
private lemma s600 : sigma 1 600 = 1860 := by
  change sigma 1 (8*75) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 75), s8, s75]
  decide
private lemma s601 : sigma 1 601 = 602 := ps (by norm_num)
private lemma s602 : sigma 1 602 = 1056 := by
  change sigma 1 (2*301) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 301), s2, s301]
  decide
private lemma s603 : sigma 1 603 = 884 := by
  change sigma 1 (9*67) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 67), s9, s67]
  decide
private lemma s604 : sigma 1 604 = 1064 := by
  change sigma 1 (4*151) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 4 151), s4, s151]
  decide
private lemma s605 : sigma 1 605 = 798 := by
  change sigma 1 (5*121) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 121), s5, s121]
  decide
private lemma s606 : sigma 1 606 = 1224 := by
  change sigma 1 (2*303) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 2 303), s2, s303]
  decide

set_option maxHeartbeats 2400000 in
private lemma block1 (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 20) : aSigma n = aPrime n := by
  interval_cases n
  · exact finish 1 3 (by norm_num) (by norm_num)
      (more (more (start 1) s1 s3 (by decide)) s2 s4 (by decide))
  · exact finish 2 3 (by norm_num) (by norm_num)
      (more (more (start 2) s1 s5 (by decide)) s2 s6 (by decide))
  · exact finish 3 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 3) s1 s7 (by decide)) s2 s8 (by decide)) s3 s9 (by decide)) s4 s10 (by decide))
  · exact finish 4 3 (by norm_num) (by norm_num)
      (more (more (start 4) s1 s9 (by decide)) s2 s10 (by decide))
  · exact finish 5 3 (by norm_num) (by norm_num)
      (more (more (start 5) s1 s11 (by decide)) s2 s12 (by decide))
  · exact finish 6 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 6) s1 s13 (by decide)) s2 s14 (by decide)) s3 s15 (by decide)) s4 s16 (by decide))
  · exact finish 7 3 (by norm_num) (by norm_num)
      (more (more (start 7) s1 s15 (by decide)) s2 s16 (by decide))
  · exact finish 8 3 (by norm_num) (by norm_num)
      (more (more (start 8) s1 s17 (by decide)) s2 s18 (by decide))
  · exact finish 9 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 9) s1 s19 (by decide)) s2 s20 (by decide)) s3 s21 (by decide)) s4 s22 (by decide))
  · exact finish 10 3 (by norm_num) (by norm_num)
      (more (more (start 10) s1 s21 (by decide)) s2 s22 (by decide))
  · exact finish 11 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 11) s1 s23 (by decide)) s2 s24 (by decide)) s3 s25 (by decide)) s4 s26 (by decide)) s5 s27 (by decide)) s6 s28 (by decide))
  · exact finish 12 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 12) s1 s25 (by decide)) s2 s26 (by decide)) s3 s27 (by decide)) s4 s28 (by decide))
  · exact finish 13 3 (by norm_num) (by norm_num)
      (more (more (start 13) s1 s27 (by decide)) s2 s28 (by decide))
  · exact finish 14 3 (by norm_num) (by norm_num)
      (more (more (start 14) s1 s29 (by decide)) s2 s30 (by decide))
  · exact finish 15 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 15) s1 s31 (by decide)) s2 s32 (by decide)) s3 s33 (by decide)) s4 s34 (by decide)) s5 s35 (by decide)) s6 s36 (by decide))
  · exact finish 16 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 16) s1 s33 (by decide)) s2 s34 (by decide)) s3 s35 (by decide)) s4 s36 (by decide))
  · exact finish 17 3 (by norm_num) (by norm_num)
      (more (more (start 17) s1 s35 (by decide)) s2 s36 (by decide))
  · exact finish 18 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 18) s1 s37 (by decide)) s2 s38 (by decide)) s3 s39 (by decide)) s4 s40 (by decide))
  · exact finish 19 3 (by norm_num) (by norm_num)
      (more (more (start 19) s1 s39 (by decide)) s2 s40 (by decide))
  · exact finish 20 3 (by norm_num) (by norm_num)
      (more (more (start 20) s1 s41 (by decide)) s2 s42 (by decide))

set_option maxHeartbeats 2400000 in
private lemma block21 (n : ℕ) (lo : 21 ≤ n) (hi : n ≤ 40) : aSigma n = aPrime n := by
  interval_cases n
  · exact finish 21 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 21) s1 s43 (by decide)) s2 s44 (by decide)) s3 s45 (by decide)) s4 s46 (by decide))
  · exact finish 22 3 (by norm_num) (by norm_num)
      (more (more (start 22) s1 s45 (by decide)) s2 s46 (by decide))
  · exact finish 23 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 23) s1 s47 (by decide)) s2 s48 (by decide)) s3 s49 (by decide)) s4 s50 (by decide)) s5 s51 (by decide)) s6 s52 (by decide))
  · exact finish 24 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 24) s1 s49 (by decide)) s2 s50 (by decide)) s3 s51 (by decide)) s4 s52 (by decide))
  · exact finish 25 3 (by norm_num) (by norm_num)
      (more (more (start 25) s1 s51 (by decide)) s2 s52 (by decide))
  · exact finish 26 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 26) s1 s53 (by decide)) s2 s54 (by decide)) s3 s55 (by decide)) s4 s56 (by decide)) s5 s57 (by decide)) s6 s58 (by decide))
  · exact finish 27 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 27) s1 s55 (by decide)) s2 s56 (by decide)) s3 s57 (by decide)) s4 s58 (by decide))
  · exact finish 28 3 (by norm_num) (by norm_num)
      (more (more (start 28) s1 s57 (by decide)) s2 s58 (by decide))
  · exact finish 29 3 (by norm_num) (by norm_num)
      (more (more (start 29) s1 s59 (by decide)) s2 s60 (by decide))
  · exact finish 30 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 30) s1 s61 (by decide)) s2 s62 (by decide)) s3 s63 (by decide)) s4 s64 (by decide)) s5 s65 (by decide)) s6 s66 (by decide))
  · exact finish 31 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 31) s1 s63 (by decide)) s2 s64 (by decide)) s3 s65 (by decide)) s4 s66 (by decide))
  · exact finish 32 3 (by norm_num) (by norm_num)
      (more (more (start 32) s1 s65 (by decide)) s2 s66 (by decide))
  · exact finish 33 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 33) s1 s67 (by decide)) s2 s68 (by decide)) s3 s69 (by decide)) s4 s70 (by decide))
  · exact finish 34 3 (by norm_num) (by norm_num)
      (more (more (start 34) s1 s69 (by decide)) s2 s70 (by decide))
  · exact finish 35 3 (by norm_num) (by norm_num)
      (more (more (start 35) s1 s71 (by decide)) s2 s72 (by decide))
  · exact finish 36 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 36) s1 s73 (by decide)) s2 s74 (by decide)) s3 s75 (by decide)) s4 s76 (by decide)) s5 s77 (by decide)) s6 s78 (by decide))
  · exact finish 37 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 37) s1 s75 (by decide)) s2 s76 (by decide)) s3 s77 (by decide)) s4 s78 (by decide))
  · exact finish 38 3 (by norm_num) (by norm_num)
      (more (more (start 38) s1 s77 (by decide)) s2 s78 (by decide))
  · exact finish 39 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 39) s1 s79 (by decide)) s2 s80 (by decide)) s3 s81 (by decide)) s4 s82 (by decide))
  · exact finish 40 3 (by norm_num) (by norm_num)
      (more (more (start 40) s1 s81 (by decide)) s2 s82 (by decide))

set_option maxHeartbeats 2400000 in
private lemma block41 (n : ℕ) (lo : 41 ≤ n) (hi : n ≤ 60) : aSigma n = aPrime n := by
  interval_cases n
  · exact finish 41 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 41) s1 s83 (by decide)) s2 s84 (by decide)) s3 s85 (by decide)) s4 s86 (by decide)) s5 s87 (by decide)) s6 s88 (by decide))
  · exact finish 42 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 42) s1 s85 (by decide)) s2 s86 (by decide)) s3 s87 (by decide)) s4 s88 (by decide))
  · exact finish 43 3 (by norm_num) (by norm_num)
      (more (more (start 43) s1 s87 (by decide)) s2 s88 (by decide))
  · exact finish 44 13 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (start 44) s1 s89 (by decide)) s2 s90 (by decide)) s3 s91 (by decide)) s4 s92 (by decide)) s5 s93 (by decide)) s6 s94 (by decide)) s7 s95 (by decide)) s8 s96 (by decide)) s9 s97 (by decide)) s10 s98 (by decide)) s11 s99 (by decide)) s12 s100 (by decide))
  · exact finish 45 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 45) s1 s91 (by decide)) s2 s92 (by decide)) s3 s93 (by decide)) s4 s94 (by decide)) s5 s95 (by decide)) s6 s96 (by decide))
  · exact finish 46 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 46) s1 s93 (by decide)) s2 s94 (by decide)) s3 s95 (by decide)) s4 s96 (by decide))
  · exact finish 47 3 (by norm_num) (by norm_num)
      (more (more (start 47) s1 s95 (by decide)) s2 s96 (by decide))
  · exact finish 48 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 48) s1 s97 (by decide)) s2 s98 (by decide)) s3 s99 (by decide)) s4 s100 (by decide))
  · exact finish 49 3 (by norm_num) (by norm_num)
      (more (more (start 49) s1 s99 (by decide)) s2 s100 (by decide))
  · exact finish 50 3 (by norm_num) (by norm_num)
      (more (more (start 50) s1 s101 (by decide)) s2 s102 (by decide))
  · exact finish 51 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 51) s1 s103 (by decide)) s2 s104 (by decide)) s3 s105 (by decide)) s4 s106 (by decide))
  · exact finish 52 3 (by norm_num) (by norm_num)
      (more (more (start 52) s1 s105 (by decide)) s2 s106 (by decide))
  · exact finish 53 3 (by norm_num) (by norm_num)
      (more (more (start 53) s1 s107 (by decide)) s2 s108 (by decide))
  · exact finish 54 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 54) s1 s109 (by decide)) s2 s110 (by decide)) s3 s111 (by decide)) s4 s112 (by decide))
  · exact finish 55 3 (by norm_num) (by norm_num)
      (more (more (start 55) s1 s111 (by decide)) s2 s112 (by decide))
  · exact finish 56 19 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (start 56) s1 s113 (by decide)) s2 s114 (by decide)) s3 s115 (by decide)) s4 s116 (by decide)) s5 s117 (by decide)) s6 s118 (by decide)) s7 s119 (by decide)) s8 s120 (by decide)) s9 s121 (by decide)) s10 s122 (by decide)) s11 s123 (by decide)) s12 s124 (by decide)) s13 s125 (by decide)) s14 s126 (by decide)) s15 s127 (by decide)) s16 s128 (by decide)) s17 s129 (by decide)) s18 s130 (by decide))
  · exact finish 57 13 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (start 57) s1 s115 (by decide)) s2 s116 (by decide)) s3 s117 (by decide)) s4 s118 (by decide)) s5 s119 (by decide)) s6 s120 (by decide)) s7 s121 (by decide)) s8 s122 (by decide)) s9 s123 (by decide)) s10 s124 (by decide)) s11 s125 (by decide)) s12 s126 (by decide))
  · exact finish 58 11 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (start 58) s1 s117 (by decide)) s2 s118 (by decide)) s3 s119 (by decide)) s4 s120 (by decide)) s5 s121 (by decide)) s6 s122 (by decide)) s7 s123 (by decide)) s8 s124 (by decide)) s9 s125 (by decide)) s10 s126 (by decide))
  · exact finish 59 13 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (start 59) s1 s119 (by decide)) s2 s120 (by decide)) s3 s121 (by decide)) s4 s122 (by decide)) s5 s123 (by decide)) s6 s124 (by decide)) s7 s125 (by decide)) s8 s126 (by decide)) s9 s127 (by decide)) s10 s128 (by decide)) s11 s129 (by decide)) s12 s130 (by decide))
  · exact finish 60 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 60) s1 s121 (by decide)) s2 s122 (by decide)) s3 s123 (by decide)) s4 s124 (by decide)) s5 s125 (by decide)) s6 s126 (by decide))

set_option maxHeartbeats 2400000 in
private lemma block61 (n : ℕ) (lo : 61 ≤ n) (hi : n ≤ 80) : aSigma n = aPrime n := by
  interval_cases n
  · exact finish 61 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 61) s1 s123 (by decide)) s2 s124 (by decide)) s3 s125 (by decide)) s4 s126 (by decide))
  · exact finish 62 3 (by norm_num) (by norm_num)
      (more (more (start 62) s1 s125 (by decide)) s2 s126 (by decide))
  · exact finish 63 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 63) s1 s127 (by decide)) s2 s128 (by decide)) s3 s129 (by decide)) s4 s130 (by decide))
  · exact finish 64 3 (by norm_num) (by norm_num)
      (more (more (start 64) s1 s129 (by decide)) s2 s130 (by decide))
  · exact finish 65 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 65) s1 s131 (by decide)) s2 s132 (by decide)) s3 s133 (by decide)) s4 s134 (by decide)) s5 s135 (by decide)) s6 s136 (by decide))
  · exact finish 66 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 66) s1 s133 (by decide)) s2 s134 (by decide)) s3 s135 (by decide)) s4 s136 (by decide))
  · exact finish 67 3 (by norm_num) (by norm_num)
      (more (more (start 67) s1 s135 (by decide)) s2 s136 (by decide))
  · exact finish 68 3 (by norm_num) (by norm_num)
      (more (more (start 68) s1 s137 (by decide)) s2 s138 (by decide))
  · exact finish 69 11 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (start 69) s1 s139 (by decide)) s2 s140 (by decide)) s3 s141 (by decide)) s4 s142 (by decide)) s5 s143 (by decide)) s6 s144 (by decide)) s7 s145 (by decide)) s8 s146 (by decide)) s9 s147 (by decide)) s10 s148 (by decide))
  · exact finish 70 11 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (start 70) s1 s141 (by decide)) s2 s142 (by decide)) s3 s143 (by decide)) s4 s144 (by decide)) s5 s145 (by decide)) s6 s146 (by decide)) s7 s147 (by decide)) s8 s148 (by decide)) s9 s149 (by decide)) s10 s150 (by decide))
  · exact finish 71 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 71) s1 s143 (by decide)) s2 s144 (by decide)) s3 s145 (by decide)) s4 s146 (by decide)) s5 s147 (by decide)) s6 s148 (by decide))
  · exact finish 72 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 72) s1 s145 (by decide)) s2 s146 (by decide)) s3 s147 (by decide)) s4 s148 (by decide))
  · exact finish 73 3 (by norm_num) (by norm_num)
      (more (more (start 73) s1 s147 (by decide)) s2 s148 (by decide))
  · exact finish 74 3 (by norm_num) (by norm_num)
      (more (more (start 74) s1 s149 (by decide)) s2 s150 (by decide))
  · exact finish 75 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 75) s1 s151 (by decide)) s2 s152 (by decide)) s3 s153 (by decide)) s4 s154 (by decide)) s5 s155 (by decide)) s6 s156 (by decide))
  · exact finish 76 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 76) s1 s153 (by decide)) s2 s154 (by decide)) s3 s155 (by decide)) s4 s156 (by decide))
  · exact finish 77 3 (by norm_num) (by norm_num)
      (more (more (start 77) s1 s155 (by decide)) s2 s156 (by decide))
  · exact finish 78 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 78) s1 s157 (by decide)) s2 s158 (by decide)) s3 s159 (by decide)) s4 s160 (by decide)) s5 s161 (by decide)) s6 s162 (by decide))
  · exact finish 79 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 79) s1 s159 (by decide)) s2 s160 (by decide)) s3 s161 (by decide)) s4 s162 (by decide))
  · exact finish 80 3 (by norm_num) (by norm_num)
      (more (more (start 80) s1 s161 (by decide)) s2 s162 (by decide))

set_option maxHeartbeats 2400000 in
private lemma block81 (n : ℕ) (lo : 81 ≤ n) (hi : n ≤ 100) : aSigma n = aPrime n := by
  interval_cases n
  · exact finish 81 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 81) s1 s163 (by decide)) s2 s164 (by decide)) s3 s165 (by decide)) s4 s166 (by decide))
  · exact finish 82 3 (by norm_num) (by norm_num)
      (more (more (start 82) s1 s165 (by decide)) s2 s166 (by decide))
  · exact finish 83 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 83) s1 s167 (by decide)) s2 s168 (by decide)) s3 s169 (by decide)) s4 s170 (by decide)) s5 s171 (by decide)) s6 s172 (by decide))
  · exact finish 84 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 84) s1 s169 (by decide)) s2 s170 (by decide)) s3 s171 (by decide)) s4 s172 (by decide))
  · exact finish 85 3 (by norm_num) (by norm_num)
      (more (more (start 85) s1 s171 (by decide)) s2 s172 (by decide))
  · exact finish 86 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 86) s1 s173 (by decide)) s2 s174 (by decide)) s3 s175 (by decide)) s4 s176 (by decide)) s5 s177 (by decide)) s6 s178 (by decide))
  · exact finish 87 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 87) s1 s175 (by decide)) s2 s176 (by decide)) s3 s177 (by decide)) s4 s178 (by decide))
  · exact finish 88 3 (by norm_num) (by norm_num)
      (more (more (start 88) s1 s177 (by decide)) s2 s178 (by decide))
  · exact finish 89 3 (by norm_num) (by norm_num)
      (more (more (start 89) s1 s179 (by decide)) s2 s180 (by decide))
  · exact finish 90 11 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (start 90) s1 s181 (by decide)) s2 s182 (by decide)) s3 s183 (by decide)) s4 s184 (by decide)) s5 s185 (by decide)) s6 s186 (by decide)) s7 s187 (by decide)) s8 s188 (by decide)) s9 s189 (by decide)) s10 s190 (by decide))
  · exact finish 91 11 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (start 91) s1 s183 (by decide)) s2 s184 (by decide)) s3 s185 (by decide)) s4 s186 (by decide)) s5 s187 (by decide)) s6 s188 (by decide)) s7 s189 (by decide)) s8 s190 (by decide)) s9 s191 (by decide)) s10 s192 (by decide))
  · exact finish 92 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 92) s1 s185 (by decide)) s2 s186 (by decide)) s3 s187 (by decide)) s4 s188 (by decide)) s5 s189 (by decide)) s6 s190 (by decide))
  · exact finish 93 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 93) s1 s187 (by decide)) s2 s188 (by decide)) s3 s189 (by decide)) s4 s190 (by decide))
  · exact finish 94 3 (by norm_num) (by norm_num)
      (more (more (start 94) s1 s189 (by decide)) s2 s190 (by decide))
  · exact finish 95 3 (by norm_num) (by norm_num)
      (more (more (start 95) s1 s191 (by decide)) s2 s192 (by decide))
  · exact finish 96 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 96) s1 s193 (by decide)) s2 s194 (by decide)) s3 s195 (by decide)) s4 s196 (by decide))
  · exact finish 97 3 (by norm_num) (by norm_num)
      (more (more (start 97) s1 s195 (by decide)) s2 s196 (by decide))
  · exact finish 98 3 (by norm_num) (by norm_num)
      (more (more (start 98) s1 s197 (by decide)) s2 s198 (by decide))
  · exact finish 99 13 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (start 99) s1 s199 (by decide)) s2 s200 (by decide)) s3 s201 (by decide)) s4 s202 (by decide)) s5 s203 (by decide)) s6 s204 (by decide)) s7 s205 (by decide)) s8 s206 (by decide)) s9 s207 (by decide)) s10 s208 (by decide)) s11 s209 (by decide)) s12 s210 (by decide))
  · exact finish 100 11 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (start 100) s1 s201 (by decide)) s2 s202 (by decide)) s3 s203 (by decide)) s4 s204 (by decide)) s5 s205 (by decide)) s6 s206 (by decide)) s7 s207 (by decide)) s8 s208 (by decide)) s9 s209 (by decide)) s10 s210 (by decide))

set_option maxHeartbeats 2400000 in
private lemma block101 (n : ℕ) (lo : 101 ≤ n) (hi : n ≤ 120) : aSigma n = aPrime n := by
  interval_cases n
  · exact finish 101 31 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (start 101) s1 s203 (by decide)) s2 s204 (by decide)) s3 s205 (by decide)) s4 s206 (by decide)) s5 s207 (by decide)) s6 s208 (by decide)) s7 s209 (by decide)) s8 s210 (by decide)) s9 s211 (by decide)) s10 s212 (by decide)) s11 s213 (by decide)) s12 s214 (by decide)) s13 s215 (by decide)) s14 s216 (by decide)) s15 s217 (by decide)) s16 s218 (by decide)) s17 s219 (by decide)) s18 s220 (by decide)) s19 s221 (by decide)) s20 s222 (by decide)) s21 s223 (by decide)) s22 s224 (by decide)) s23 s225 (by decide)) s24 s226 (by decide)) s25 s227 (by decide)) s26 s228 (by decide)) s27 s229 (by decide)) s28 s230 (by decide)) s29 s231 (by decide)) s30 s232 (by decide))
  · exact finish 102 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 102) s1 s205 (by decide)) s2 s206 (by decide)) s3 s207 (by decide)) s4 s208 (by decide)) s5 s209 (by decide)) s6 s210 (by decide))
  · exact finish 103 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 103) s1 s207 (by decide)) s2 s208 (by decide)) s3 s209 (by decide)) s4 s210 (by decide))
  · exact finish 104 3 (by norm_num) (by norm_num)
      (more (more (start 104) s1 s209 (by decide)) s2 s210 (by decide))
  · exact finish 105 13 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (start 105) s1 s211 (by decide)) s2 s212 (by decide)) s3 s213 (by decide)) s4 s214 (by decide)) s5 s215 (by decide)) s6 s216 (by decide)) s7 s217 (by decide)) s8 s218 (by decide)) s9 s219 (by decide)) s10 s220 (by decide)) s11 s221 (by decide)) s12 s222 (by decide))
  · exact finish 106 11 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (start 106) s1 s213 (by decide)) s2 s214 (by decide)) s3 s215 (by decide)) s4 s216 (by decide)) s5 s217 (by decide)) s6 s218 (by decide)) s7 s219 (by decide)) s8 s220 (by decide)) s9 s221 (by decide)) s10 s222 (by decide))
  · exact finish 107 13 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (start 107) s1 s215 (by decide)) s2 s216 (by decide)) s3 s217 (by decide)) s4 s218 (by decide)) s5 s219 (by decide)) s6 s220 (by decide)) s7 s221 (by decide)) s8 s222 (by decide)) s9 s223 (by decide)) s10 s224 (by decide)) s11 s225 (by decide)) s12 s226 (by decide))
  · exact finish 108 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 108) s1 s217 (by decide)) s2 s218 (by decide)) s3 s219 (by decide)) s4 s220 (by decide)) s5 s221 (by decide)) s6 s222 (by decide))
  · exact finish 109 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 109) s1 s219 (by decide)) s2 s220 (by decide)) s3 s221 (by decide)) s4 s222 (by decide))
  · exact finish 110 3 (by norm_num) (by norm_num)
      (more (more (start 110) s1 s221 (by decide)) s2 s222 (by decide))
  · exact finish 111 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 111) s1 s223 (by decide)) s2 s224 (by decide)) s3 s225 (by decide)) s4 s226 (by decide))
  · exact finish 112 3 (by norm_num) (by norm_num)
      (more (more (start 112) s1 s225 (by decide)) s2 s226 (by decide))
  · exact finish 113 3 (by norm_num) (by norm_num)
      (more (more (start 113) s1 s227 (by decide)) s2 s228 (by decide))
  · exact finish 114 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 114) s1 s229 (by decide)) s2 s230 (by decide)) s3 s231 (by decide)) s4 s232 (by decide))
  · exact finish 115 3 (by norm_num) (by norm_num)
      (more (more (start 115) s1 s231 (by decide)) s2 s232 (by decide))
  · exact finish 116 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 116) s1 s233 (by decide)) s2 s234 (by decide)) s3 s235 (by decide)) s4 s236 (by decide)) s5 s237 (by decide)) s6 s238 (by decide))
  · exact finish 117 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 117) s1 s235 (by decide)) s2 s236 (by decide)) s3 s237 (by decide)) s4 s238 (by decide))
  · exact finish 118 3 (by norm_num) (by norm_num)
      (more (more (start 118) s1 s237 (by decide)) s2 s238 (by decide))
  · exact finish 119 3 (by norm_num) (by norm_num)
      (more (more (start 119) s1 s239 (by decide)) s2 s240 (by decide))
  · exact finish 120 11 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (start 120) s1 s241 (by decide)) s2 s242 (by decide)) s3 s243 (by decide)) s4 s244 (by decide)) s5 s245 (by decide)) s6 s246 (by decide)) s7 s247 (by decide)) s8 s248 (by decide)) s9 s249 (by decide)) s10 s250 (by decide))

set_option maxHeartbeats 2400000 in
private lemma block121 (n : ℕ) (lo : 121 ≤ n) (hi : n ≤ 140) : aSigma n = aPrime n := by
  interval_cases n
  · exact finish 121 29 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (start 121) s1 s243 (by decide)) s2 s244 (by decide)) s3 s245 (by decide)) s4 s246 (by decide)) s5 s247 (by decide)) s6 s248 (by decide)) s7 s249 (by decide)) s8 s250 (by decide)) s9 s251 (by decide)) s10 s252 (by decide)) s11 s253 (by decide)) s12 s254 (by decide)) s13 s255 (by decide)) s14 s256 (by decide)) s15 s257 (by decide)) s16 s258 (by decide)) s17 s259 (by decide)) s18 s260 (by decide)) s19 s261 (by decide)) s20 s262 (by decide)) s21 s263 (by decide)) s22 s264 (by decide)) s23 s265 (by decide)) s24 s266 (by decide)) s25 s267 (by decide)) s26 s268 (by decide)) s27 s269 (by decide)) s28 s270 (by decide))
  · exact finish 122 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 122) s1 s245 (by decide)) s2 s246 (by decide)) s3 s247 (by decide)) s4 s248 (by decide)) s5 s249 (by decide)) s6 s250 (by decide))
  · exact finish 123 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 123) s1 s247 (by decide)) s2 s248 (by decide)) s3 s249 (by decide)) s4 s250 (by decide))
  · exact finish 124 3 (by norm_num) (by norm_num)
      (more (more (start 124) s1 s249 (by decide)) s2 s250 (by decide))
  · exact finish 125 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 125) s1 s251 (by decide)) s2 s252 (by decide)) s3 s253 (by decide)) s4 s254 (by decide)) s5 s255 (by decide)) s6 s256 (by decide))
  · exact finish 126 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 126) s1 s253 (by decide)) s2 s254 (by decide)) s3 s255 (by decide)) s4 s256 (by decide))
  · exact finish 127 3 (by norm_num) (by norm_num)
      (more (more (start 127) s1 s255 (by decide)) s2 s256 (by decide))
  · exact finish 128 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 128) s1 s257 (by decide)) s2 s258 (by decide)) s3 s259 (by decide)) s4 s260 (by decide)) s5 s261 (by decide)) s6 s262 (by decide))
  · exact finish 129 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 129) s1 s259 (by decide)) s2 s260 (by decide)) s3 s261 (by decide)) s4 s262 (by decide))
  · exact finish 130 3 (by norm_num) (by norm_num)
      (more (more (start 130) s1 s261 (by decide)) s2 s262 (by decide))
  · exact finish 131 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 131) s1 s263 (by decide)) s2 s264 (by decide)) s3 s265 (by decide)) s4 s266 (by decide)) s5 s267 (by decide)) s6 s268 (by decide))
  · exact finish 132 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 132) s1 s265 (by decide)) s2 s266 (by decide)) s3 s267 (by decide)) s4 s268 (by decide))
  · exact finish 133 3 (by norm_num) (by norm_num)
      (more (more (start 133) s1 s267 (by decide)) s2 s268 (by decide))
  · exact finish 134 3 (by norm_num) (by norm_num)
      (more (more (start 134) s1 s269 (by decide)) s2 s270 (by decide))
  · exact finish 135 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 135) s1 s271 (by decide)) s2 s272 (by decide)) s3 s273 (by decide)) s4 s274 (by decide)) s5 s275 (by decide)) s6 s276 (by decide))
  · exact finish 136 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 136) s1 s273 (by decide)) s2 s274 (by decide)) s3 s275 (by decide)) s4 s276 (by decide))
  · exact finish 137 3 (by norm_num) (by norm_num)
      (more (more (start 137) s1 s275 (by decide)) s2 s276 (by decide))
  · exact finish 138 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 138) s1 s277 (by decide)) s2 s278 (by decide)) s3 s279 (by decide)) s4 s280 (by decide))
  · exact finish 139 3 (by norm_num) (by norm_num)
      (more (more (start 139) s1 s279 (by decide)) s2 s280 (by decide))
  · exact finish 140 3 (by norm_num) (by norm_num)
      (more (more (start 140) s1 s281 (by decide)) s2 s282 (by decide))

set_option maxHeartbeats 2400000 in
private lemma block141 (n : ℕ) (lo : 141 ≤ n) (hi : n ≤ 160) : aSigma n = aPrime n := by
  interval_cases n
  · exact finish 141 11 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (start 141) s1 s283 (by decide)) s2 s284 (by decide)) s3 s285 (by decide)) s4 s286 (by decide)) s5 s287 (by decide)) s6 s288 (by decide)) s7 s289 (by decide)) s8 s290 (by decide)) s9 s291 (by decide)) s10 s292 (by decide))
  · exact finish 142 23 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (start 142) s1 s285 (by decide)) s2 s286 (by decide)) s3 s287 (by decide)) s4 s288 (by decide)) s5 s289 (by decide)) s6 s290 (by decide)) s7 s291 (by decide)) s8 s292 (by decide)) s9 s293 (by decide)) s10 s294 (by decide)) s11 s295 (by decide)) s12 s296 (by decide)) s13 s297 (by decide)) s14 s298 (by decide)) s15 s299 (by decide)) s16 s300 (by decide)) s17 s301 (by decide)) s18 s302 (by decide)) s19 s303 (by decide)) s20 s304 (by decide)) s21 s305 (by decide)) s22 s306 (by decide))
  · exact finish 143 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 143) s1 s287 (by decide)) s2 s288 (by decide)) s3 s289 (by decide)) s4 s290 (by decide)) s5 s291 (by decide)) s6 s292 (by decide))
  · exact finish 144 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 144) s1 s289 (by decide)) s2 s290 (by decide)) s3 s291 (by decide)) s4 s292 (by decide))
  · exact finish 145 3 (by norm_num) (by norm_num)
      (more (more (start 145) s1 s291 (by decide)) s2 s292 (by decide))
  · exact finish 146 19 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (start 146) s1 s293 (by decide)) s2 s294 (by decide)) s3 s295 (by decide)) s4 s296 (by decide)) s5 s297 (by decide)) s6 s298 (by decide)) s7 s299 (by decide)) s8 s300 (by decide)) s9 s301 (by decide)) s10 s302 (by decide)) s11 s303 (by decide)) s12 s304 (by decide)) s13 s305 (by decide)) s14 s306 (by decide)) s15 s307 (by decide)) s16 s308 (by decide)) s17 s309 (by decide)) s18 s310 (by decide))
  · exact finish 147 13 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (start 147) s1 s295 (by decide)) s2 s296 (by decide)) s3 s297 (by decide)) s4 s298 (by decide)) s5 s299 (by decide)) s6 s300 (by decide)) s7 s301 (by decide)) s8 s302 (by decide)) s9 s303 (by decide)) s10 s304 (by decide)) s11 s305 (by decide)) s12 s306 (by decide))
  · exact finish 148 11 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (start 148) s1 s297 (by decide)) s2 s298 (by decide)) s3 s299 (by decide)) s4 s300 (by decide)) s5 s301 (by decide)) s6 s302 (by decide)) s7 s303 (by decide)) s8 s304 (by decide)) s9 s305 (by decide)) s10 s306 (by decide))
  · exact finish 149 13 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (start 149) s1 s299 (by decide)) s2 s300 (by decide)) s3 s301 (by decide)) s4 s302 (by decide)) s5 s303 (by decide)) s6 s304 (by decide)) s7 s305 (by decide)) s8 s306 (by decide)) s9 s307 (by decide)) s10 s308 (by decide)) s11 s309 (by decide)) s12 s310 (by decide))
  · exact finish 150 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 150) s1 s301 (by decide)) s2 s302 (by decide)) s3 s303 (by decide)) s4 s304 (by decide)) s5 s305 (by decide)) s6 s306 (by decide))
  · exact finish 151 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 151) s1 s303 (by decide)) s2 s304 (by decide)) s3 s305 (by decide)) s4 s306 (by decide))
  · exact finish 152 3 (by norm_num) (by norm_num)
      (more (more (start 152) s1 s305 (by decide)) s2 s306 (by decide))
  · exact finish 153 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 153) s1 s307 (by decide)) s2 s308 (by decide)) s3 s309 (by decide)) s4 s310 (by decide))
  · exact finish 154 3 (by norm_num) (by norm_num)
      (more (more (start 154) s1 s309 (by decide)) s2 s310 (by decide))
  · exact finish 155 3 (by norm_num) (by norm_num)
      (more (more (start 155) s1 s311 (by decide)) s2 s312 (by decide))
  · exact finish 156 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 156) s1 s313 (by decide)) s2 s314 (by decide)) s3 s315 (by decide)) s4 s316 (by decide))
  · exact finish 157 3 (by norm_num) (by norm_num)
      (more (more (start 157) s1 s315 (by decide)) s2 s316 (by decide))
  · exact finish 158 31 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (start 158) s1 s317 (by decide)) s2 s318 (by decide)) s3 s319 (by decide)) s4 s320 (by decide)) s5 s321 (by decide)) s6 s322 (by decide)) s7 s323 (by decide)) s8 s324 (by decide)) s9 s325 (by decide)) s10 s326 (by decide)) s11 s327 (by decide)) s12 s328 (by decide)) s13 s329 (by decide)) s14 s330 (by decide)) s15 s331 (by decide)) s16 s332 (by decide)) s17 s333 (by decide)) s18 s334 (by decide)) s19 s335 (by decide)) s20 s336 (by decide)) s21 s337 (by decide)) s22 s338 (by decide)) s23 s339 (by decide)) s24 s340 (by decide)) s25 s341 (by decide)) s26 s342 (by decide)) s27 s343 (by decide)) s28 s344 (by decide)) s29 s345 (by decide)) s30 s346 (by decide))
  · exact finish 159 13 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (start 159) s1 s319 (by decide)) s2 s320 (by decide)) s3 s321 (by decide)) s4 s322 (by decide)) s5 s323 (by decide)) s6 s324 (by decide)) s7 s325 (by decide)) s8 s326 (by decide)) s9 s327 (by decide)) s10 s328 (by decide)) s11 s329 (by decide)) s12 s330 (by decide))
  · exact finish 160 11 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (start 160) s1 s321 (by decide)) s2 s322 (by decide)) s3 s323 (by decide)) s4 s324 (by decide)) s5 s325 (by decide)) s6 s326 (by decide)) s7 s327 (by decide)) s8 s328 (by decide)) s9 s329 (by decide)) s10 s330 (by decide))

set_option maxHeartbeats 2400000 in
private lemma block161 (n : ℕ) (lo : 161 ≤ n) (hi : n ≤ 180) : aSigma n = aPrime n := by
  interval_cases n
  · exact finish 161 31 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (start 161) s1 s323 (by decide)) s2 s324 (by decide)) s3 s325 (by decide)) s4 s326 (by decide)) s5 s327 (by decide)) s6 s328 (by decide)) s7 s329 (by decide)) s8 s330 (by decide)) s9 s331 (by decide)) s10 s332 (by decide)) s11 s333 (by decide)) s12 s334 (by decide)) s13 s335 (by decide)) s14 s336 (by decide)) s15 s337 (by decide)) s16 s338 (by decide)) s17 s339 (by decide)) s18 s340 (by decide)) s19 s341 (by decide)) s20 s342 (by decide)) s21 s343 (by decide)) s22 s344 (by decide)) s23 s345 (by decide)) s24 s346 (by decide)) s25 s347 (by decide)) s26 s348 (by decide)) s27 s349 (by decide)) s28 s350 (by decide)) s29 s351 (by decide)) s30 s352 (by decide))
  · exact finish 162 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 162) s1 s325 (by decide)) s2 s326 (by decide)) s3 s327 (by decide)) s4 s328 (by decide)) s5 s329 (by decide)) s6 s330 (by decide))
  · exact finish 163 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 163) s1 s327 (by decide)) s2 s328 (by decide)) s3 s329 (by decide)) s4 s330 (by decide))
  · exact finish 164 3 (by norm_num) (by norm_num)
      (more (more (start 164) s1 s329 (by decide)) s2 s330 (by decide))
  · exact finish 165 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 165) s1 s331 (by decide)) s2 s332 (by decide)) s3 s333 (by decide)) s4 s334 (by decide)) s5 s335 (by decide)) s6 s336 (by decide))
  · exact finish 166 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 166) s1 s333 (by decide)) s2 s334 (by decide)) s3 s335 (by decide)) s4 s336 (by decide))
  · exact finish 167 3 (by norm_num) (by norm_num)
      (more (more (start 167) s1 s335 (by decide)) s2 s336 (by decide))
  · exact finish 168 11 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (start 168) s1 s337 (by decide)) s2 s338 (by decide)) s3 s339 (by decide)) s4 s340 (by decide)) s5 s341 (by decide)) s6 s342 (by decide)) s7 s343 (by decide)) s8 s344 (by decide)) s9 s345 (by decide)) s10 s346 (by decide))
  · exact finish 169 11 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (start 169) s1 s339 (by decide)) s2 s340 (by decide)) s3 s341 (by decide)) s4 s342 (by decide)) s5 s343 (by decide)) s6 s344 (by decide)) s7 s345 (by decide)) s8 s346 (by decide)) s9 s347 (by decide)) s10 s348 (by decide))
  · exact finish 170 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 170) s1 s341 (by decide)) s2 s342 (by decide)) s3 s343 (by decide)) s4 s344 (by decide)) s5 s345 (by decide)) s6 s346 (by decide))
  · exact finish 171 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 171) s1 s343 (by decide)) s2 s344 (by decide)) s3 s345 (by decide)) s4 s346 (by decide))
  · exact finish 172 3 (by norm_num) (by norm_num)
      (more (more (start 172) s1 s345 (by decide)) s2 s346 (by decide))
  · exact finish 173 3 (by norm_num) (by norm_num)
      (more (more (start 173) s1 s347 (by decide)) s2 s348 (by decide))
  · exact finish 174 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 174) s1 s349 (by decide)) s2 s350 (by decide)) s3 s351 (by decide)) s4 s352 (by decide))
  · exact finish 175 3 (by norm_num) (by norm_num)
      (more (more (start 175) s1 s351 (by decide)) s2 s352 (by decide))
  · exact finish 176 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 176) s1 s353 (by decide)) s2 s354 (by decide)) s3 s355 (by decide)) s4 s356 (by decide)) s5 s357 (by decide)) s6 s358 (by decide))
  · exact finish 177 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 177) s1 s355 (by decide)) s2 s356 (by decide)) s3 s357 (by decide)) s4 s358 (by decide))
  · exact finish 178 3 (by norm_num) (by norm_num)
      (more (more (start 178) s1 s357 (by decide)) s2 s358 (by decide))
  · exact finish 179 31 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (start 179) s1 s359 (by decide)) s2 s360 (by decide)) s3 s361 (by decide)) s4 s362 (by decide)) s5 s363 (by decide)) s6 s364 (by decide)) s7 s365 (by decide)) s8 s366 (by decide)) s9 s367 (by decide)) s10 s368 (by decide)) s11 s369 (by decide)) s12 s370 (by decide)) s13 s371 (by decide)) s14 s372 (by decide)) s15 s373 (by decide)) s16 s374 (by decide)) s17 s375 (by decide)) s18 s376 (by decide)) s19 s377 (by decide)) s20 s378 (by decide)) s21 s379 (by decide)) s22 s380 (by decide)) s23 s381 (by decide)) s24 s382 (by decide)) s25 s383 (by decide)) s26 s384 (by decide)) s27 s385 (by decide)) s28 s386 (by decide)) s29 s387 (by decide)) s30 s388 (by decide))
  · exact finish 180 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 180) s1 s361 (by decide)) s2 s362 (by decide)) s3 s363 (by decide)) s4 s364 (by decide)) s5 s365 (by decide)) s6 s366 (by decide))

set_option maxHeartbeats 2400000 in
private lemma block181 (n : ℕ) (lo : 181 ≤ n) (hi : n ≤ 200) : aSigma n = aPrime n := by
  interval_cases n
  · exact finish 181 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 181) s1 s363 (by decide)) s2 s364 (by decide)) s3 s365 (by decide)) s4 s366 (by decide))
  · exact finish 182 3 (by norm_num) (by norm_num)
      (more (more (start 182) s1 s365 (by decide)) s2 s366 (by decide))
  · exact finish 183 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 183) s1 s367 (by decide)) s2 s368 (by decide)) s3 s369 (by decide)) s4 s370 (by decide)) s5 s371 (by decide)) s6 s372 (by decide))
  · exact finish 184 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 184) s1 s369 (by decide)) s2 s370 (by decide)) s3 s371 (by decide)) s4 s372 (by decide))
  · exact finish 185 3 (by norm_num) (by norm_num)
      (more (more (start 185) s1 s371 (by decide)) s2 s372 (by decide))
  · exact finish 186 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 186) s1 s373 (by decide)) s2 s374 (by decide)) s3 s375 (by decide)) s4 s376 (by decide)) s5 s377 (by decide)) s6 s378 (by decide))
  · exact finish 187 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 187) s1 s375 (by decide)) s2 s376 (by decide)) s3 s377 (by decide)) s4 s378 (by decide))
  · exact finish 188 3 (by norm_num) (by norm_num)
      (more (more (start 188) s1 s377 (by decide)) s2 s378 (by decide))
  · exact finish 189 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 189) s1 s379 (by decide)) s2 s380 (by decide)) s3 s381 (by decide)) s4 s382 (by decide))
  · exact finish 190 3 (by norm_num) (by norm_num)
      (more (more (start 190) s1 s381 (by decide)) s2 s382 (by decide))
  · exact finish 191 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 191) s1 s383 (by decide)) s2 s384 (by decide)) s3 s385 (by decide)) s4 s386 (by decide)) s5 s387 (by decide)) s6 s388 (by decide))
  · exact finish 192 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 192) s1 s385 (by decide)) s2 s386 (by decide)) s3 s387 (by decide)) s4 s388 (by decide))
  · exact finish 193 3 (by norm_num) (by norm_num)
      (more (more (start 193) s1 s387 (by decide)) s2 s388 (by decide))
  · exact finish 194 13 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (start 194) s1 s389 (by decide)) s2 s390 (by decide)) s3 s391 (by decide)) s4 s392 (by decide)) s5 s393 (by decide)) s6 s394 (by decide)) s7 s395 (by decide)) s8 s396 (by decide)) s9 s397 (by decide)) s10 s398 (by decide)) s11 s399 (by decide)) s12 s400 (by decide))
  · exact finish 195 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 195) s1 s391 (by decide)) s2 s392 (by decide)) s3 s393 (by decide)) s4 s394 (by decide)) s5 s395 (by decide)) s6 s396 (by decide))
  · exact finish 196 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 196) s1 s393 (by decide)) s2 s394 (by decide)) s3 s395 (by decide)) s4 s396 (by decide))
  · exact finish 197 3 (by norm_num) (by norm_num)
      (more (more (start 197) s1 s395 (by decide)) s2 s396 (by decide))
  · exact finish 198 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 198) s1 s397 (by decide)) s2 s398 (by decide)) s3 s399 (by decide)) s4 s400 (by decide))
  · exact finish 199 3 (by norm_num) (by norm_num)
      (more (more (start 199) s1 s399 (by decide)) s2 s400 (by decide))
  · exact finish 200 19 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (start 200) s1 s401 (by decide)) s2 s402 (by decide)) s3 s403 (by decide)) s4 s404 (by decide)) s5 s405 (by decide)) s6 s406 (by decide)) s7 s407 (by decide)) s8 s408 (by decide)) s9 s409 (by decide)) s10 s410 (by decide)) s11 s411 (by decide)) s12 s412 (by decide)) s13 s413 (by decide)) s14 s414 (by decide)) s15 s415 (by decide)) s16 s416 (by decide)) s17 s417 (by decide)) s18 s418 (by decide))

set_option maxHeartbeats 2400000 in
private lemma block201 (n : ℕ) (lo : 201 ≤ n) (hi : n ≤ 220) : aSigma n = aPrime n := by
  interval_cases n
  · exact finish 201 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 201) s1 s403 (by decide)) s2 s404 (by decide)) s3 s405 (by decide)) s4 s406 (by decide)) s5 s407 (by decide)) s6 s408 (by decide))
  · exact finish 202 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 202) s1 s405 (by decide)) s2 s406 (by decide)) s3 s407 (by decide)) s4 s408 (by decide))
  · exact finish 203 3 (by norm_num) (by norm_num)
      (more (more (start 203) s1 s407 (by decide)) s2 s408 (by decide))
  · exact finish 204 11 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (start 204) s1 s409 (by decide)) s2 s410 (by decide)) s3 s411 (by decide)) s4 s412 (by decide)) s5 s413 (by decide)) s6 s414 (by decide)) s7 s415 (by decide)) s8 s416 (by decide)) s9 s417 (by decide)) s10 s418 (by decide))
  · exact finish 205 11 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (start 205) s1 s411 (by decide)) s2 s412 (by decide)) s3 s413 (by decide)) s4 s414 (by decide)) s5 s415 (by decide)) s6 s416 (by decide)) s7 s417 (by decide)) s8 s418 (by decide)) s9 s419 (by decide)) s10 s420 (by decide))
  · exact finish 206 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 206) s1 s413 (by decide)) s2 s414 (by decide)) s3 s415 (by decide)) s4 s416 (by decide)) s5 s417 (by decide)) s6 s418 (by decide))
  · exact finish 207 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 207) s1 s415 (by decide)) s2 s416 (by decide)) s3 s417 (by decide)) s4 s418 (by decide))
  · exact finish 208 3 (by norm_num) (by norm_num)
      (more (more (start 208) s1 s417 (by decide)) s2 s418 (by decide))
  · exact finish 209 3 (by norm_num) (by norm_num)
      (more (more (start 209) s1 s419 (by decide)) s2 s420 (by decide))
  · exact finish 210 11 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (start 210) s1 s421 (by decide)) s2 s422 (by decide)) s3 s423 (by decide)) s4 s424 (by decide)) s5 s425 (by decide)) s6 s426 (by decide)) s7 s427 (by decide)) s8 s428 (by decide)) s9 s429 (by decide)) s10 s430 (by decide))
  · exact finish 211 11 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (start 211) s1 s423 (by decide)) s2 s424 (by decide)) s3 s425 (by decide)) s4 s426 (by decide)) s5 s427 (by decide)) s6 s428 (by decide)) s7 s429 (by decide)) s8 s430 (by decide)) s9 s431 (by decide)) s10 s432 (by decide))
  · exact finish 212 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 212) s1 s425 (by decide)) s2 s426 (by decide)) s3 s427 (by decide)) s4 s428 (by decide)) s5 s429 (by decide)) s6 s430 (by decide))
  · exact finish 213 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 213) s1 s427 (by decide)) s2 s428 (by decide)) s3 s429 (by decide)) s4 s430 (by decide))
  · exact finish 214 3 (by norm_num) (by norm_num)
      (more (more (start 214) s1 s429 (by decide)) s2 s430 (by decide))
  · exact finish 215 3 (by norm_num) (by norm_num)
      (more (more (start 215) s1 s431 (by decide)) s2 s432 (by decide))
  · exact finish 216 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 216) s1 s433 (by decide)) s2 s434 (by decide)) s3 s435 (by decide)) s4 s436 (by decide)) s5 s437 (by decide)) s6 s438 (by decide))
  · exact finish 217 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 217) s1 s435 (by decide)) s2 s436 (by decide)) s3 s437 (by decide)) s4 s438 (by decide))
  · exact finish 218 3 (by norm_num) (by norm_num)
      (more (more (start 218) s1 s437 (by decide)) s2 s438 (by decide))
  · exact finish 219 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 219) s1 s439 (by decide)) s2 s440 (by decide)) s3 s441 (by decide)) s4 s442 (by decide))
  · exact finish 220 3 (by norm_num) (by norm_num)
      (more (more (start 220) s1 s441 (by decide)) s2 s442 (by decide))

set_option maxHeartbeats 2400000 in
private lemma block221 (n : ℕ) (lo : 221 ≤ n) (hi : n ≤ 240) : aSigma n = aPrime n := by
  interval_cases n
  · exact finish 221 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 221) s1 s443 (by decide)) s2 s444 (by decide)) s3 s445 (by decide)) s4 s446 (by decide)) s5 s447 (by decide)) s6 s448 (by decide))
  · exact finish 222 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 222) s1 s445 (by decide)) s2 s446 (by decide)) s3 s447 (by decide)) s4 s448 (by decide))
  · exact finish 223 3 (by norm_num) (by norm_num)
      (more (more (start 223) s1 s447 (by decide)) s2 s448 (by decide))
  · exact finish 224 13 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (start 224) s1 s449 (by decide)) s2 s450 (by decide)) s3 s451 (by decide)) s4 s452 (by decide)) s5 s453 (by decide)) s6 s454 (by decide)) s7 s455 (by decide)) s8 s456 (by decide)) s9 s457 (by decide)) s10 s458 (by decide)) s11 s459 (by decide)) s12 s460 (by decide))
  · exact finish 225 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 225) s1 s451 (by decide)) s2 s452 (by decide)) s3 s453 (by decide)) s4 s454 (by decide)) s5 s455 (by decide)) s6 s456 (by decide))
  · exact finish 226 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 226) s1 s453 (by decide)) s2 s454 (by decide)) s3 s455 (by decide)) s4 s456 (by decide))
  · exact finish 227 3 (by norm_num) (by norm_num)
      (more (more (start 227) s1 s455 (by decide)) s2 s456 (by decide))
  · exact finish 228 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 228) s1 s457 (by decide)) s2 s458 (by decide)) s3 s459 (by decide)) s4 s460 (by decide))
  · exact finish 229 3 (by norm_num) (by norm_num)
      (more (more (start 229) s1 s459 (by decide)) s2 s460 (by decide))
  · exact finish 230 3 (by norm_num) (by norm_num)
      (more (more (start 230) s1 s461 (by decide)) s2 s462 (by decide))
  · exact finish 231 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 231) s1 s463 (by decide)) s2 s464 (by decide)) s3 s465 (by decide)) s4 s466 (by decide))
  · exact finish 232 3 (by norm_num) (by norm_num)
      (more (more (start 232) s1 s465 (by decide)) s2 s466 (by decide))
  · exact finish 233 13 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (start 233) s1 s467 (by decide)) s2 s468 (by decide)) s3 s469 (by decide)) s4 s470 (by decide)) s5 s471 (by decide)) s6 s472 (by decide)) s7 s473 (by decide)) s8 s474 (by decide)) s9 s475 (by decide)) s10 s476 (by decide)) s11 s477 (by decide)) s12 s478 (by decide))
  · exact finish 234 11 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (start 234) s1 s469 (by decide)) s2 s470 (by decide)) s3 s471 (by decide)) s4 s472 (by decide)) s5 s473 (by decide)) s6 s474 (by decide)) s7 s475 (by decide)) s8 s476 (by decide)) s9 s477 (by decide)) s10 s478 (by decide))
  · exact finish 235 17 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (start 235) s1 s471 (by decide)) s2 s472 (by decide)) s3 s473 (by decide)) s4 s474 (by decide)) s5 s475 (by decide)) s6 s476 (by decide)) s7 s477 (by decide)) s8 s478 (by decide)) s9 s479 (by decide)) s10 s480 (by decide)) s11 s481 (by decide)) s12 s482 (by decide)) s13 s483 (by decide)) s14 s484 (by decide)) s15 s485 (by decide)) s16 s486 (by decide))
  · exact finish 236 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 236) s1 s473 (by decide)) s2 s474 (by decide)) s3 s475 (by decide)) s4 s476 (by decide)) s5 s477 (by decide)) s6 s478 (by decide))
  · exact finish 237 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 237) s1 s475 (by decide)) s2 s476 (by decide)) s3 s477 (by decide)) s4 s478 (by decide))
  · exact finish 238 3 (by norm_num) (by norm_num)
      (more (more (start 238) s1 s477 (by decide)) s2 s478 (by decide))
  · exact finish 239 13 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (start 239) s1 s479 (by decide)) s2 s480 (by decide)) s3 s481 (by decide)) s4 s482 (by decide)) s5 s483 (by decide)) s6 s484 (by decide)) s7 s485 (by decide)) s8 s486 (by decide)) s9 s487 (by decide)) s10 s488 (by decide)) s11 s489 (by decide)) s12 s490 (by decide))
  · exact finish 240 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 240) s1 s481 (by decide)) s2 s482 (by decide)) s3 s483 (by decide)) s4 s484 (by decide)) s5 s485 (by decide)) s6 s486 (by decide))

set_option maxHeartbeats 2400000 in
private lemma block241 (n : ℕ) (lo : 241 ≤ n) (hi : n ≤ 260) : aSigma n = aPrime n := by
  interval_cases n
  · exact finish 241 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 241) s1 s483 (by decide)) s2 s484 (by decide)) s3 s485 (by decide)) s4 s486 (by decide))
  · exact finish 242 3 (by norm_num) (by norm_num)
      (more (more (start 242) s1 s485 (by decide)) s2 s486 (by decide))
  · exact finish 243 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 243) s1 s487 (by decide)) s2 s488 (by decide)) s3 s489 (by decide)) s4 s490 (by decide))
  · exact finish 244 3 (by norm_num) (by norm_num)
      (more (more (start 244) s1 s489 (by decide)) s2 s490 (by decide))
  · exact finish 245 13 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (start 245) s1 s491 (by decide)) s2 s492 (by decide)) s3 s493 (by decide)) s4 s494 (by decide)) s5 s495 (by decide)) s6 s496 (by decide)) s7 s497 (by decide)) s8 s498 (by decide)) s9 s499 (by decide)) s10 s500 (by decide)) s11 s501 (by decide)) s12 s502 (by decide))
  · exact finish 246 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 246) s1 s493 (by decide)) s2 s494 (by decide)) s3 s495 (by decide)) s4 s496 (by decide)) s5 s497 (by decide)) s6 s498 (by decide))
  · exact finish 247 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 247) s1 s495 (by decide)) s2 s496 (by decide)) s3 s497 (by decide)) s4 s498 (by decide))
  · exact finish 248 3 (by norm_num) (by norm_num)
      (more (more (start 248) s1 s497 (by decide)) s2 s498 (by decide))
  · exact finish 249 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 249) s1 s499 (by decide)) s2 s500 (by decide)) s3 s501 (by decide)) s4 s502 (by decide))
  · exact finish 250 3 (by norm_num) (by norm_num)
      (more (more (start 250) s1 s501 (by decide)) s2 s502 (by decide))
  · exact finish 251 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 251) s1 s503 (by decide)) s2 s504 (by decide)) s3 s505 (by decide)) s4 s506 (by decide)) s5 s507 (by decide)) s6 s508 (by decide))
  · exact finish 252 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 252) s1 s505 (by decide)) s2 s506 (by decide)) s3 s507 (by decide)) s4 s508 (by decide))
  · exact finish 253 3 (by norm_num) (by norm_num)
      (more (more (start 253) s1 s507 (by decide)) s2 s508 (by decide))
  · exact finish 254 13 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (start 254) s1 s509 (by decide)) s2 s510 (by decide)) s3 s511 (by decide)) s4 s512 (by decide)) s5 s513 (by decide)) s6 s514 (by decide)) s7 s515 (by decide)) s8 s516 (by decide)) s9 s517 (by decide)) s10 s518 (by decide)) s11 s519 (by decide)) s12 s520 (by decide))
  · exact finish 255 11 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (start 255) s1 s511 (by decide)) s2 s512 (by decide)) s3 s513 (by decide)) s4 s514 (by decide)) s5 s515 (by decide)) s6 s516 (by decide)) s7 s517 (by decide)) s8 s518 (by decide)) s9 s519 (by decide)) s10 s520 (by decide))
  · exact finish 256 11 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (start 256) s1 s513 (by decide)) s2 s514 (by decide)) s3 s515 (by decide)) s4 s516 (by decide)) s5 s517 (by decide)) s6 s518 (by decide)) s7 s519 (by decide)) s8 s520 (by decide)) s9 s521 (by decide)) s10 s522 (by decide))
  · exact finish 257 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 257) s1 s515 (by decide)) s2 s516 (by decide)) s3 s517 (by decide)) s4 s518 (by decide)) s5 s519 (by decide)) s6 s520 (by decide))
  · exact finish 258 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 258) s1 s517 (by decide)) s2 s518 (by decide)) s3 s519 (by decide)) s4 s520 (by decide))
  · exact finish 259 3 (by norm_num) (by norm_num)
      (more (more (start 259) s1 s519 (by decide)) s2 s520 (by decide))
  · exact finish 260 3 (by norm_num) (by norm_num)
      (more (more (start 260) s1 s521 (by decide)) s2 s522 (by decide))

set_option maxHeartbeats 2400000 in
private lemma block261 (n : ℕ) (lo : 261 ≤ n) (hi : n ≤ 280) : aSigma n = aPrime n := by
  interval_cases n
  · exact finish 261 19 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (start 261) s1 s523 (by decide)) s2 s524 (by decide)) s3 s525 (by decide)) s4 s526 (by decide)) s5 s527 (by decide)) s6 s528 (by decide)) s7 s529 (by decide)) s8 s530 (by decide)) s9 s531 (by decide)) s10 s532 (by decide)) s11 s533 (by decide)) s12 s534 (by decide)) s13 s535 (by decide)) s14 s536 (by decide)) s15 s537 (by decide)) s16 s538 (by decide)) s17 s539 (by decide)) s18 s540 (by decide))
  · exact finish 262 17 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (start 262) s1 s525 (by decide)) s2 s526 (by decide)) s3 s527 (by decide)) s4 s528 (by decide)) s5 s529 (by decide)) s6 s530 (by decide)) s7 s531 (by decide)) s8 s532 (by decide)) s9 s533 (by decide)) s10 s534 (by decide)) s11 s535 (by decide)) s12 s536 (by decide)) s13 s537 (by decide)) s14 s538 (by decide)) s15 s539 (by decide)) s16 s540 (by decide))
  · exact finish 263 31 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (start 263) s1 s527 (by decide)) s2 s528 (by decide)) s3 s529 (by decide)) s4 s530 (by decide)) s5 s531 (by decide)) s6 s532 (by decide)) s7 s533 (by decide)) s8 s534 (by decide)) s9 s535 (by decide)) s10 s536 (by decide)) s11 s537 (by decide)) s12 s538 (by decide)) s13 s539 (by decide)) s14 s540 (by decide)) s15 s541 (by decide)) s16 s542 (by decide)) s17 s543 (by decide)) s18 s544 (by decide)) s19 s545 (by decide)) s20 s546 (by decide)) s21 s547 (by decide)) s22 s548 (by decide)) s23 s549 (by decide)) s24 s550 (by decide)) s25 s551 (by decide)) s26 s552 (by decide)) s27 s553 (by decide)) s28 s554 (by decide)) s29 s555 (by decide)) s30 s556 (by decide))
  · exact finish 264 13 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (start 264) s1 s529 (by decide)) s2 s530 (by decide)) s3 s531 (by decide)) s4 s532 (by decide)) s5 s533 (by decide)) s6 s534 (by decide)) s7 s535 (by decide)) s8 s536 (by decide)) s9 s537 (by decide)) s10 s538 (by decide)) s11 s539 (by decide)) s12 s540 (by decide))
  · exact finish 265 11 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (start 265) s1 s531 (by decide)) s2 s532 (by decide)) s3 s533 (by decide)) s4 s534 (by decide)) s5 s535 (by decide)) s6 s536 (by decide)) s7 s537 (by decide)) s8 s538 (by decide)) s9 s539 (by decide)) s10 s540 (by decide))
  · exact finish 266 31 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (start 266) s1 s533 (by decide)) s2 s534 (by decide)) s3 s535 (by decide)) s4 s536 (by decide)) s5 s537 (by decide)) s6 s538 (by decide)) s7 s539 (by decide)) s8 s540 (by decide)) s9 s541 (by decide)) s10 s542 (by decide)) s11 s543 (by decide)) s12 s544 (by decide)) s13 s545 (by decide)) s14 s546 (by decide)) s15 s547 (by decide)) s16 s548 (by decide)) s17 s549 (by decide)) s18 s550 (by decide)) s19 s551 (by decide)) s20 s552 (by decide)) s21 s553 (by decide)) s22 s554 (by decide)) s23 s555 (by decide)) s24 s556 (by decide)) s25 s557 (by decide)) s26 s558 (by decide)) s27 s559 (by decide)) s28 s560 (by decide)) s29 s561 (by decide)) s30 s562 (by decide))
  · exact finish 267 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 267) s1 s535 (by decide)) s2 s536 (by decide)) s3 s537 (by decide)) s4 s538 (by decide)) s5 s539 (by decide)) s6 s540 (by decide))
  · exact finish 268 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 268) s1 s537 (by decide)) s2 s538 (by decide)) s3 s539 (by decide)) s4 s540 (by decide))
  · exact finish 269 3 (by norm_num) (by norm_num)
      (more (more (start 269) s1 s539 (by decide)) s2 s540 (by decide))
  · exact finish 270 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 270) s1 s541 (by decide)) s2 s542 (by decide)) s3 s543 (by decide)) s4 s544 (by decide)) s5 s545 (by decide)) s6 s546 (by decide))
  · exact finish 271 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 271) s1 s543 (by decide)) s2 s544 (by decide)) s3 s545 (by decide)) s4 s546 (by decide))
  · exact finish 272 3 (by norm_num) (by norm_num)
      (more (more (start 272) s1 s545 (by decide)) s2 s546 (by decide))
  · exact finish 273 11 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (start 273) s1 s547 (by decide)) s2 s548 (by decide)) s3 s549 (by decide)) s4 s550 (by decide)) s5 s551 (by decide)) s6 s552 (by decide)) s7 s553 (by decide)) s8 s554 (by decide)) s9 s555 (by decide)) s10 s556 (by decide))
  · exact finish 274 23 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (start 274) s1 s549 (by decide)) s2 s550 (by decide)) s3 s551 (by decide)) s4 s552 (by decide)) s5 s553 (by decide)) s6 s554 (by decide)) s7 s555 (by decide)) s8 s556 (by decide)) s9 s557 (by decide)) s10 s558 (by decide)) s11 s559 (by decide)) s12 s560 (by decide)) s13 s561 (by decide)) s14 s562 (by decide)) s15 s563 (by decide)) s16 s564 (by decide)) s17 s565 (by decide)) s18 s566 (by decide)) s19 s567 (by decide)) s20 s568 (by decide)) s21 s569 (by decide)) s22 s570 (by decide))
  · exact finish 275 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 275) s1 s551 (by decide)) s2 s552 (by decide)) s3 s553 (by decide)) s4 s554 (by decide)) s5 s555 (by decide)) s6 s556 (by decide))
  · exact finish 276 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 276) s1 s553 (by decide)) s2 s554 (by decide)) s3 s555 (by decide)) s4 s556 (by decide))
  · exact finish 277 3 (by norm_num) (by norm_num)
      (more (more (start 277) s1 s555 (by decide)) s2 s556 (by decide))
  · exact finish 278 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 278) s1 s557 (by decide)) s2 s558 (by decide)) s3 s559 (by decide)) s4 s560 (by decide)) s5 s561 (by decide)) s6 s562 (by decide))
  · exact finish 279 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 279) s1 s559 (by decide)) s2 s560 (by decide)) s3 s561 (by decide)) s4 s562 (by decide))
  · exact finish 280 3 (by norm_num) (by norm_num)
      (more (more (start 280) s1 s561 (by decide)) s2 s562 (by decide))

set_option maxHeartbeats 2400000 in
private lemma block281 (n : ℕ) (lo : 281 ≤ n) (hi : n ≤ 300) : aSigma n = aPrime n := by
  interval_cases n
  · exact finish 281 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 281) s1 s563 (by decide)) s2 s564 (by decide)) s3 s565 (by decide)) s4 s566 (by decide)) s5 s567 (by decide)) s6 s568 (by decide))
  · exact finish 282 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 282) s1 s565 (by decide)) s2 s566 (by decide)) s3 s567 (by decide)) s4 s568 (by decide))
  · exact finish 283 3 (by norm_num) (by norm_num)
      (more (more (start 283) s1 s567 (by decide)) s2 s568 (by decide))
  · exact finish 284 3 (by norm_num) (by norm_num)
      (more (more (start 284) s1 s569 (by decide)) s2 s570 (by decide))
  · exact finish 285 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 285) s1 s571 (by decide)) s2 s572 (by decide)) s3 s573 (by decide)) s4 s574 (by decide)) s5 s575 (by decide)) s6 s576 (by decide))
  · exact finish 286 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 286) s1 s573 (by decide)) s2 s574 (by decide)) s3 s575 (by decide)) s4 s576 (by decide))
  · exact finish 287 3 (by norm_num) (by norm_num)
      (more (more (start 287) s1 s575 (by decide)) s2 s576 (by decide))
  · exact finish 288 11 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (start 288) s1 s577 (by decide)) s2 s578 (by decide)) s3 s579 (by decide)) s4 s580 (by decide)) s5 s581 (by decide)) s6 s582 (by decide)) s7 s583 (by decide)) s8 s584 (by decide)) s9 s585 (by decide)) s10 s586 (by decide))
  · exact finish 289 23 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (start 289) s1 s579 (by decide)) s2 s580 (by decide)) s3 s581 (by decide)) s4 s582 (by decide)) s5 s583 (by decide)) s6 s584 (by decide)) s7 s585 (by decide)) s8 s586 (by decide)) s9 s587 (by decide)) s10 s588 (by decide)) s11 s589 (by decide)) s12 s590 (by decide)) s13 s591 (by decide)) s14 s592 (by decide)) s15 s593 (by decide)) s16 s594 (by decide)) s17 s595 (by decide)) s18 s596 (by decide)) s19 s597 (by decide)) s20 s598 (by decide)) s21 s599 (by decide)) s22 s600 (by decide))
  · exact finish 290 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 290) s1 s581 (by decide)) s2 s582 (by decide)) s3 s583 (by decide)) s4 s584 (by decide)) s5 s585 (by decide)) s6 s586 (by decide))
  · exact finish 291 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 291) s1 s583 (by decide)) s2 s584 (by decide)) s3 s585 (by decide)) s4 s586 (by decide))
  · exact finish 292 3 (by norm_num) (by norm_num)
      (more (more (start 292) s1 s585 (by decide)) s2 s586 (by decide))
  · exact finish 293 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 293) s1 s587 (by decide)) s2 s588 (by decide)) s3 s589 (by decide)) s4 s590 (by decide)) s5 s591 (by decide)) s6 s592 (by decide))
  · exact finish 294 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 294) s1 s589 (by decide)) s2 s590 (by decide)) s3 s591 (by decide)) s4 s592 (by decide))
  · exact finish 295 3 (by norm_num) (by norm_num)
      (more (more (start 295) s1 s591 (by decide)) s2 s592 (by decide))
  · exact finish 296 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 296) s1 s593 (by decide)) s2 s594 (by decide)) s3 s595 (by decide)) s4 s596 (by decide)) s5 s597 (by decide)) s6 s598 (by decide))
  · exact finish 297 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 297) s1 s595 (by decide)) s2 s596 (by decide)) s3 s597 (by decide)) s4 s598 (by decide))
  · exact finish 298 3 (by norm_num) (by norm_num)
      (more (more (start 298) s1 s597 (by decide)) s2 s598 (by decide))
  · exact finish 299 3 (by norm_num) (by norm_num)
      (more (more (start 299) s1 s599 (by decide)) s2 s600 (by decide))
  · exact finish 300 7 (by norm_num) (by norm_num)
      (more (more (more (more (more (more (start 300) s1 s601 (by decide)) s2 s602 (by decide)) s3 s603 (by decide)) s4 s604 (by decide)) s5 s605 (by decide)) s6 s606 (by decide))

set_option maxHeartbeats 2400000 in
private lemma block301 (n : ℕ) (lo : 301 ≤ n) (hi : n ≤ 301) : aSigma n = aPrime n := by
  interval_cases n
  · exact finish 301 5 (by norm_num) (by norm_num)
      (more (more (more (more (start 301) s1 s603 (by decide)) s2 s604 (by decide)) s3 s605 (by decide)) s4 s606 (by decide))

theorem OMA.solution : OMA.R_oeis_a054906_R1_H2_R1.H1 := by
  intro n lo hi
  by_cases h1 : n ≤ 20
  · exact block1 n (by omega) h1
  by_cases h21 : n ≤ 40
  · exact block21 n (by omega) h21
  by_cases h41 : n ≤ 60
  · exact block41 n (by omega) h41
  by_cases h61 : n ≤ 80
  · exact block61 n (by omega) h61
  by_cases h81 : n ≤ 100
  · exact block81 n (by omega) h81
  by_cases h101 : n ≤ 120
  · exact block101 n (by omega) h101
  by_cases h121 : n ≤ 140
  · exact block121 n (by omega) h121
  by_cases h141 : n ≤ 160
  · exact block141 n (by omega) h141
  by_cases h161 : n ≤ 180
  · exact block161 n (by omega) h161
  by_cases h181 : n ≤ 200
  · exact block181 n (by omega) h181
  by_cases h201 : n ≤ 220
  · exact block201 n (by omega) h201
  by_cases h221 : n ≤ 240
  · exact block221 n (by omega) h221
  by_cases h241 : n ≤ 260
  · exact block241 n (by omega) h241
  by_cases h261 : n ≤ 280
  · exact block261 n (by omega) h261
  by_cases h281 : n ≤ 300
  · exact block281 n (by omega) h281
  exact block301 n (by omega) hi
