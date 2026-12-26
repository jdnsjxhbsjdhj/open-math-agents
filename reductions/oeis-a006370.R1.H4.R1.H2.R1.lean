import OMAReductions.R_oeis_a006370_R1_H4_R1

/-!
Reduction oeis-a006370.R1.H4.R1.H2.R1 of step H2 of oeis-a006370.R1.H4.R1
(154 remaining Collatz residue classes modulo 8192 = 2^13).

Lifts each class 7 bits to 19712 classes modulo 2^20 = 1048576, certifies 7441 classes
(37.75% eliminated) whose Collatz orbit stays affine and drops strictly below its
starting value within at most 20 halvings, and partitions the 12271 surviving classes
across H1..H4 via Nat.testBit.
-/

namespace OMA.R_oeis_a006370_R1_H4_R1_H2_R1

open OMA.S_oeis_a006370

def H1 : Prop := ∀ n : ℕ, n % 32 = 31 →
  n % 8192 ∈ ([31, 63, 127, 159, 223, 319, 415, 447, 479, 511, 639, 671, 703, 767, 831, 895, 927, 959, 991, 1023, 1055, 1151, 1183, 1279, 1343, 1407, 1439, 1471, 1503, 1535, 1663, 1695, 1791, 1919, 1951, 2047, 2111, 2175, 2207] : List ℕ) →
  (0xfdfcfffd7ffffffddffffffdfffffffdbb7b7b6bbb1bbbebab63fbebbb7bfbeadf5ddbdfdf55dbdbdb5dd8dddf5d5b1fffffffffffffffefffffffffffffffff17140317171413131314101417141317777d756c7f7d776f7f7d576f6f6d7763f7f7d576f6f6d7763777d756c7f7d776b7bfbeabb7b7b6bbb1bbbebab63fbebbfffefffffffefefe7ffebffffffeefffdaeec6eefaead8fefaeedefefaaededeaeedefefaaedededaeec6eefaead8fefffffffffffbffffffffffffffffffffff6d7763777d756c7f7d776f7f7d576f6bdbdb5dd8dddf5d5b1fdf5ddbdfdf55d8a018b8b8a0989898a080a0b8a098b8b5b1fdf5ddbdfdf55dbdbdb5dd8dddf5d40505c504c5c5c500c5c5c504c4c4c502e28262e2e28062e2e28262626282028ffffffddffffffdfffffffdfdfcfffd7f6f6d7763777d756c7f7d776f7f7d576bebab63fbebbb7bfbeabb7b7b6bbb1bbfffbfffffffbfbf9fffafffffffbbfff3131314101417141317171403171714100c5c5c504c4c4c5040505c504c5c5c52e28262e2e28062e2e28262626282028faead8fefaeedefefaaedededaeec6ee7f7f3fff5fffffff77ffffff7fffffff41313131410141714131717140317171d7ffffffddffffffdfffffffdfdfcfffeffffffefffffffefefe7ffebffffffe9898a080a0b8a098b8b8a018b8b8a0987bfbeabb7b7b6bbb1bbbebab63fbebbb282e28262e2e28062e2e282626262820efaaedededaeec6eefaead8fefaeedef5d5b1fdf5ddbdfdf55dbdbdb5dd8dddfb1bbbebab63fbebbb7bfbeabb7b7b6bb62e2e282626262820282e28262e2e280141317171403171714131313141014176d7763777d756c7f7d776f7f7d576f6f : ℕ).testBit (([31, 63, 127, 159, 223, 319, 415, 447, 479, 511, 639, 671, 703, 767, 831, 895, 927, 959, 991, 1023, 1055, 1151, 1183, 1279, 1343, 1407, 1439, 1471, 1503, 1535, 1663, 1695, 1791, 1919, 1951, 2047, 2111, 2175, 2207] : List ℕ).idxOf (n % 8192) * 128 + n / 8192 % 128) = true →
  ∃ k : ℕ, collatzStep^[k] n < n

def H2 : Prop := ∀ n : ℕ, n % 32 = 31 →
  n % 8192 ∈ ([2303, 2367, 2463, 2495, 2527, 2559, 2687, 2719, 2751, 2815, 2847, 2879, 2943, 3007, 3071, 3103, 3199, 3231, 3263, 3327, 3391, 3487, 3519, 3583, 3615, 3711, 3743, 3775, 3839, 3871, 3999, 4031, 4095, 4127, 4255, 4287, 4319, 4351, 4415] : List ℕ) →
  (0xfbf9fffafffffffbbffffffbfffffffbc4c5040505c504c5c5c500c5c5c504c45c500c5c5c504c4c4c5040505c504c5c062e2e282626262820282e28262e2e28ffeeffffffefffffffefefe7ffebffff41714131717140317171413131314101fffffffffffffffffffffffffffffeff28062e2e282626262820282e28262e2edfdf55dbdbdb5dd8dddf5d5b1fdf5ddbc4c5040505c504c5c5c500c5c5c504c4ffffffbfffffffbfbf9fffafffffffbbc4c4c5040505c504c5c5c500c5c5c50462820282e28262e2e28062e2e2826262ffffffffffffffffffffffffffefffffc4c4c5040505c504c5c5c500c5c5c504abb7b7b6bbb1bbbebab63fbebbb7bfbe76f6f6d7763777d756c7f7d776f7f7d54c5c5c500c5c5c504c4c4c5040505c50efaaedededaeec6eefaead8fefaeedef3777d756c7f7d776f7f7d576f6f6d77603171714131313141014171413171714fdfcfffd7ffffffddffffffdfffffffd7ffebffffffeeffffffefffffffefefeeefaead8fefaeedefefaaedededaeec6ffffffbfbf9fffafffffffbbffffffbf5ddbdfdf55dbdbdb5dd8dddf5d5b1fdfddffffffdfffffffdfdfcfffd7ffffff3fbebbb7bfbeabb7b7b6bbb1bbbebab66262820282e28262e2e28062e2e282628b8b8a0989898a080a0b8a098b8b8a017b7b6bbb1bbbebab63fbebbb7bfbeabb2e2e28062e2e282626262820282e2826c6eefaead8fefaeedefefaaedededaeeffffffffffffffffffffffffffffffeffffffbfbf9fffafffffffbbffffffbfffefaeedefefaaedededaeec6eefaead8c504c4c4c5040505c504c5c5c500c5c580a0b8a098b8b8a018b8b8a0989898a0262e2e28062e2e282626262820282e28 : ℕ).testBit (([2303, 2367, 2463, 2495, 2527, 2559, 2687, 2719, 2751, 2815, 2847, 2879, 2943, 3007, 3071, 3103, 3199, 3231, 3263, 3327, 3391, 3487, 3519, 3583, 3615, 3711, 3743, 3775, 3839, 3871, 3999, 4031, 4095, 4127, 4255, 4287, 4319, 4351, 4415] : List ℕ).idxOf (n % 8192) * 128 + n / 8192 % 128) = true →
  ∃ k : ℕ, collatzStep^[k] n < n

def H3 : Prop := ∀ n : ℕ, n % 32 = 31 →
  n % 8192 ∈ ([4511, 4543, 4575, 4607, 4639, 4735, 4767, 4799, 4863, 4895, 4991, 5055, 5087, 5119, 5151, 5247, 5279, 5311, 5343, 5375, 5503, 5535, 5567, 5599, 5631, 5663, 5759, 5791, 5823, 5887, 6015, 6079, 6111, 6143, 6175, 6207, 6271, 6303] : List ℕ) →
  (0xfeffffffffffffffffffffffffffffff8a080a0b8a098b8b8a018b8b8a0989895c5c504c4c4c5040505c504c5c5c500c282626262820282e28262e2e28062e2effffefffffffefefe7ffebffffffeeff717140317171413131314101417141310505c504c5c5c500c5c5c504c4c4c50431717140317171413131314101417141fdfdfcfffd7ffffffddffffffdffffffb8a018b8b8a0989898a080a0b8a098b8ffefefe7ffebffffffeeffffffefffffd5b1fdf5ddbdfdf55dbdbdb5dd8dddf5b8a018b8b8a0989898a080a0b8a098b882e28262e2e28062e2e28262626282022e282626262820282e28262e2e28062ebfffffffbfbf9fffafffffffbbffffff7ffffffddffffffdfffffffdfdfcfffd040505c504c5c5c500c5c5c504c4c4c5500c5c5c504c4c4c5040505c504c5c5cb8a018b8b8a0989898a080a0b8a098b882e28262e2e28062e2e2826262628202ededaeec6eefaead8fefaeedefefaaedd7763777d756c7f7d776f7f7d576f6f6b6bbb1bbbebab63fbebbb7bfbeabb7b7fd7ffffffddffffffdfffffffdfdfcffb8b8a018b8b8a0989898a080a0b8a09856c7f7d776f7f7d576f6f6d7763777d7d8fefaeedefefaaedededaeec6eefaea500c5c5c504c4c4c5040505c504c5c5cffffffbfffffffbfbf9fffafffffffbbfefaaedededaeec6eefaead8fefaeedeb7bfbeabb7b7b6bbb1bbbebab63fbebbb7b6bbb1bbbebab63fbebbb7bfbeabb789898a080a0b8a098b8b8a018b8b8a09ddf5d5b1fdf5ddbdfdf55dbdbdb5dd8ddf55dbdbdb5dd8dddf5d5b1fdf5ddbdf0989898a080a0b8a098b8b8a018b8b8af6d7763777d756c7f7d776f7f7d576f6 : ℕ).testBit (([4511, 4543, 4575, 4607, 4639, 4735, 4767, 4799, 4863, 4895, 4991, 5055, 5087, 5119, 5151, 5247, 5279, 5311, 5343, 5375, 5503, 5535, 5567, 5599, 5631, 5663, 5759, 5791, 5823, 5887, 6015, 6079, 6111, 6143, 6175, 6207, 6271, 6303] : List ℕ).idxOf (n % 8192) * 128 + n / 8192 % 128) = true →
  ∃ k : ℕ, collatzStep^[k] n < n

def H4 : Prop := ∀ n : ℕ, n % 32 = 31 →
  n % 8192 ∈ ([6367, 6399, 6463, 6527, 6591, 6623, 6655, 6783, 6847, 6911, 6943, 6975, 7039, 7103, 7135, 7167, 7199, 7231, 7295, 7327, 7359, 7423, 7487, 7551, 7583, 7615, 7647, 7679, 7711, 7807, 7839, 7871, 7935, 7999, 8063, 8095, 8127, 8191] : List ℕ) →
  (0xffffffffffffffffffffffffffffffff56c7f7d776f7f7d576f6f6d7763777d74c4c4c5040505c504c5c5c500c5c5c50262820282e28262e2e28062e2e28262631717141313131410141714131717140ffffffffffffffffdffffffffffffffffefaaedededaeec6eefaead8fefaeede576f6f6d7763777d756c7f7d776f7f7debffffffeeffffffefffffffefefe7fffefaaedededaeec6eefaead8fefaeedee7ffebffffffeeffffffefffffffefef04c5c5c500c5c5c504c4c4c5040505c5fffd7ffffffddffffffdfffffffdfdfc6eefaead8fefaeedefefaaedededaeecb8b8a0989898a080a0b8a098b8b8a01826262820282e28262e2e28062e2e2826fddffffffdfffffffdfdfcfffd7fffff63fbebbb7bfbeabb7b7b6bbb1bbbebabfbeabb7b7b6bbb1bbbebab63fbebbb7b5dbdbdb5dd8dddf5d5b1fdf5ddbdfdf5b8b8a0989898a080a0b8a098b8b8a01862e2e28062e2e282626262820282e282ffffffffdfffffffffffffffffffffff141014171413171714031717141313135c504c4c4c5040505c504c5c5c500c5cbbbebab63fbebbb7bfbeabb7b7b6bbb118b8b8a0989898a080a0b8a098b8b8a07d576f6f6d7763777d756c7f7d776f7ffdf5ddbdfdf55dbdbdb5dd8dddf5d5b1080a0b8a098b8b8a018b8b8a0989898a8262e2e28062e2e282626262820282e2e7ffebffffffeeffffffefffffffefefd776f7f7d576f6f6d7763777d756c7f7bfffffffbfbf9fffafffffffbbffffff080a0b8a098b8b8a018b8b8a0989898adbdb5dd8dddf5d5b1fdf5ddbdfdf55db3777d756c7f7d776f7f7d576f6f6d776080a0b8a098b8b8a018b8b8a0989898a : ℕ).testBit (([6367, 6399, 6463, 6527, 6591, 6623, 6655, 6783, 6847, 6911, 6943, 6975, 7039, 7103, 7135, 7167, 7199, 7231, 7295, 7327, 7359, 7423, 7487, 7551, 7583, 7615, 7647, 7679, 7711, 7807, 7839, 7871, 7935, 7999, 8063, 8095, 8127, 8191] : List ℕ).idxOf (n % 8192) * 128 + n / 8192 % 128) = true →
  ∃ k : ℕ, collatzStep^[k] n < n

section Helpers

private def M1 : ℕ := 0xfdfcfffd7ffffffddffffffdfffffffdbb7b7b6bbb1bbbebab63fbebbb7bfbeadf5ddbdfdf55dbdbdb5dd8dddf5d5b1fffffffffffffffefffffffffffffffff17140317171413131314101417141317777d756c7f7d776f7f7d576f6f6d7763f7f7d576f6f6d7763777d756c7f7d776b7bfbeabb7b7b6bbb1bbbebab63fbebbfffefffffffefefe7ffebffffffeefffdaeec6eefaead8fefaeedefefaaededeaeedefefaaedededaeec6eefaead8fefffffffffffbffffffffffffffffffffff6d7763777d756c7f7d776f7f7d576f6bdbdb5dd8dddf5d5b1fdf5ddbdfdf55d8a018b8b8a0989898a080a0b8a098b8b5b1fdf5ddbdfdf55dbdbdb5dd8dddf5d40505c504c5c5c500c5c5c504c4c4c502e28262e2e28062e2e28262626282028ffffffddffffffdfffffffdfdfcfffd7f6f6d7763777d756c7f7d776f7f7d576bebab63fbebbb7bfbeabb7b7b6bbb1bbfffbfffffffbfbf9fffafffffffbbfff3131314101417141317171403171714100c5c5c504c4c4c5040505c504c5c5c52e28262e2e28062e2e28262626282028faead8fefaeedefefaaedededaeec6ee7f7f3fff5fffffff77ffffff7fffffff41313131410141714131717140317171d7ffffffddffffffdfffffffdfdfcfffeffffffefffffffefefe7ffebffffffe9898a080a0b8a098b8b8a018b8b8a0987bfbeabb7b7b6bbb1bbbebab63fbebbb282e28262e2e28062e2e282626262820efaaedededaeec6eefaead8fefaeedef5d5b1fdf5ddbdfdf55dbdbdb5dd8dddfb1bbbebab63fbebbb7bfbeabb7b7b6bb62e2e282626262820282e28262e2e280141317171403171714131313141014176d7763777d756c7f7d776f7f7d576f6f
private def M2 : ℕ := 0xfbf9fffafffffffbbffffffbfffffffbc4c5040505c504c5c5c500c5c5c504c45c500c5c5c504c4c4c5040505c504c5c062e2e282626262820282e28262e2e28ffeeffffffefffffffefefe7ffebffff41714131717140317171413131314101fffffffffffffffffffffffffffffeff28062e2e282626262820282e28262e2edfdf55dbdbdb5dd8dddf5d5b1fdf5ddbc4c5040505c504c5c5c500c5c5c504c4ffffffbfffffffbfbf9fffafffffffbbc4c4c5040505c504c5c5c500c5c5c50462820282e28262e2e28062e2e2826262ffffffffffffffffffffffffffefffffc4c4c5040505c504c5c5c500c5c5c504abb7b7b6bbb1bbbebab63fbebbb7bfbe76f6f6d7763777d756c7f7d776f7f7d54c5c5c500c5c5c504c4c4c5040505c50efaaedededaeec6eefaead8fefaeedef3777d756c7f7d776f7f7d576f6f6d77603171714131313141014171413171714fdfcfffd7ffffffddffffffdfffffffd7ffebffffffeeffffffefffffffefefeeefaead8fefaeedefefaaedededaeec6ffffffbfbf9fffafffffffbbffffffbf5ddbdfdf55dbdbdb5dd8dddf5d5b1fdfddffffffdfffffffdfdfcfffd7ffffff3fbebbb7bfbeabb7b7b6bbb1bbbebab66262820282e28262e2e28062e2e282628b8b8a0989898a080a0b8a098b8b8a017b7b6bbb1bbbebab63fbebbb7bfbeabb2e2e28062e2e282626262820282e2826c6eefaead8fefaeedefefaaedededaeeffffffffffffffffffffffffffffffeffffffbfbf9fffafffffffbbffffffbfffefaeedefefaaedededaeec6eefaead8c504c4c4c5040505c504c5c5c500c5c580a0b8a098b8b8a018b8b8a0989898a0262e2e28062e2e282626262820282e28
private def M3 : ℕ := 0xfeffffffffffffffffffffffffffffff8a080a0b8a098b8b8a018b8b8a0989895c5c504c4c4c5040505c504c5c5c500c282626262820282e28262e2e28062e2effffefffffffefefe7ffebffffffeeff717140317171413131314101417141310505c504c5c5c500c5c5c504c4c4c50431717140317171413131314101417141fdfdfcfffd7ffffffddffffffdffffffb8a018b8b8a0989898a080a0b8a098b8ffefefe7ffebffffffeeffffffefffffd5b1fdf5ddbdfdf55dbdbdb5dd8dddf5b8a018b8b8a0989898a080a0b8a098b882e28262e2e28062e2e28262626282022e282626262820282e28262e2e28062ebfffffffbfbf9fffafffffffbbffffff7ffffffddffffffdfffffffdfdfcfffd040505c504c5c5c500c5c5c504c4c4c5500c5c5c504c4c4c5040505c504c5c5cb8a018b8b8a0989898a080a0b8a098b882e28262e2e28062e2e2826262628202ededaeec6eefaead8fefaeedefefaaedd7763777d756c7f7d776f7f7d576f6f6b6bbb1bbbebab63fbebbb7bfbeabb7b7fd7ffffffddffffffdfffffffdfdfcffb8b8a018b8b8a0989898a080a0b8a09856c7f7d776f7f7d576f6f6d7763777d7d8fefaeedefefaaedededaeec6eefaea500c5c5c504c4c4c5040505c504c5c5cffffffbfffffffbfbf9fffafffffffbbfefaaedededaeec6eefaead8fefaeedeb7bfbeabb7b7b6bbb1bbbebab63fbebbb7b6bbb1bbbebab63fbebbb7bfbeabb789898a080a0b8a098b8b8a018b8b8a09ddf5d5b1fdf5ddbdfdf55dbdbdb5dd8ddf55dbdbdb5dd8dddf5d5b1fdf5ddbdf0989898a080a0b8a098b8b8a018b8b8af6d7763777d756c7f7d776f7f7d576f6
private def M4 : ℕ := 0xffffffffffffffffffffffffffffffff56c7f7d776f7f7d576f6f6d7763777d74c4c4c5040505c504c5c5c500c5c5c50262820282e28262e2e28062e2e28262631717141313131410141714131717140ffffffffffffffffdffffffffffffffffefaaedededaeec6eefaead8fefaeede576f6f6d7763777d756c7f7d776f7f7debffffffeeffffffefffffffefefe7fffefaaedededaeec6eefaead8fefaeedee7ffebffffffeeffffffefffffffefef04c5c5c500c5c5c504c4c4c5040505c5fffd7ffffffddffffffdfffffffdfdfc6eefaead8fefaeedefefaaedededaeecb8b8a0989898a080a0b8a098b8b8a01826262820282e28262e2e28062e2e2826fddffffffdfffffffdfdfcfffd7fffff63fbebbb7bfbeabb7b7b6bbb1bbbebabfbeabb7b7b6bbb1bbbebab63fbebbb7b5dbdbdb5dd8dddf5d5b1fdf5ddbdfdf5b8b8a0989898a080a0b8a098b8b8a01862e2e28062e2e282626262820282e282ffffffffdfffffffffffffffffffffff141014171413171714031717141313135c504c4c4c5040505c504c5c5c500c5cbbbebab63fbebbb7bfbeabb7b7b6bbb118b8b8a0989898a080a0b8a098b8b8a07d576f6f6d7763777d756c7f7d776f7ffdf5ddbdfdf55dbdbdb5dd8dddf5d5b1080a0b8a098b8b8a018b8b8a0989898a8262e2e28062e2e282626262820282e2e7ffebffffffeeffffffefffffffefefd776f7f7d576f6f6d7763777d756c7f7bfffffffbfbf9fffafffffffbbffffff080a0b8a098b8b8a018b8b8a0989898adbdb5dd8dddf5d5b1fdf5ddbdfdf55db3777d756c7f7d776f7f7d576f6f6d776080a0b8a098b8b8a018b8b8a0989898a

private def G1 : List ℕ := [31, 63, 127, 159, 223, 319, 415, 447, 479, 511, 639, 671, 703, 767, 831, 895, 927, 959, 991, 1023, 1055, 1151, 1183, 1279, 1343, 1407, 1439, 1471, 1503, 1535, 1663, 1695, 1791, 1919, 1951, 2047, 2111, 2175, 2207]
private def G2 : List ℕ := [2303, 2367, 2463, 2495, 2527, 2559, 2687, 2719, 2751, 2815, 2847, 2879, 2943, 3007, 3071, 3103, 3199, 3231, 3263, 3327, 3391, 3487, 3519, 3583, 3615, 3711, 3743, 3775, 3839, 3871, 3999, 4031, 4095, 4127, 4255, 4287, 4319, 4351, 4415]
private def G3 : List ℕ := [4511, 4543, 4575, 4607, 4639, 4735, 4767, 4799, 4863, 4895, 4991, 5055, 5087, 5119, 5151, 5247, 5279, 5311, 5343, 5375, 5503, 5535, 5567, 5599, 5631, 5663, 5759, 5791, 5823, 5887, 6015, 6079, 6111, 6143, 6175, 6207, 6271, 6303]
private def G4 : List ℕ := [6367, 6399, 6463, 6527, 6591, 6623, 6655, 6783, 6847, 6911, 6943, 6975, 7039, 7103, 7135, 7167, 7199, 7231, 7295, 7327, 7359, 7423, 7487, 7551, 7583, 7615, 7647, 7679, 7711, 7807, 7839, 7871, 7935, 7999, 8063, 8095, 8127, 8191]

private lemma s13_cover :
    ∀ t < 256, (31 + 32 * t) ∈ ([95, 191, 255, 287, 351, 383, 543, 575, 607, 735, 799, 863, 1087, 1119, 1215, 1247, 1311, 1375, 1567, 1599, 1631, 1727, 1759, 1823, 1855, 1887, 1983, 2015, 2079, 2143, 2239, 2271, 2335, 2399, 2431, 2591, 2623, 2655, 2783, 2911, 2975, 3039, 3135, 3167, 3295, 3359, 3423, 3455, 3551, 3647, 3679, 3807, 3903, 3935, 3967, 4063, 4159, 4191, 4223, 4383, 4447, 4479, 4671, 4703, 4831, 4927, 4959, 5023, 5183, 5215, 5407, 5439, 5471, 5695, 5727, 5855, 5919, 5951, 5983, 6047, 6239, 6335, 6431, 6495, 6559, 6687, 6719, 6751, 6815, 6879, 7007, 7071, 7263, 7391, 7455, 7519, 7743, 7775, 7903, 7967, 8031, 8159] : List ℕ) ∨
      (31 + 32 * t) ∈ G1 ++ G2 ++ G3 ++ G4 := by
  decide +kernel

private def dropsAux (b : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | rem + 1, k, v, d =>
    if v < b ∧ d ≤ 1048576 then true
    else if d % 2 = 0 then
      if v % 2 = 0 then dropsAux b rem (k + 1) (v / 2) (d / 2)
      else dropsAux b rem (k + 1) (3 * v + 1) (3 * d)
    else false

private def checkClass (mask b0 idx : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | count + 1, t =>
    (mask.testBit (idx * 128 + t) || dropsAux (b0 + 8192 * t) 40 0 (b0 + 8192 * t) 1048576) &&
    checkClass mask b0 idx count (t + 1)

private def checkGroups (mask : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | idx, b0 :: bs => checkClass mask b0 idx 128 0 && checkGroups mask (idx + 1) bs

private lemma dropsAux_sound (b q : ℕ) : ∀ rem k v d : ℕ,
    v = collatzStep^[k] b →
    d * q + v = collatzStep^[k] (1048576 * q + b) →
    dropsAux b rem k v d = true →
    ∃ k' : ℕ, collatzStep^[k'] (1048576 * q + b) < 1048576 * q + b
  | 0, _, _, _, _, _, h => by cases h
  | rem + 1, k, v, d, hv, hd, h => by
    change (if v < b ∧ d ≤ 1048576 then true
      else if d % 2 = 0 then
        if v % 2 = 0 then dropsAux b rem (k + 1) (v / 2) (d / 2)
        else dropsAux b rem (k + 1) (3 * v + 1) (3 * d)
      else false) = true at h
    split_ifs at h with hcond hd2 hv2
    · exact ⟨k, by rw [← hd]; have := Nat.mul_le_mul_right q hcond.2; omega⟩
    · obtain ⟨d', rfl⟩ : ∃ d', d = 2 * d' := ⟨d / 2, by omega⟩
      have hv' : v / 2 = collatzStep^[k + 1] b := by
        rw [Function.iterate_succ_apply', ← hv]
        unfold collatzStep
        rw [if_pos (Nat.even_iff.mpr hv2)]
      have hd' : (2 * d' / 2) * q + (v / 2) = collatzStep^[k + 1] (1048576 * q + b) := by
        rw [Function.iterate_succ_apply', ← hd]
        unfold collatzStep
        have hmod : (2 * d' * q + v) % 2 = 0 := by rw [Nat.mul_assoc]; omega
        rw [if_pos (Nat.even_iff.mpr hmod), show 2 * d' / 2 = d' by omega, Nat.mul_assoc]
        omega
      exact dropsAux_sound b q rem (k + 1) (v / 2) (2 * d' / 2) hv' hd' h
    · obtain ⟨d', rfl⟩ : ∃ d', d = 2 * d' := ⟨d / 2, by omega⟩
      have hv' : 3 * v + 1 = collatzStep^[k + 1] b := by
        rw [Function.iterate_succ_apply', ← hv]
        unfold collatzStep
        rw [if_neg (by rw [Nat.even_iff]; exact hv2)]
      have hd' : (3 * (2 * d')) * q + (3 * v + 1) = collatzStep^[k + 1] (1048576 * q + b) := by
        rw [Function.iterate_succ_apply', ← hd]
        unfold collatzStep
        have hmod : (2 * d' * q + v) % 2 ≠ 0 := by rw [Nat.mul_assoc]; omega
        rw [if_neg (by rw [Nat.even_iff]; exact hmod)]
        ring
      exact dropsAux_sound b q rem (k + 1) (3 * v + 1) (3 * (2 * d')) hv' hd' h

private lemma checkClass_sound (mask b0 idx : ℕ) : ∀ count t : ℕ,
    checkClass mask b0 idx count t = true →
    ∀ t' : ℕ, t ≤ t' → t' < t + count →
      mask.testBit (idx * 128 + t') = true ∨
        dropsAux (b0 + 8192 * t') 40 0 (b0 + 8192 * t') 1048576 = true
  | 0, _, _, _, ht1, ht2 => by omega
  | count + 1, t, hchk, t', ht1, ht2 => by
    change ((mask.testBit (idx * 128 + t) ||
      dropsAux (b0 + 8192 * t) 40 0 (b0 + 8192 * t) 1048576) &&
      checkClass mask b0 idx count (t + 1)) = true at hchk
    rcases Bool.and_eq_true_iff.mp hchk with ⟨hhead, htail⟩
    rcases eq_or_lt_of_le ht1 with rfl | hgt
    · exact Bool.or_eq_true_iff.mp hhead
    · exact checkClass_sound mask b0 idx count (t + 1) htail t' (by omega) (by omega)

private lemma checkGroups_sound (mask : ℕ) : ∀ (idx : ℕ) (gs : List ℕ),
    checkGroups mask idx gs = true →
    ∀ x ∈ gs, ∀ t < 128,
      mask.testBit ((idx + gs.idxOf x) * 128 + t) = true ∨
        dropsAux (x + 8192 * t) 40 0 (x + 8192 * t) 1048576 = true
  | _, [], _, _, hx, _, _ => by cases hx
  | idx, b0 :: bs, hchk, x, hx, t, ht => by
    change (checkClass mask b0 idx 128 0 && checkGroups mask (idx + 1) bs) = true at hchk
    rcases Bool.and_eq_true_iff.mp hchk with ⟨hhead, htail⟩
    by_cases heq : b0 = x
    · subst heq
      rw [List.idxOf_cons_self, Nat.add_zero]
      exact checkClass_sound mask b0 idx 128 0 hhead t (Nat.zero_le _) ht
    · have hx' : x ∈ bs := (List.mem_cons.mp hx).resolve_left (Ne.symm heq)
      rw [List.idxOf_cons_ne _ heq, show idx + (bs.idxOf x + 1) = (idx + 1) + bs.idxOf x by omega]
      exact checkGroups_sound mask (idx + 1) bs htail x hx' t ht

private lemma groups_ok :
    checkGroups M1 0 G1 = true ∧ checkGroups M2 0 G2 = true ∧
    checkGroups M3 0 G3 = true ∧ checkGroups M4 0 G4 = true := by
  decide +kernel

private lemma solve_group {n mask : ℕ} {gs : List ℕ}
    (h32 : n % 32 = 31)
    (hmem : n % 8192 ∈ gs)
    (hchk : checkGroups mask 0 gs = true)
    (hh : ∀ n' : ℕ, n' % 32 = 31 → n' % 8192 ∈ gs →
      mask.testBit (gs.idxOf (n' % 8192) * 128 + n' / 8192 % 128) = true →
      ∃ k : ℕ, collatzStep^[k] n' < n') :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  have ht : n / 8192 % 128 < 128 := Nat.mod_lt _ (by norm_num)
  have hres := checkGroups_sound mask 0 gs hchk (n % 8192) hmem (n / 8192 % 128) ht
  rw [Nat.zero_add] at hres
  rcases hres with hbit | hdrop
  · exact hh n h32 hmem hbit
  · let b := n % 8192 + 8192 * (n / 8192 % 128)
    let q := n / 1048576
    have hb_eq : b = n % 1048576 := by
      have h1 : n % 1048576 % 8192 = n % 8192 := Nat.mod_mod_of_dvd n (by norm_num)
      have h2 : n % 1048576 / 8192 = n / 8192 % 128 := by
        rw [show (1048576 : ℕ) = 8192 * 128 by norm_num]
        exact Nat.mod_mul_right_div_self n 8192 128
      dsimp [b]
      rw [← h1, ← h2, add_comm]
      exact Nat.div_add_mod (n % 1048576) 8192
    have hnq : n = 1048576 * q + b := by
      dsimp [q]
      rw [hb_eq]
      exact (Nat.div_add_mod n 1048576).symm
    rw [hnq]
    exact dropsAux_sound b q 40 0 b 1048576 rfl rfl hdrop

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a006370_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 n h32 h13
  have h8192_eq : n % 8192 = 31 + 32 * (n / 32 % 256) := by
    have ha : n % 8192 % 32 = 31 := by rw [Nat.mod_mod_of_dvd n (by norm_num), h32]
    have hb : n % 8192 / 32 = n / 32 % 256 := by
      rw [show (8192 : ℕ) = 32 * 256 by norm_num]
      exact Nat.mod_mul_right_div_self n 32 256
    rw [← ha, ← hb, add_comm]
    exact (Nat.div_add_mod (n % 8192) 32).symm
  have hmem := (s13_cover (n / 32 % 256) (Nat.mod_lt _ (by norm_num))).resolve_left
    (by rw [← h8192_eq]; exact h13)
  rw [← h8192_eq] at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with ((m1 | m2) | m3) | m4
  · exact solve_group h32 m1 groups_ok.1 h1
  · exact solve_group h32 m2 groups_ok.2.1 h2
  · exact solve_group h32 m3 groups_ok.2.2.1 h3
  · exact solve_group h32 m4 groups_ok.2.2.2 h4

end OMA.R_oeis_a006370_R1_H4_R1_H2_R1
