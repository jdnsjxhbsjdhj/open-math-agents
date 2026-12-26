import OMAReductions.R_oeis_a397155_R2_H2_R1_H2_R1

-- Credit: @vavo

set_option maxHeartbeats 2400000 in
private theorem block76 (i : ℕ) (lo : 76 ≤ i) (hi : i ≤ 90) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ (i+i)^3 = p*q + r := by
  interval_cases i
  · exact ⟨1867, 1867, 26119, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨1889, 1933, 827, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨1913, 1979, 10589, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨1973, 1997, 4231, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨2017, 2027, 7541, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨2053, 2063, 16189, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨2069, 2129, 6043, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨2137, 2129, 24623, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨2137, 2213, 12451, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨2213, 2207, 28909, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨2203, 2309, 1721, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨2293, 2281, 37691, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨2333, 2333, 8887, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨2357, 2383, 23021, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨2411, 2411, 19079, by norm_num, by norm_num, by norm_num, by decide⟩

set_option maxHeartbeats 2400000 in
private theorem block91 (i : ℕ) (lo : 91 ≤ i) (hi : i ≤ 105) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ (i+i)^3 = p*q + r := by
  interval_cases i
  · exact ⟨2437, 2473, 1867, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨2477, 2503, 29573, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨2531, 2539, 8647, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨2539, 2617, 109, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨2617, 2609, 31247, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨2659, 2659, 7607, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨2693, 2711, 661, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨2731, 2753, 11093, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨2767, 2803, 6491, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨2803, 2851, 8647, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨2843, 2887, 34667, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨2909, 2917, 4111, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨2903, 3011, 883, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨2971, 3023, 17579, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨3037, 3049, 1187, by norm_num, by norm_num, by norm_num, by decide⟩

set_option maxHeartbeats 2400000 in
private theorem block106 (i : ℕ) (lo : 106 ≤ i) (hi : i ≤ 120) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ (i+i)^3 = p*q + r := by
  interval_cases i
  · exact ⟨3001, 3169, 17959, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨3121, 3137, 9767, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨3167, 3181, 3469, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨3209, 3221, 24043, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨3217, 3299, 35117, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨3307, 3307, 4799, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨3323, 3371, 37591, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨3271, 3527, 6359, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨3407, 3469, 33469, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨3457, 3517, 8731, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨3533, 3529, 19211, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨3571, 3581, 25153, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨3623, 3623, 18127, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨3547, 3797, 13313, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨3709, 3727, 557, by norm_num, by norm_num, by norm_num, by decide⟩

set_option maxHeartbeats 2400000 in
private theorem block121 (i : ℕ) (lo : 121 ≤ i) (hi : i ≤ 135) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ (i+i)^3 = p*q + r := by
  interval_cases i
  · exact ⟨3761, 3767, 4801, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨3797, 3823, 10853, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨3853, 3863, 2797, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨3803, 4001, 37189, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨3889, 4013, 18443, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨3947, 4051, 13711, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨4001, 4091, 18973, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨4079, 4111, 8447, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨4127, 4159, 9319, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨4159, 4219, 29179, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨4219, 4259, 16007, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨4229, 4349, 7823, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨4337, 4337, 11527, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨4259, 4519, 2411, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨4373, 4493, 35111, by norm_num, by norm_num, by norm_num, by decide⟩

set_option maxHeartbeats 2400000 in
private theorem block136 (i : ℕ) (lo : 136 ≤ i) (hi : i ≤ 150) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ (i+i)^3 = p*q + r := by
  interval_cases i
  · exact ⟨4451, 4517, 18481, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨4451, 4621, 2753, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨4561, 4603, 30293, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨4603, 4663, 21163, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨4663, 4703, 21911, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨4673, 4799, 41, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨4759, 4813, 1237, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨4673, 4999, 33329, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨4783, 4993, 6353, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨4937, 4937, 15031, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨4973, 4999, 37061, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨5039, 5039, 20663, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨5081, 5099, 26317, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨5023, 5261, 37589, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨5153, 5233, 34351, by norm_num, by norm_num, by norm_num, by decide⟩

set_option maxHeartbeats 2400000 in
private theorem block151 (i : ℕ) (lo : 151 ≤ i) (hi : i ≤ 165) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ (i+i)^3 = p*q + r := by
  interval_cases i
  · exact ⟨5167, 5323, 39667, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨5209, 5387, 33581, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨5309, 5393, 21179, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨5393, 5417, 4231, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨5443, 5471, 12347, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨5503, 5519, 271, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨5557, 5569, 12211, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨5573, 5659, 16889, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨5651, 5689, 8893, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨5653, 5791, 31477, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨5749, 5801, 36299, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨5813, 5849, 11987, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨5741, 6029, 33487, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨5791, 6089, 26153, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨5981, 6007, 9133, by norm_num, by norm_num, by norm_num, by decide⟩

set_option maxHeartbeats 2400000 in
private theorem block166 (i : ℕ) (lo : 166 ≤ i) (hi : i ≤ 180) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ (i+i)^3 = p*q + r := by
  interval_cases i
  · exact ⟨5927, 6173, 6997, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨6073, 6131, 26141, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨6151, 6163, 24443, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨6211, 6211, 37951, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨6211, 6323, 31847, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨6229, 6421, 5279, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨6361, 6397, 16267, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨6389, 6481, 14627, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨6449, 6529, 38671, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨6323, 6779, 11383, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨6553, 6653, 17099, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨6659, 6659, 19583, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨6301, 7159, 9157, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨6599, 6949, 26261, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨6829, 6829, 20759, by norm_num, by norm_num, by norm_num, by decide⟩

set_option maxHeartbeats 2400000 in
private theorem block181 (i : ℕ) (lo : 181 ≤ i) (hi : i ≤ 195) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ (i+i)^3 = p*q + r := by
  interval_cases i
  · exact ⟨6857, 6917, 8059, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨6863, 7027, 2243, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨6991, 7013, 13, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨6911, 7211, 811, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨7019, 7213, 24953, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨7103, 7247, 3407, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨7219, 7243, 26407, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨6863, 7741, 30893, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨7349, 7349, 2351, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨7393, 7417, 38119, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨7247, 7687, 35279, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨7517, 7529, 27611, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨7583, 7583, 10567, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨7541, 7741, 36191, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨7643, 7759, 16963, by norm_num, by norm_num, by norm_num, by decide⟩

set_option maxHeartbeats 2400000 in
private theorem block196 (i : ℕ) (lo : 196 ≤ i) (hi : i ≤ 210) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ (i+i)^3 = p*q + r := by
  interval_cases i
  · exact ⟨7727, 7793, 19777, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨7723, 7919, 4547, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨7873, 7883, 36277, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨7841, 8039, 10993, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨7823, 8179, 15683, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨8059, 8059, 17327, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨7951, 8293, 1621, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨8093, 8269, 2399, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨8117, 8363, 34841, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨7949, 8669, 11119, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨8293, 8429, 32831, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨8117, 8741, 7247, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨8329, 8641, 20407, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨8353, 8741, 21059, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨8573, 8641, 8707, by norm_num, by norm_num, by norm_num, by decide⟩

set_option maxHeartbeats 2400000 in
private theorem block211 (i : ℕ) (lo : 211 ≤ i) (hi : i ≤ 225) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ (i+i)^3 = p*q + r := by
  interval_cases i
  · exact ⟨8623, 8713, 19249, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨8713, 8747, 12413, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨8779, 8803, 27239, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨8779, 8929, 15061, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨8863, 8969, 14753, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨8929, 9029, 1627, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨9041, 9041, 6823, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨9067, 9137, 36677, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨9127, 9203, 31891, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨9181, 9277, 11863, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨9241, 9341, 30707, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨9337, 9371, 31357, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨9397, 9439, 18253, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨9343, 9623, 7703, by norm_num, by norm_num, by norm_num, by decide⟩
  · exact ⟨9479, 9613, 3373, by norm_num, by norm_num, by norm_num, by decide⟩

theorem OMA.solution : OMA.R_oeis_a397155_R2_H2_R1_H2_R1.H1 := by
  intro n lo hi he _
  obtain ⟨i,rfl⟩ := he
  by_cases h90 : i ≤ 90
  · exact block76 i (by omega) h90
  by_cases h105 : i ≤ 105
  · exact block91 i (by omega) h105
  by_cases h120 : i ≤ 120
  · exact block106 i (by omega) h120
  by_cases h135 : i ≤ 135
  · exact block121 i (by omega) h135
  by_cases h150 : i ≤ 150
  · exact block136 i (by omega) h150
  by_cases h165 : i ≤ 165
  · exact block151 i (by omega) h165
  by_cases h180 : i ≤ 180
  · exact block166 i (by omega) h180
  by_cases h195 : i ≤ 195
  · exact block181 i (by omega) h195
  by_cases h210 : i ≤ 210
  · exact block196 i (by omega) h210
  exact block211 i (by omega) (by omega)
