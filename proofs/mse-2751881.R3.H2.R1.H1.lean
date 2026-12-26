import OMAReductions.R_mse_2751881_R3_H2_R1
import Mathlib

private def modPowAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, b, e, m, acc =>
    if e == 0 then acc
    else modPowAux fuel ((b * b) % m) (e / 2) m (if e % 2 == 1 then (acc * b) % m else acc)

private def modPow (b e m : ℕ) : ℕ :=
  modPowAux 80 (b % m) e m (1 % m)

private lemma modPowAux_spec (fuel b e m acc : ℕ) (he : e < 2 ^ fuel) :
    modPowAux fuel b e m acc % m = (acc * b ^ e) % m := by
  induction fuel generalizing b e acc with
  | zero =>
    have h0 : e = 0 := by omega
    subst h0
    simp [modPowAux]
  | succ fuel ih =>
    unfold modPowAux
    by_cases he0 : e == 0
    · simp only [he0, ↓reduceIte]
      have h0 : e = 0 := beq_iff_eq.mp he0
      subst h0
      simp
    · simp only [he0, Bool.false_eq_true, ↓reduceIte]
      have he_lt : e / 2 < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih ((b * b) % m) (e / 2) (if e % 2 == 1 then (acc * b) % m else acc) he_lt]
      by_cases hodd : e % 2 == 1
      · simp only [hodd, ↓reduceIte]
        have hodd' : e % 2 = 1 := beq_iff_eq.mp hodd
        have hed : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [hed]
        rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        have hexp : acc * b * (b * b) ^ (e / 2) = acc * b ^ (2 * (e / 2) + 1) := by
          rw [← sq, ← pow_mul, pow_succ]
          ring
        rw [hexp]
      · rw [if_neg hodd]
        have hodd_ne : e % 2 ≠ 1 := fun h1 => hodd (beq_iff_eq.mpr h1)
        have hodd' : e % 2 = 0 := by omega
        have hed : e = 2 * (e / 2) := by omega
        conv_rhs => rw [hed]
        rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        have hexp : acc * (b * b) ^ (e / 2) = acc * b ^ (2 * (e / 2)) := by
          rw [← sq, ← pow_mul]
        rw [hexp]

private lemma modPow_spec (b e m : ℕ) (he : e < 2 ^ 80) :
    modPow b e m % m = (b ^ e) % m := by
  unfold modPow
  rw [modPowAux_spec 80 (b % m) e m (1 % m) he]
  rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, one_mul]

private def prodPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: xs => p ^ e * prodPow xs

private def trialOdd : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, n, d =>
    if d * d > n then true
    else if n % d == 0 then false
    else trialOdd fuel n (d + 2)

private def isPrimeSmall (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else trialOdd 40 n 3

private lemma trialOdd_sound (fuel n d : ℕ) (hd_odd : d % 2 = 1) (hd3 : 3 ≤ d)
    (hprev : ∀ k : ℕ, 3 ≤ k → k < d → k % 2 = 1 → ¬ k ∣ n)
    (h : trialOdd fuel n d = true) :
    ∀ k : ℕ, 3 ≤ k → k * k ≤ n → k % 2 = 1 → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero => simp [trialOdd] at h
  | succ fuel ih =>
    unfold trialOdd at h
    by_cases hgt : d * d > n
    · intro k hk3 hk2 hkodd
      have hklt : k < d := by nlinarith
      exact hprev k hk3 hklt hkodd
    · simp only [hgt, ↓reduceIte] at h
      by_cases hmod : n % d == 0
      · simp only [hmod, ↓reduceIte] at h
        exact absurd h (by decide)
      · simp only [hmod] at h
        have hnd : ¬ d ∣ n := fun hdvd => hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd))
        refine ih (d + 2) (by omega) (by omega) ?_ h
        intro k hk3 hklt hkodd
        by_cases hkd : k < d
        · exact hprev k hk3 hkd hkodd
        · have : k = d := by omega
          subst this
          exact hnd

private lemma isPrimeSmall_sound {n : ℕ} (h : isPrimeSmall n = true) : n.Prime := by
  unfold isPrimeSmall at h
  by_cases hlt2 : n < 2
  · simp [hlt2] at h
  simp only [hlt2, ↓reduceIte] at h
  by_cases h2 : n == 2
  · have : n = 2 := beq_iff_eq.mp h2
    subst this
    exact Nat.prime_two
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hev : n % 2 == 0
  · simp [hev] at h
  simp only [hev] at h
  have hodd : n % 2 = 1 := by
    have hne : n % 2 ≠ 0 := fun h0 => hev (beq_iff_eq.mpr h0)
    omega
  have hnodiv := trialOdd_sound 40 n 3 rfl (le_refl 3) (fun _ h1 h2 => by omega) h
  rw [Nat.prime_def_lt']
  refine ⟨by omega, fun k hk2 hklt hkdv => ?_⟩
  let m := n.minFac
  have hm_prime : m.Prime := Nat.minFac_prime (by omega)
  have hm_dvd : m ∣ n := Nat.minFac_dvd n
  have hm_sq : m * m ≤ n := by
    have hcomp : ¬ n.Prime := fun hp => by
      rcases hp.eq_one_or_self_of_dvd k hkdv with h1 | hself <;> omega
    simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hcomp
  have hm_ne2 : m ≠ 2 := by
    rintro hme2
    rw [hme2] at hm_dvd
    have := Nat.mod_eq_zero_of_dvd hm_dvd
    omega
  have hm_ge3 : 3 ≤ m := by
    have := hm_prime.two_le
    omega
  have hm_odd : m % 2 = 1 := by
    rcases hm_prime.eq_two_or_odd with h2' | hodd'
    · exact absurd h2' hm_ne2
    · exact hodd'
  exact hnodiv m hm_ge3 hm_sq hm_odd hm_dvd

private def checkFacs (known : List ℕ) (p g : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (fp, e) :: xs =>
    (isPrimeSmall fp || known.contains fp) && (0 < e) &&
    (modPow g ((p - 1) / fp) p != 1) && checkFacs known p g xs

private def checkDAG (known : List ℕ) : List (ℕ × ℕ × List (ℕ × ℕ)) → Option (List ℕ)
  | [] => some known
  | (p, g, facs) :: rest =>
    if (2 < p) && (p < 2 ^ 80) && (prodPow facs == p - 1) &&
       (modPow g (p - 1) p == 1) && checkFacs known p g facs then
      checkDAG (p :: known) rest
    else none

private def prattCerts : List (ℕ × ℕ × List (ℕ × ℕ)) :=
[
  (1013, 3, [(2, 2), (11, 1), (23, 1)]),
  (1033, 5, [(2, 3), (3, 1), (43, 1)]),
  (1049, 3, [(2, 3), (131, 1)]),
  (1153, 5, [(2, 7), (3, 2)]),
  (1187, 2, [(2, 1), (593, 1)]),
  (1223, 5, [(2, 1), (13, 1), (47, 1)]),
  (1229, 2, [(2, 2), (307, 1)]),
  (1249, 7, [(2, 5), (3, 1), (13, 1)]),
  (1279, 3, [(2, 1), (3, 2), (71, 1)]),
  (1301, 2, [(2, 2), (5, 2), (13, 1)]),
  (1321, 13, [(2, 3), (3, 1), (5, 1), (11, 1)]),
  (1367, 5, [(2, 1), (683, 1)]),
  (1399, 13, [(2, 1), (3, 1), (233, 1)]),
  (1409, 3, [(2, 7), (11, 1)]),
  (1451, 2, [(2, 1), (5, 2), (29, 1)]),
  (1553, 3, [(2, 4), (97, 1)]),
  (1613, 3, [(2, 2), (13, 1), (31, 1)]),
  (1867, 2, [(2, 1), (3, 1), (311, 1)]),
  (1871, 14, [(2, 1), (5, 1), (11, 1), (17, 1)]),
  (1877, 2, [(2, 2), (7, 1), (67, 1)]),
  (2131, 2, [(2, 1), (3, 1), (5, 1), (71, 1)]),
  (2273, 3, [(2, 5), (71, 1)]),
  (2437, 2, [(2, 2), (3, 1), (7, 1), (29, 1)]),
  (2903, 5, [(2, 1), (1451, 1)]),
  (2971, 10, [(2, 1), (3, 3), (5, 1), (11, 1)]),
  (3217, 5, [(2, 4), (3, 1), (67, 1)]),
  (3347, 2, [(2, 1), (7, 1), (239, 1)]),
  (3373, 5, [(2, 2), (3, 1), (281, 1)]),
  (3433, 5, [(2, 3), (3, 1), (11, 1), (13, 1)]),
  (3449, 3, [(2, 3), (431, 1)]),
  (3529, 17, [(2, 3), (3, 2), (7, 2)]),
  (3727, 3, [(2, 1), (3, 4), (23, 1)]),
  (4177, 5, [(2, 4), (3, 2), (29, 1)]),
  (4243, 2, [(2, 1), (3, 1), (7, 1), (101, 1)]),
  (4657, 15, [(2, 4), (3, 1), (97, 1)]),
  (4957, 2, [(2, 2), (3, 1), (7, 1), (59, 1)]),
  (5039, 11, [(2, 1), (11, 1), (229, 1)]),
  (5081, 3, [(2, 3), (5, 1), (127, 1)]),
  (5323, 5, [(2, 1), (3, 1), (887, 1)]),
  (5431, 3, [(2, 1), (3, 1), (5, 1), (181, 1)]),
  (5903, 5, [(2, 1), (13, 1), (227, 1)]),
  (6131, 2, [(2, 1), (5, 1), (613, 1)]),
  (6263, 5, [(2, 1), (31, 1), (101, 1)]),
  (6691, 2, [(2, 1), (3, 1), (5, 1), (223, 1)]),
  (6899, 2, [(2, 1), (3449, 1)]),
  (7621, 2, [(2, 2), (3, 1), (5, 1), (127, 1)]),
  (8429, 2, [(2, 2), (7, 2), (43, 1)]),
  (8933, 2, [(2, 2), (7, 1), (11, 1), (29, 1)]),
  (9833, 3, [(2, 3), (1229, 1)]),
  (10111, 12, [(2, 1), (3, 1), (5, 1), (337, 1)]),
  (10597, 5, [(2, 2), (3, 1), (883, 1)]),
  (10657, 7, [(2, 5), (3, 2), (37, 1)]),
  (11807, 5, [(2, 1), (5903, 1)]),
  (12263, 5, [(2, 1), (6131, 1)]),
  (12941, 2, [(2, 2), (5, 1), (647, 1)]),
  (13451, 2, [(2, 1), (5, 2), (269, 1)]),
  (13627, 2, [(2, 1), (3, 2), (757, 1)]),
  (14029, 6, [(2, 2), (3, 1), (7, 1), (167, 1)]),
  (14897, 3, [(2, 4), (7, 2), (19, 1)]),
  (15017, 3, [(2, 3), (1877, 1)]),
  (15889, 21, [(2, 4), (3, 1), (331, 1)]),
  (18427, 2, [(2, 1), (3, 1), (37, 1), (83, 1)]),
  (19141, 2, [(2, 2), (3, 1), (5, 1), (11, 1), (29, 1)]),
  (19301, 2, [(2, 2), (5, 2), (193, 1)]),
  (20533, 2, [(2, 2), (3, 1), (29, 1), (59, 1)]),
  (20599, 3, [(2, 1), (3, 1), (3433, 1)]),
  (21673, 10, [(2, 3), (3, 2), (7, 1), (43, 1)]),
  (22727, 5, [(2, 1), (11, 1), (1033, 1)]),
  (24371, 2, [(2, 1), (5, 1), (2437, 1)]),
  (24527, 5, [(2, 1), (12263, 1)]),
  (27943, 5, [(2, 1), (3, 1), (4657, 1)]),
  (28181, 2, [(2, 2), (5, 1), (1409, 1)]),
  (28537, 5, [(2, 3), (3, 1), (29, 1), (41, 1)]),
  (30391, 3, [(2, 1), (3, 1), (5, 1), (1013, 1)]),
  (36677, 2, [(2, 2), (53, 1), (173, 1)]),
  (44497, 5, [(2, 4), (3, 3), (103, 1)]),
  (45833, 5, [(2, 3), (17, 1), (337, 1)]),
  (48871, 3, [(2, 1), (3, 3), (5, 1), (181, 1)]),
  (51419, 2, [(2, 1), (47, 1), (547, 1)]),
  (51473, 3, [(2, 4), (3217, 1)]),
  (52051, 2, [(2, 1), (3, 1), (5, 2), (347, 1)]),
  (53231, 23, [(2, 1), (5, 1), (5323, 1)]),
  (53719, 6, [(2, 1), (3, 1), (7, 1), (1279, 1)]),
  (56501, 3, [(2, 2), (5, 3), (113, 1)]),
  (62981, 2, [(2, 2), (5, 1), (47, 1), (67, 1)]),
  (83921, 3, [(2, 4), (5, 1), (1049, 1)]),
  (106663, 5, [(2, 1), (3, 1), (29, 1), (613, 1)]),
  (111773, 2, [(2, 2), (27943, 1)]),
  (125963, 2, [(2, 1), (62981, 1)]),
  (141667, 2, [(2, 1), (3, 1), (7, 1), (3373, 1)]),
  (213307, 3, [(2, 1), (3, 1), (73, 1), (487, 1)]),
  (220063, 3, [(2, 1), (3, 1), (36677, 1)]),
  (228913, 5, [(2, 4), (3, 1), (19, 1), (251, 1)]),
  (231613, 5, [(2, 2), (3, 1), (19301, 1)]),
  (280351, 3, [(2, 1), (3, 2), (5, 2), (7, 1), (89, 1)]),
  (315589, 10, [(2, 2), (3, 1), (7, 1), (13, 1), (17, 2)]),
  (452009, 3, [(2, 3), (56501, 1)]),
  (461887, 5, [(2, 1), (3, 1), (23, 1), (3347, 1)]),
  (487463, 5, [(2, 1), (23, 1), (10597, 1)]),
  (874301, 3, [(2, 2), (5, 2), (7, 1), (1249, 1)]),
  (904019, 2, [(2, 1), (452009, 1)]),
  (904637, 2, [(2, 2), (23, 1), (9833, 1)]),
  (974927, 5, [(2, 1), (487463, 1)]),
  (1101697, 5, [(2, 7), (3, 1), (19, 1), (151, 1)]),
  (1151651, 2, [(2, 1), (5, 2), (31, 1), (743, 1)]),
  (1365499, 2, [(2, 1), (3, 4), (8429, 1)]),
  (1416671, 7, [(2, 1), (5, 1), (141667, 1)]),
  (1829041, 13, [(2, 4), (3, 1), (5, 1), (7621, 1)]),
  (2148761, 3, [(2, 3), (5, 1), (53719, 1)]),
  (2483641, 7, [(2, 3), (3, 2), (5, 1), (6899, 1)]),
  (2816969, 6, [(2, 3), (7, 1), (11, 1), (17, 1), (269, 1)]),
  (2833343, 5, [(2, 1), (1416671, 1)]),
  (3187979, 2, [(2, 1), (31, 1), (51419, 1)]),
  (3355871, 7, [(2, 1), (5, 1), (7, 1), (191, 1), (251, 1)]),
  (4297523, 2, [(2, 1), (2148761, 1)]),
  (6994409, 3, [(2, 3), (874301, 1)]),
  (8224259, 2, [(2, 1), (7, 2), (83921, 1)]),
  (9213209, 3, [(2, 3), (1151651, 1)]),
  (10294601, 3, [(2, 3), (5, 2), (51473, 1)]),
  (14585443, 3, [(2, 1), (3, 1), (127, 1), (19141, 1)]),
  (18730157, 2, [(2, 2), (1613, 1), (2903, 1)]),
  (21696457, 5, [(2, 3), (3, 1), (904019, 1)]),
  (23600987, 2, [(2, 1), (1321, 1), (8933, 1)]),
  (24125077, 5, [(2, 2), (3, 2), (107, 1), (6263, 1)]),
  (24836411, 2, [(2, 1), (5, 1), (2483641, 1)]),
  (25768627, 12, [(2, 1), (3, 1), (13, 1), (31, 1), (10657, 1)]),
  (26133973, 2, [(2, 2), (3, 1), (401, 1), (5431, 1)]),
  (30040979, 2, [(2, 1), (11, 1), (1365499, 1)]),
  (49672823, 5, [(2, 1), (24836411, 1)]),
  (64531279, 7, [(2, 1), (3, 2), (7, 1), (673, 1), (761, 1)]),
  (73550069, 2, [(2, 2), (1367, 1), (13451, 1)]),
  (75898847, 5, [(2, 1), (17, 1), (103, 1), (21673, 1)]),
  (76200209, 3, [(2, 4), (7, 1), (229, 1), (2971, 1)]),
  (114966127, 3, [(2, 1), (3, 2), (11, 1), (311, 1), (1867, 1)]),
  (115139627, 2, [(2, 1), (7, 1), (8224259, 1)]),
  (130178743, 3, [(2, 1), (3, 1), (21696457, 1)]),
  (163976539, 2, [(2, 1), (3, 1), (11, 3), (20533, 1)]),
  (278220331, 10, [(2, 1), (3, 2), (5, 1), (107, 1), (167, 1), (173, 1)]),
  (349496827, 2, [(2, 1), (3, 1), (7, 1), (823, 1), (10111, 1)]),
  (1033608269, 2, [(2, 2), (7, 1), (11, 1), (3355871, 1)]),
  (1066802927, 5, [(2, 1), (7, 1), (76200209, 1)]),
  (1649978749, 7, [(2, 2), (3, 5), (11, 2), (14029, 1)]),
  (1650248833, 5, [(2, 7), (3, 1), (4297523, 1)]),
  (2967736679, 13, [(2, 1), (109, 1), (1153, 1), (11807, 1)]),
  (6743164199, 7, [(2, 1), (3727, 1), (904637, 1)]),
  (7154014327, 3, [(2, 1), (3, 1), (1223, 1), (974927, 1)]),
  (11196009679, 3, [(2, 1), (3, 1), (7, 1), (12941, 1), (20599, 1)]),
  (11354539949, 2, [(2, 2), (433, 1), (1301, 1), (5039, 1)]),
  (12124125121, 7, [(2, 6), (3, 1), (5, 1), (29, 2), (15017, 1)]),
  (16011408857, 3, [(2, 3), (15889, 1), (125963, 1)]),
  (21125884957, 5, [(2, 2), (3, 1), (11, 1), (691, 1), (231613, 1)]),
  (36305474327, 5, [(2, 1), (11, 1), (1650248833, 1)]),
  (44511461483, 2, [(2, 1), (23, 1), (41, 1), (23600987, 1)]),
  (47571828971, 2, [(2, 1), (5, 1), (23, 1), (73, 1), (2833343, 1)]),
  (65999149961, 3, [(2, 3), (5, 1), (1649978749, 1)]),
  (74419795369, 7, [(2, 3), (3, 2), (1033608269, 1)]),
  (126227089591, 6, [(2, 1), (3, 1), (5, 1), (7, 1), (23, 1), (26133973, 1)]),
  (211971298859, 2, [(2, 1), (11, 1), (131, 1), (73550069, 1)]),
  (234649117463, 5, [(2, 1), (29, 1), (157, 1), (25768627, 1)]),
  (345189401903, 5, [(2, 1), (19, 1), (71, 1), (277, 1), (461887, 1)]),
  (1157297998559, 17, [(2, 1), (13, 1), (44511461483, 1)]),
  (1230744078593, 5, [(2, 8), (7, 1), (24371, 1), (28181, 1)]),
  (1645089000631, 3, [(2, 1), (3, 1), (5, 1), (2273, 1), (24125077, 1)]),
  (2322456690503, 5, [(2, 1), (13, 1), (19, 1), (14897, 1), (315589, 1)]),
  (2378591448551, 13, [(2, 1), (5, 2), (47571828971, 1)]),
  (5813524453889, 3, [(2, 9), (11354539949, 1)]),
  (24196265746409, 3, [(2, 3), (7, 1), (1553, 1), (278220331, 1)]),
  (61669941952523, 2, [(2, 1), (17, 1), (37, 1), (44497, 1), (1101697, 1)]),
  (69093738026503, 5, [(2, 1), (3, 1), (7, 1), (1645089000631, 1)]),
  (137781344258351, 17, [(2, 1), (5, 2), (13, 1), (211971298859, 1)]),
  (340593284904371, 2, [(2, 1), (5, 1), (349, 1), (6691, 1), (14585443, 1)]),
  (371482274399263, 6, [(2, 1), (3, 1), (13, 1), (13627, 1), (349496827, 1)]),
  (401110379213317, 5, [(2, 2), (3, 1), (4957, 1), (6743164199, 1)]),
  (681186569808743, 5, [(2, 1), (340593284904371, 1)]),
  (866907558901343, 5, [(2, 1), (7, 1), (89, 1), (4243, 1), (163976539, 1)]),
  (925398264656429, 2, [(2, 2), (47, 1), (233, 1), (21125884957, 1)]),
  (1755827692216001, 3, [(2, 6), (5, 3), (13, 1), (71, 1), (163, 1), (1187, 1), (1229, 1)]),
  (3418210211990807, 5, [(2, 1), (509, 1), (111773, 1), (30040979, 1)]),
  (7090647564288319, 3, [(2, 1), (3, 1), (557, 1), (18427, 1), (115139627, 1)]),
  (24777241222474919, 17, [(2, 1), (2131, 1), (5813524453889, 1)]),
  (45049260559939457, 3, [(2, 7), (19, 2), (52051, 1), (18730157, 1)]),
  (45780040021481671, 6, [(2, 1), (3, 1), (5, 1), (213307, 1), (7154014327, 1)]),
  (63772670154195943, 3, [(2, 1), (3, 1), (29, 1), (3187979, 1), (114966127, 1)]),
  (86639841910076473, 11, [(2, 3), (3, 3), (401110379213317, 1)]),
  (146212925815715783, 5, [(2, 1), (79, 1), (925398264656429, 1)]),
  (499058690950657823, 5, [(2, 1), (73, 1), (3418210211990807, 1)]),
  (4259587909718388951791, 17, [(2, 1), (5, 1), (47, 1), (179, 1), (821, 1), (61669941952523, 1)])
]

private def certifiedPrimes : List ℕ :=
  (checkDAG [] prattCerts).getD []

private lemma checkDAG_isSome : (checkDAG [] prattCerts).isSome = true := by decide +kernel

private lemma dvd_prodPow_prime {q : ℕ} (hq : q.Prime) (facs : List (ℕ × ℕ))
    (hprime : ∀ pe ∈ facs, pe.1.Prime) (hdvd : q ∣ prodPow facs) :
    ∃ pe ∈ facs, pe.1 = q := by
  induction facs with
  | nil =>
    simp only [prodPow] at hdvd
    exact absurd hdvd hq.not_dvd_one
  | cons pe xs ih =>
    rcases pe with ⟨fp, e⟩
    simp only [prodPow] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have hqfp : q ∣ fp := hq.dvd_of_dvd_pow h1
      have hfp : fp.Prime := hprime (fp, e) (by simp)
      have heq : q = fp := (Nat.prime_dvd_prime_iff_eq hq hfp).mp hqfp
      exact ⟨(fp, e), by simp, heq.symm⟩
    · obtain ⟨x, hx, hxq⟩ := ih (fun y hy => hprime y (by simp [hy])) h2
      exact ⟨x, by simp [hx], hxq⟩

private lemma checkFacs_sound {known : List ℕ} (hknown : ∀ r ∈ known, r.Prime)
    {p g : ℕ} (facs : List (ℕ × ℕ)) (h : checkFacs known p g facs = true) :
    ∀ pe ∈ facs, pe.1.Prime ∧ modPow g ((p - 1) / pe.1) p ≠ 1 := by
  induction facs with
  | nil => intro pe hpe; simp at hpe
  | cons pe xs ih =>
    rcases pe with ⟨fp, e⟩
    unfold checkFacs at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · refine ⟨?_, h.1.2⟩
      rcases h.1.1.1 with hsm | hmem
      · exact isPrimeSmall_sound hsm
      · exact hknown fp (List.mem_of_elem_eq_true hmem)
    · exact ih h.2 x hx'

private lemma zmod_pow_eq_one_of_modPow {p g e : ℕ} (_hp2 : 2 < p) (he : e < 2 ^ 80)
    (h : modPow g e p = 1) : ((g : ZMod p) ^ e) = 1 := by
  have h1 : (g ^ e) % p = 1 % p := by
    rw [← modPow_spec g e p he, h]
  have hcast : ((g ^ e : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    rw [← ZMod.natCast_mod (g ^ e) p, ← ZMod.natCast_mod 1 p, h1]
  simpa using hcast

private lemma zmod_pow_ne_one_of_modPow {p g e : ℕ} (hp2 : 2 < p) (he : e < 2 ^ 80)
    (h : modPow g e p ≠ 1) : ((g : ZMod p) ^ e) ≠ 1 := by
  intro heq
  have hcast : ((g ^ e : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using heq
  have hmod : (g ^ e) % p = 1 % p := by
    have : NeZero p := ⟨by omega⟩
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_natCast] at hval
    exact hval
  have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have hmp_lt : modPow g e p < p := by
    unfold modPow
    have haux : ∀ fuel b k acc, acc < p → modPowAux fuel b k p acc < p := by
      intro fuel
      induction fuel with
      | zero => intro _ _ _ ha; exact ha
      | succ fuel ih =>
        intro b k acc ha
        unfold modPowAux
        split_ifs
        · exact ha
        · exact ih _ _ _ (Nat.mod_lt _ (by omega))
        · exact ih _ _ _ ha
    exact haux 80 (g % p) e (1 % p) (Nat.mod_lt _ (by omega))
  have hmpeq : modPow g e p = 1 := by
    have h2 := modPow_spec g e p he
    rw [Nat.mod_eq_of_lt hmp_lt, hmod, h1mod] at h2
    exact h2
  exact h hmpeq

private lemma checkDAG_sound (known : List ℕ) (certs : List (ℕ × ℕ × List (ℕ × ℕ)))
    (out : List ℕ) (hknown : ∀ r ∈ known, r.Prime)
    (h : checkDAG known certs = some out) : ∀ r ∈ out, r.Prime := by
  induction certs generalizing known with
  | nil =>
    unfold checkDAG at h
    injection h with heq
    subst heq
    exact hknown
  | cons c rest ih =>
    rcases c with ⟨p, g, facs⟩
    unfold checkDAG at h
    by_cases hcond : ((2 < p) && (p < 2 ^ 80) && (prodPow facs == p - 1) &&
        (modPow g (p - 1) p == 1) && checkFacs known p g facs) = true
    · rw [if_pos hcond] at h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨⟨hp2, hp80⟩, hprod⟩, hpow1⟩, hfacs⟩ := hcond
      have hfs := checkFacs_sound hknown facs hfacs
      have hp_prime : p.Prime := by
        refine lucas_primality p (g : ZMod p) ?_ ?_
        · exact zmod_pow_eq_one_of_modPow hp2 (by omega) hpow1
        · intro q hq hqdvd
          rw [← hprod] at hqdvd
          obtain ⟨⟨fp, e⟩, hmem, hfpq⟩ := dvd_prodPow_prime hq facs (fun x hx => (hfs x hx).1) hqdvd
          subst hfpq
          have hne := (hfs (fp, e) hmem).2
          have hdiv_lt : (p - 1) / fp < 2 ^ 80 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
          exact zmod_pow_ne_one_of_modPow hp2 hdiv_lt hne
      refine ih (p :: known) ?_ h
      intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr'
      · exact hp_prime
      · exact hknown r hr'
    · rw [if_neg hcond] at h
      simp at h

private lemma certifiedPrimes_prime : ∀ p ∈ certifiedPrimes, p.Prime := by
  unfold certifiedPrimes
  cases h : checkDAG [] prattCerts with
  | none =>
    have := checkDAG_isSome
    rw [h] at this
    exact absurd this (by decide)
  | some out =>
    exact checkDAG_sound [] prattCerts out (fun _ hx => by simp at hx) h

private def mulZ2Mod (a b : ℕ × ℕ) (m : ℕ) : ℕ × ℕ :=
  ((a.1 * b.1 + 2 * a.2 * b.2) % m, (a.1 * b.2 + a.2 * b.1) % m)

private def powZ2ModAux : ℕ → ℕ × ℕ → ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, b, e, m, acc =>
    if e == 0 then acc
    else powZ2ModAux fuel (mulZ2Mod b b m) (e / 2) m
      (if e % 2 == 1 then mulZ2Mod acc b m else acc)

private def powZ2Mod (a b e m : ℕ) : ℕ × ℕ :=
  powZ2ModAux 20 (a % m, b % m) e m (1 % m, 0)

private lemma mul_re_z2 (x y : Zsqrtd 2) : (x * y).re = x.re * y.re + 2 * x.im * y.im := by
  change x.re * y.re + 2 * x.im * y.im = _
  rfl

private lemma mul_im_z2 (x y : Zsqrtd 2) : (x * y).im = x.re * y.im + x.im * y.re := rfl

private lemma zsqrtd_pow_mod_aux (fuel : ℕ) (b : ℕ × ℕ) (e m : ℕ) (acc : ℕ × ℕ)
    (he : e < 2 ^ fuel) :
    let res := powZ2ModAux fuel b e m acc
    let z : Zsqrtd 2 := ⟨acc.1, acc.2⟩ * (⟨b.1, b.2⟩ : Zsqrtd 2) ^ e
    ((res.1 : ℤ) % (m : ℤ) = z.re % (m : ℤ)) ∧ ((res.2 : ℤ) % (m : ℤ) = z.im % (m : ℤ)) := by
  induction fuel generalizing b e acc with
  | zero =>
    have h0 : e = 0 := by omega
    subst h0
    simp [powZ2ModAux]
  | succ fuel ih =>
    dsimp only
    unfold powZ2ModAux
    by_cases he0 : e == 0
    · simp only [he0, ↓reduceIte]
      have h0 : e = 0 := beq_iff_eq.mp he0
      subst h0
      simp
    · simp only [he0]
      have he_lt : e / 2 < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have hmul_mod : ∀ u v : ℕ × ℕ,
          (((mulZ2Mod u v m).1 : ℤ) % (m : ℤ) = ((⟨u.1, u.2⟩ * ⟨v.1, v.2⟩ : Zsqrtd 2).re) % (m : ℤ)) ∧
          (((mulZ2Mod u v m).2 : ℤ) % (m : ℤ) = ((⟨u.1, u.2⟩ * ⟨v.1, v.2⟩ : Zsqrtd 2).im) % (m : ℤ)) := by
        intro u v
        simp [mulZ2Mod, mul_assoc]
      have hcongr : ∀ (x1 x2 y1 y2 : Zsqrtd 2),
          x1.re % (m : ℤ) = x2.re % (m : ℤ) → x1.im % (m : ℤ) = x2.im % (m : ℤ) →
          y1.re % (m : ℤ) = y2.re % (m : ℤ) → y1.im % (m : ℤ) = y2.im % (m : ℤ) →
          (x1 * y1).re % (m : ℤ) = (x2 * y2).re % (m : ℤ) ∧
          (x1 * y1).im % (m : ℤ) = (x2 * y2).im % (m : ℤ) := by
        intro x1 x2 y1 y2 hxr hxi hyr hyi
        constructor
        · rw [mul_re_z2, mul_re_z2]
          rw [Int.add_emod, Int.mul_emod, Int.mul_emod (2 * x1.im), Int.mul_emod 2,
              hxr, hxi, hyr, hyi, ← Int.mul_emod 2, ← Int.mul_emod (2 * x2.im),
              ← Int.mul_emod, ← Int.add_emod]
        · rw [mul_im_z2, mul_im_z2]
          rw [Int.add_emod, Int.mul_emod, Int.mul_emod x1.im,
              hxr, hxi, hyr, hyi, ← Int.mul_emod x2.im, ← Int.mul_emod, ← Int.add_emod]
      have hpow_congr : ∀ (k : ℕ) (y1 y2 : Zsqrtd 2),
          y1.re % (m : ℤ) = y2.re % (m : ℤ) → y1.im % (m : ℤ) = y2.im % (m : ℤ) →
          (y1 ^ k).re % (m : ℤ) = (y2 ^ k).re % (m : ℤ) ∧
          (y1 ^ k).im % (m : ℤ) = (y2 ^ k).im % (m : ℤ) := by
        intro k
        induction k with
        | zero => intro _ _ _ _; simp
        | succ k ihk =>
          intro y1 y2 hr hi
          rw [pow_succ, pow_succ]
          obtain ⟨hkr, hki⟩ := ihk y1 y2 hr hi
          exact hcongr _ _ _ _ hkr hki hr hi
      obtain ⟨hbr, hbi⟩ := hmul_mod b b
      obtain ⟨hpr, hpi⟩ := hpow_congr (e / 2) ⟨(mulZ2Mod b b m).1, (mulZ2Mod b b m).2⟩ (⟨b.1, b.2⟩ * ⟨b.1, b.2⟩) hbr hbi
      by_cases hodd : e % 2 == 1
      · simp only [hodd, ↓reduceIte]
        have hodd' : e % 2 = 1 := beq_iff_eq.mp hodd
        have hed : e = 2 * (e / 2) + 1 := by omega
        obtain ⟨hihr, hihi⟩ := ih (mulZ2Mod b b m) (e / 2) (mulZ2Mod acc b m) he_lt
        obtain ⟨har, hai⟩ := hmul_mod acc b
        obtain ⟨hcr, hci⟩ := hcongr ⟨(mulZ2Mod acc b m).1, (mulZ2Mod acc b m).2⟩
          (⟨acc.1, acc.2⟩ * ⟨b.1, b.2⟩) _ _ har hai hpr hpi
        have hexp : (⟨acc.1, acc.2⟩ * ⟨b.1, b.2⟩ : Zsqrtd 2) * (⟨b.1, b.2⟩ * ⟨b.1, b.2⟩) ^ (e / 2) =
            ⟨acc.1, acc.2⟩ * (⟨b.1, b.2⟩ : Zsqrtd 2) ^ e := by
          conv_rhs => rw [hed, pow_succ, pow_mul, sq]
          ring
        rw [hexp] at hcr hci
        exact ⟨hihr.trans hcr, hihi.trans hci⟩
      · simp only [hodd]
        have hodd_ne : e % 2 ≠ 1 := fun h1 => hodd (beq_iff_eq.mpr h1)
        have hodd' : e % 2 = 0 := by omega
        have hed : e = 2 * (e / 2) := by omega
        obtain ⟨hihr, hihi⟩ := ih (mulZ2Mod b b m) (e / 2) acc he_lt
        obtain ⟨hcr, hci⟩ := hcongr _ _ _ _ rfl rfl hpr hpi
        have hexp : (⟨acc.1, acc.2⟩ : Zsqrtd 2) * (⟨b.1, b.2⟩ * ⟨b.1, b.2⟩) ^ (e / 2) =
            ⟨acc.1, acc.2⟩ * (⟨b.1, b.2⟩ : Zsqrtd 2) ^ e := by
          conv_rhs => rw [hed, pow_mul, sq]
        rw [hexp] at hcr hci
        exact ⟨hihr.trans hcr, hihi.trans hci⟩

private lemma powZ2Mod_im_spec (a b e m : ℕ) (he : e < 2 ^ 20) :
    ((powZ2Mod a b e m).2 : ℤ) % (m : ℤ) = (((⟨a, b⟩ : Zsqrtd 2) ^ e).im) % (m : ℤ) := by
  unfold powZ2Mod
  have h1 := (zsqrtd_pow_mod_aux 20 (a % m, b % m) e m (1 % m, 0) he).2
  have hcongr : ∀ (x1 x2 y1 y2 : Zsqrtd 2),
      x1.re % (m : ℤ) = x2.re % (m : ℤ) → x1.im % (m : ℤ) = x2.im % (m : ℤ) →
      y1.re % (m : ℤ) = y2.re % (m : ℤ) → y1.im % (m : ℤ) = y2.im % (m : ℤ) →
      (x1 * y1).re % (m : ℤ) = (x2 * y2).re % (m : ℤ) ∧
      (x1 * y1).im % (m : ℤ) = (x2 * y2).im % (m : ℤ) := by
    intro x1 x2 y1 y2 hxr hxi hyr hyi
    constructor
    · rw [mul_re_z2, mul_re_z2]
      rw [Int.add_emod, Int.mul_emod, Int.mul_emod (2 * x1.im), Int.mul_emod 2,
          hxr, hxi, hyr, hyi, ← Int.mul_emod 2, ← Int.mul_emod (2 * x2.im),
          ← Int.mul_emod, ← Int.add_emod]
    · rw [mul_im_z2, mul_im_z2]
      rw [Int.add_emod, Int.mul_emod, Int.mul_emod x1.im,
          hxr, hxi, hyr, hyi, ← Int.mul_emod x2.im, ← Int.mul_emod, ← Int.add_emod]
  have hpow : ∀ (k : ℕ) (y1 y2 : Zsqrtd 2),
      y1.re % (m : ℤ) = y2.re % (m : ℤ) → y1.im % (m : ℤ) = y2.im % (m : ℤ) →
      (y1 ^ k).re % (m : ℤ) = (y2 ^ k).re % (m : ℤ) ∧
      (y1 ^ k).im % (m : ℤ) = (y2 ^ k).im % (m : ℤ) := by
    intro k
    induction k with
    | zero => intro _ _ _ _; simp
    | succ k ihk =>
      intro y1 y2 hr hi
      rw [pow_succ, pow_succ]
      obtain ⟨hkr, hki⟩ := ihk y1 y2 hr hi
      exact hcongr _ _ _ _ hkr hki hr hi
  obtain ⟨hpr, hpi⟩ := hpow e ⟨(a % m : ℕ), (b % m : ℕ)⟩ ⟨a, b⟩ (by simp) (by simp)
  have hmul := (hcongr ⟨(1 % m : ℕ), 0⟩ 1 _ _ (by simp) rfl hpr hpi).2
  rw [one_mul] at hmul
  exact h1.trans hmul

private def checkOddPs (known : List ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps =>
    (isPrimeSmall p || known.contains p) && (p % 8 != 3) && (p % 8 != 5) && checkOddPs known ps

private def checkDFacs (q d : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (fp, e) :: xs =>
    isPrimeSmall fp && (0 < e) && (2 * (d / fp) < 2 ^ 20) &&
    ((powZ2Mod 3 2 (2 * (d / fp)) q).2 % q != 0) && checkDFacs q d xs

private def checkWit (known : List ℕ) (w : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)) : Bool :=
  let (t, q, d, r, sq, odd_ps, d_facs) := w
  let P := sq * sq * odd_ps.prod
  isPrimeSmall q &&
  (t * t * q ^ 6 == 8 * t * t - 1 + 54 * P) &&
  (((q % 8 == 5) && (2 * d == q + 1)) || ((q % 8 == 7) && (2 * d == q - 1))) &&
  ((r * r) % q == P % q) && (P % q != 0) &&
  (prodPow d_facs == d) && checkDFacs q d d_facs && checkOddPs known odd_ps

private def witnesses : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)) :=
[
  (7, 4271, 2135, 1150, 1, [106663, 220063, 234649117463], [(5, 1), (7, 1), (61, 1)]),
  (11, 101, 51, 26, 1, [2378591448551], [(3, 1), (17, 1)]),
  (25, 359, 179, 170, 1, [24777241222474919], [(179, 1)]),
  (29, 53, 27, 2, 1, [345189401903], [(3, 3)]),
  (43, 101, 51, 4, 57, [48871, 228913], [(3, 1), (17, 1)]),
  (47, 31, 15, 2, 1, [36305474327], [(3, 1), (5, 1)]),
  (61, 509, 255, 132, 13, [7090647564288319], [(3, 1), (5, 1), (17, 1)]),
  (65, 479, 239, 119, 1, [97, 30391, 45833, 6994409], [(239, 1)]),
  (79, 271, 135, 55, 1, [45780040021481671], [(3, 3), (5, 1)]),
  (83, 541, 271, 135, 1, [71, 45049260559939457], [(271, 1)]),
  (97, 367, 183, 116, 25, [681186569808743], [(3, 1), (61, 1)]),
  (101, 509, 255, 226, 1, [1871, 1755827692216001], [(3, 1), (5, 1), (17, 1)]),
  (115, 509, 255, 42, 1, [64531279, 65999149961], [(3, 1), (5, 1), (17, 1)]),
  (119, 4007, 2003, 1078, 1, [24527, 1829041, 24196265746409], [(2003, 1)]),
  (133, 2861, 1431, 1057, 1, [2816969, 63772670154195943], [(3, 3), (53, 1)]),
  (137, 359, 179, 148, 11, [89, 69093738026503], [(179, 1)]),
  (151, 7, 3, 2, 1, [49672823], [(3, 1)]),
  (155, 373, 187, 100, 1, [71, 4177, 53231, 75898847], [(11, 1), (17, 1)]),
  (169, 823, 411, 365, 1, [113, 641, 977, 2322456690503], [(3, 1), (137, 1)]),
  (173, 3701, 1851, 1725, 1, [1157297998559, 1230744078593], [(3, 1), (617, 1)]),
  (187, 3709, 1855, 1061, 1, [47, 22727, 130178743, 12124125121], [(5, 1), (7, 1), (53, 1)]),
  (191, 1999, 999, 392, 1, [17, 5081, 499058690950657823], [(3, 3), (37, 1)]),
  (205, 173, 87, 21, 1, [280351, 74419795369], [(3, 1), (29, 1)]),
  (209, 1319, 659, 160, 1, [4259587909718388951791], [(659, 1)]),
  (223, 31, 15, 1, 1, [73, 11196009679], [(3, 1), (5, 1)]),
  (227, 709, 355, 77, 1, [1399, 86639841910076473], [(5, 1), (71, 1)]),
  (241, 71, 35, 8, 1, [137781344258351], [(5, 1), (7, 1)]),
  (245, 37, 19, 13, 31, [2967736679], [(19, 1)]),
  (259, 61, 31, 14, 1, [17, 3529, 1066802927], [(31, 1)]),
  (263, 31, 15, 2, 1, [71, 16011408857], [(3, 1), (5, 1)]),
  (277, 509, 255, 115, 13, [146212925815715783], [(3, 1), (5, 1), (17, 1)]),
  (281, 439, 219, 71, 3, [9213209, 126227089591], [(3, 1), (73, 1)]),
  (295, 719, 359, 159, 3, [28537, 866907558901343], [(359, 1)]),
  (299, 2557, 1279, 745, 11, [10294601, 371482274399263], [(1279, 1)])
]

private def checkAllT (known : List ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if ((n + 1) % 9 == 2 || (n + 1) % 9 == 7) && ((n + 1) % 2 == 1) then
      match witnesses.find? (fun w => w.1 == n + 1) with
      | some w => checkWit known w
      | none => false
    else true) && checkAllT known n

private lemma checkAllT_ok : checkAllT certifiedPrimes 300 = true := by decide +kernel

private lemma checkOddPs_sound {known : List ℕ} (hknown : ∀ r ∈ known, r.Prime)
    (ps : List ℕ) (h : checkOddPs known ps = true) :
    ∀ p ∈ ps, p.Prime ∧ p % 8 ≠ 3 ∧ p % 8 ≠ 5 := by
  induction ps with
  | nil => intro p hp; simp at hp
  | cons p ps ih =>
    unfold checkOddPs at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · refine ⟨?_, h.1.1.2, h.1.2⟩
      rcases h.1.1.1 with hsm | hmem
      · exact isPrimeSmall_sound hsm
      · exact hknown x (List.mem_of_elem_eq_true hmem)
    · exact ih h.2 x hx'

private lemma checkDFacs_sound {q d : ℕ} (dfacs : List (ℕ × ℕ))
    (h : checkDFacs q d dfacs = true) :
    ∀ pe ∈ dfacs, pe.1.Prime ∧ 2 * (d / pe.1) < 2 ^ 20 ∧
      (powZ2Mod 3 2 (2 * (d / pe.1)) q).2 % q ≠ 0 := by
  induction dfacs with
  | nil => intro pe hpe; simp at hpe
  | cons pe xs ih =>
    rcases pe with ⟨fp, e⟩
    unfold checkDFacs at h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact ⟨isPrimeSmall_sound h.1.1.1.1, h.1.1.2, h.1.2⟩
    · exact ih h.2 x hx'

private lemma dvd_list_prod_prime {p : ℕ} (hp : p.Prime) (ps : List ℕ)
    (hps : ∀ r ∈ ps, r.Prime) (hdvd : p ∣ ps.prod) : p ∈ ps := by
  induction ps with
  | nil =>
    simp only [List.prod_nil] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | cons r rs ih =>
    simp only [List.prod_cons] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have hr : r.Prime := hps r (by simp)
      have heq : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp h1
      simp [heq]
    · exact List.mem_cons_of_mem r (ih (fun x hx => hps x (by simp [hx])) h2)

private lemma checkWit_sound {t q d r sq : ℕ} {odd_ps : List ℕ} {d_facs : List (ℕ × ℕ)}
    (h : checkWit certifiedPrimes (t, q, d, r, sq, odd_ps, d_facs) = true) :
    ∃ q' d' P : ℕ, q'.Prime ∧ t ^ 2 * q' ^ 6 = 8 * t ^ 2 - 1 + 54 * P ∧
      ((q' % 8 = 5 ∧ 2 * d' = q' + 1) ∨ (q' % 8 = 7 ∧ 2 * d' = q' - 1)) ∧
      (IsSquare (P : ZMod q') ∧ (P : ZMod q') ≠ 0) ∧
      (∀ p ∈ d'.primeFactors, ¬ (q' : ℤ) ∣ ((⟨3, 2⟩ : Zsqrtd 2) ^ (2 * (d' / p))).im) ∧
      (∀ p ∈ P.primeFactors, p % 8 = 3 ∨ p % 8 = 5 → Even (padicValNat p P)) := by
  unfold checkWit at h
  dsimp only at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hq_sm, heq⟩, hqd⟩, hsqmod⟩, hPnz⟩, hdprod⟩, hdfacs⟩, hoddps⟩ := h
  let P : ℕ := sq * sq * odd_ps.prod
  have hq : q.Prime := isPrimeSmall_sound hq_sm
  refine ⟨q, d, P, hq, ?_, hqd, ?_, ?_, ?_⟩
  · simpa [pow_two, P, mul_assoc] using heq
  · refine ⟨⟨(r : ZMod q), ?_⟩, ?_⟩
    · have hcast : ((r * r : ℕ) : ZMod q) = (P : ZMod q) := by
        rw [← ZMod.natCast_mod (r * r) q, ← ZMod.natCast_mod P q, hsqmod]
      simpa [P] using hcast.symm
    · intro h0
      exact hPnz (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff P q).mp h0))
  · intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    rw [← hdprod] at hpdvd
    have hds := checkDFacs_sound d_facs hdfacs
    obtain ⟨⟨fp, e⟩, hmem, hfp⟩ := dvd_prodPow_prime hpp d_facs (fun x hx => (hds x hx).1) hpdvd
    subst hfp
    obtain ⟨_, hlt20, hne0⟩ := hds (fp, e) hmem
    intro hdvd_z
    have hmod0 : (((⟨3, 2⟩ : Zsqrtd 2) ^ (2 * (d / fp))).im) % (q : ℤ) = 0 :=
      Int.emod_eq_zero_of_dvd hdvd_z
    have hspec := powZ2Mod_im_spec 3 2 (2 * (d / fp)) q hlt20
    simp only [Nat.cast_ofNat] at hspec
    rw [hmod0] at hspec
    have hnat0 : ((powZ2Mod 3 2 (2 * (d / fp)) q).2 % q : ℕ) = 0 := by
      exact_mod_cast hspec
    exact hne0 hnat0
  · intro p hp hmod35
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hpp⟩
    have hPne : P ≠ 0 := by
      intro h0
      rw [h0] at hp
      simp at hp
    have hsq_ne : sq ≠ 0 := by
      intro h0
      exact hPne (by simp [P, h0])
    have hM_ne : odd_ps.prod ≠ 0 := by
      intro h0
      exact hPne (by simp [P, h0])
    have hops := checkOddPs_sound certifiedPrimes_prime odd_ps hoddps
    have hndvdM : ¬ p ∣ odd_ps.prod := by
      intro hdvd
      have hmem := dvd_list_prod_prime hpp odd_ps (fun r hr => (hops r hr).1) hdvd
      obtain ⟨_, h3, h5⟩ := hops p hmem
      rcases hmod35 with h3' | h5'
      · exact h3 h3'
      · exact h5 h5'
    have hvalM : padicValNat p odd_ps.prod = 0 := padicValNat.eq_zero_of_not_dvd hndvdM
    have hPeq : P = (sq * sq) * odd_ps.prod := rfl
    rw [hPeq, padicValNat.mul (mul_ne_zero hsq_ne hsq_ne) hM_ne,
        padicValNat.mul hsq_ne hsq_ne, hvalM, add_zero]
    exact ⟨padicValNat p sq, rfl⟩

private lemma checkAllT_extract (N t : ℕ) (hN : checkAllT certifiedPrimes N = true)
    (htN : t ≤ N) (ht9 : t % 9 = 2 ∨ t % 9 = 7) (ht2 : t % 2 = 1) :
    ∃ w, witnesses.find? (fun w => w.1 == t) = some w ∧ checkWit certifiedPrimes w = true := by
  induction N with
  | zero => omega
  | succ n ih =>
    unfold checkAllT at hN
    simp only [Bool.and_eq_true] at hN
    rcases Nat.eq_or_lt_of_le htN with rfl | hlt
    · have h1 := hN.1
      have hmatch : (match witnesses.find? (fun w => w.1 == n + 1) with
          | some w => checkWit certifiedPrimes w
          | none => false) = true := by
        rcases ht9 with h2 | h7
        · simp [h2, ht2] at h1
          exact h1
        · simp [h7, ht2] at h1
          exact h1
      cases hf : witnesses.find? (fun w => w.1 == n + 1) with
      | none =>
        rw [hf] at hmatch
        exact absurd hmatch (by decide)
      | some w =>
        rw [hf] at hmatch
        exact ⟨w, rfl, hmatch⟩
    · exact ih hN.2 (by omega)

theorem OMA.solution : OMA.R_mse_2751881_R3_H2_R1.H1 := by
  intro t ht_le ht9 ht2
  obtain ⟨⟨t', q, d, r, sq, odd_ps, d_facs⟩, hfind, hok⟩ :=
    checkAllT_extract 300 t checkAllT_ok ht_le ht9 ht2
  have hteq_bool := List.find?_some hfind
  dsimp only at hteq_bool
  have hteq : t' = t := beq_iff_eq.mp hteq_bool
  subst hteq
  exact checkWit_sound hok
