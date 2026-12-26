import OMAReductions.R_oeis_a217606_R1_H1_R1

-- Step oeis-a217606.R1.H1.R1.H1
-- Credit: @TurtlesMaster1

private def seq301 : List ℕ :=
  [
   13, 61, 73, 181, 37, 97, 109, 193, 229, 157, 241, 313, 349, 277, 337,
   397, 421, 373, 541, 433, 409, 457, 757, 661, 577, 709, 613, 601, 853, 769,
   733, 1021, 997, 877, 829, 673, 1033, 1009, 1069, 1117, 1129, 937, 1201, 1297, 1549,
   1093, 1153, 1249, 1213, 1381, 1597, 1321, 1237, 1609, 1453, 1489, 1429, 1657, 1669, 1777,
   1621, 1693, 1753, 1741, 1861, 1801, 1933, 1789, 1873, 1993, 2029, 2137, 2089, 2017, 2161,
   2113, 2053, 2221, 2281, 2293, 2269, 2473, 2713, 2389, 2377, 2557, 2521, 2593, 2341, 2437,
   2677, 2617, 2749, 2689, 2917, 2797, 3037, 3001, 2833, 3109, 3049, 2857, 3181, 2953, 3121,
   3217, 3301, 3061, 3313, 3229, 3373, 3169, 3433, 3253, 3361, 3637, 3457, 3469, 3529, 3613,
   3673, 3541, 3517, 3697, 3769, 3709, 3877, 4057, 4129, 3733, 3853, 3793, 4021, 4093, 4261,
   4177, 4549, 3889, 4153, 4201, 4513, 4621, 4273, 4441, 4597, 4297, 4357, 4657, 4789, 4729,
   4933, 4969, 5077, 4861, 4801, 5101, 4561, 4957, 4909, 4813, 4993, 5209, 5437, 5449, 5113,
   5281, 5413, 5233, 5581, 5557, 5569, 5737, 5641, 5197, 5689, 5869, 6037, 5521, 5857, 5701,
   5881, 5821, 5653, 5749, 5953, 6121, 6277, 6217, 6337, 6397, 6361, 6073, 6229, 6373, 6301,
   6133, 6421, 6481, 6577, 6529, 6709, 6637, 6469, 6673, 6733, 6793, 6553, 6661, 6997, 7057,
   6841, 7213, 6781, 6961, 7177, 7237, 7549, 7069, 6829, 7309, 6949, 7129, 7297, 7321, 7417,
   7369, 7333, 7489, 7717, 7561, 7393, 7621, 7477, 7537, 7669, 7573, 7789, 8233, 7753, 7681,
   8053, 7873, 7993, 7741, 8017, 8089, 7933, 8101, 8221, 8161, 8377, 8209, 8317, 8269, 8353,
   8581, 8461, 8293, 8329, 8713, 8641, 8521, 8677, 8737, 8389, 8689, 9157, 8629, 8893, 9049,
   9133, 9001, 8941, 9241, 8761, 9013, 8929, 9277, 8821, 9181, 9601, 9421, 9781, 9613, 9649,
   9817, 9109, 9697, 9397, 9829, 9433, 9349, 9337, 9901, 9661, 9733, 10009, 10069, 9949, 9769,
   9973
  ]

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private def isPrimeFast (n : ℕ) : Bool :=
  decide (2 ≤ n) && smallPrimes.all (fun p => n == p || n % p != 0)

private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by decide +kernel
private lemma prime_lt_101_mem : ∀ p < 101, ¬ p.Prime ∨ p ∈ smallPrimes := by decide +kernel

private lemma isPrimeFast_iff (n : ℕ) (hn : n < 10201) : isPrimeFast n = true ↔ n.Prime := by
  simp only [isPrimeFast, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, hall⟩
    by_contra hnp
    have hm_p : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hm_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hm_lt : n.minFac < 101 := by nlinarith
    have hm_mem : n.minFac ∈ smallPrimes := by
      rcases prime_lt_101_mem n.minFac hm_lt with h | h
      · exact absurd hm_p h
      · exact h
    rcases hall n.minFac hm_mem with heq | hmod
    · exact hnp (heq ▸ hm_p)
    · exact hmod (Nat.dvd_iff_mod_eq_zero.mp hm_dvd)
  · intro hnp
    refine ⟨hnp.two_le, fun p hp => ?_⟩
    by_cases heq : n = p
    · exact Or.inl heq
    · right
      intro hmod
      have hdvd : p ∣ n := Nat.dvd_iff_mod_eq_zero.mpr hmod
      have hpn : p = n := (Nat.prime_dvd_prime_iff_eq (smallPrimes_prime p hp) hnp).mp hdvd
      omega

private lemma mod12_of_adm {last p : ℕ} (hlast : last % 12 = 1) (hlast_gt : 3 < last)
    (hp : p.Prime) (hp3 : 3 < p) (havg : ((p + last) / 2).Prime) : p % 12 = 1 := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h <;> omega
  have hp_n3 : p % 3 ≠ 0 := by
    intro h3
    have hd : 3 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr h3
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  have havg_odd : ((p + last) / 2) % 2 = 1 := by
    rcases havg.eq_two_or_odd with h | h <;> omega
  have havg_n3 : ((p + last) / 2) % 3 ≠ 0 := by
    intro h3
    have hd : 3 ∣ (p + last) / 2 := Nat.dvd_iff_mod_eq_zero.mpr h3
    rcases havg.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  have hmod12 : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  rcases hmod12 with h | h | h | h <;> omega

private def noSmallerAdm (pref : List ℕ) (last : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    let m := 12 * j + 1
    !(isPrimeFast m && isPrimeFast ((m + last) / 2) && !decide (m ∈ pref)) &&
      noSmallerAdm pref last j

private lemma noSmallerAdm_spec (pref : List ℕ) (last : ℕ) :
    ∀ lim, noSmallerAdm pref last lim = true →
      ∀ j < lim,
        ¬ (isPrimeFast (12 * j + 1) = true ∧
           isPrimeFast ((12 * j + 1 + last) / 2) = true ∧
           12 * j + 1 ∉ pref)
  | 0, _, j, hj => by omega
  | lim + 1, h, j, hj => by
    simp only [noSmallerAdm, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨hcur, hrec⟩
    by_cases hjeq : j = lim
    · subst hjeq
      rintro ⟨hm, havg, hnotmem⟩
      have hdec : decide (12 * j + 1 ∈ pref) = false := decide_eq_false hnotmem
      simp [hm, havg, hdec] at hcur
    · exact noSmallerAdm_spec pref last lim hrec j (by omega)

private abbrev CheckStep (k : ℕ) : Prop :=
  let pref := seq301.take (k + 1)
  let last := seq301.getD k 0
  let q := seq301.getD (k + 1) 0
  last < 10201 ∧ q < 10201 ∧ last % 12 = 1 ∧ 3 < last ∧ 3 < q ∧
  isPrimeFast q = true ∧ isPrimeFast ((q + last) / 2) = true ∧
  q ∉ pref ∧ noSmallerAdm pref last (q / 12) = true

private lemma st_0 : ∀ i < 20, CheckStep (0 + i) := by decide +kernel
private lemma st_1 : ∀ i < 20, CheckStep (20 + i) := by decide +kernel
private lemma st_2 : ∀ i < 20, CheckStep (40 + i) := by decide +kernel
private lemma st_3 : ∀ i < 20, CheckStep (60 + i) := by decide +kernel
private lemma st_4 : ∀ i < 20, CheckStep (80 + i) := by decide +kernel
private lemma st_5 : ∀ i < 20, CheckStep (100 + i) := by decide +kernel
private lemma st_6 : ∀ i < 20, CheckStep (120 + i) := by decide +kernel
private lemma st_7 : ∀ i < 20, CheckStep (140 + i) := by decide +kernel
private lemma st_8 : ∀ i < 20, CheckStep (160 + i) := by decide +kernel
private lemma st_9 : ∀ i < 20, CheckStep (180 + i) := by decide +kernel
private lemma st_10 : ∀ i < 20, CheckStep (200 + i) := by decide +kernel
private lemma st_11 : ∀ i < 20, CheckStep (220 + i) := by decide +kernel
private lemma st_12 : ∀ i < 20, CheckStep (240 + i) := by decide +kernel
private lemma st_13 : ∀ i < 20, CheckStep (260 + i) := by decide +kernel
private lemma st_14 : ∀ i < 20, CheckStep (280 + i) := by decide +kernel

set_option maxRecDepth 4000 in
private lemma check_step (k : ℕ) (hk : k < 300) : CheckStep k := by
  have castS : ∀ {a b : ℕ}, a = b → CheckStep a → CheckStep b := fun e h => e ▸ h
  by_cases h0 : k < 20
  · exact castS (show 0 + k = k by omega) (st_0 k h0)
  · by_cases h1 : k < 40
    · exact castS (show 20 + (k - 20) = k by omega) (st_1 (k - 20) (by omega))
    · by_cases h2 : k < 60
      · exact castS (show 40 + (k - 40) = k by omega) (st_2 (k - 40) (by omega))
      · by_cases h3 : k < 80
        · exact castS (show 60 + (k - 60) = k by omega) (st_3 (k - 60) (by omega))
        · by_cases h4 : k < 100
          · exact castS (show 80 + (k - 80) = k by omega) (st_4 (k - 80) (by omega))
          · by_cases h5 : k < 120
            · exact castS (show 100 + (k - 100) = k by omega) (st_5 (k - 100) (by omega))
            · by_cases h6 : k < 140
              · exact castS (show 120 + (k - 120) = k by omega) (st_6 (k - 120) (by omega))
              · by_cases h7 : k < 160
                · exact castS (show 140 + (k - 140) = k by omega) (st_7 (k - 140) (by omega))
                · by_cases h8 : k < 180
                  · exact castS (show 160 + (k - 160) = k by omega) (st_8 (k - 160) (by omega))
                  · by_cases h9 : k < 200
                    · exact castS (show 180 + (k - 180) = k by omega) (st_9 (k - 180) (by omega))
                    · by_cases h10 : k < 220
                      · exact castS (show 200 + (k - 200) = k by omega) (st_10 (k - 200) (by omega))
                      · by_cases h11 : k < 240
                        · exact castS (show 220 + (k - 220) = k by omega) (st_11 (k - 220) (by omega))
                        · by_cases h12 : k < 260
                          · exact castS (show 240 + (k - 240) = k by omega) (st_12 (k - 240) (by omega))
                          · by_cases h13 : k < 280
                            · exact castS (show 260 + (k - 260) = k by omega) (st_13 (k - 260) (by omega))
                            · exact castS (show 280 + (k - 280) = k by omega) (st_14 (k - 280) (by omega))

private lemma take_succ_eq (l : List ℕ) :
    ∀ k < l.length, l.take (k + 1) = l.take k ++ [l.getD k 0] := by
  induction l with
  | nil => intro k hk; simp at hk
  | cons a t ih =>
    intro k hk
    cases k with
    | zero => simp [List.getD]
    | succ k' =>
      simp only [List.length_cons] at hk
      simp only [List.take_succ_cons, List.getD_cons_succ, List.cons_append]
      congr 1
      exact ih k' (by omega)

private lemma seq301_len : seq301.length = 301 := by decide +kernel

private lemma terms_eq_take : ∀ k ≤ 300, OMA.S_oeis_a217606.terms k = seq301.take (k + 1)
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := terms_eq_take k (by omega)
    have hcs := check_step k (by omega)
    dsimp only [CheckStep] at hcs
    rcases hcs with ⟨hlast_lt, hq_lt, hlast12, hlast3, hq3, hqp_f, havg_f, hq_notmem, hnosm⟩
    set pref := seq301.take (k + 1)
    set last := seq301.getD k 0
    set q := seq301.getD (k + 1) 0
    have hlast_eq : pref.getLastD 0 = last := by
      have ht := take_succ_eq seq301 k (by rw [seq301_len]; omega)
      change pref = seq301.take k ++ [last] at ht
      rw [ht, List.getLastD_concat]
    have hqp : q.Prime := (isPrimeFast_iff q hq_lt).mp hqp_f
    have havgp : ((q + last) / 2).Prime := (isPrimeFast_iff ((q + last) / 2) (by omega)).mp havg_f
    set S : Set ℕ := {p : ℕ | p.Prime ∧ 3 < p ∧ p ∉ pref ∧ ((p + pref.getLastD 0) / 2).Prime}
    have hq_mem : q ∈ S := by
      refine ⟨hqp, hq3, hq_notmem, ?_⟩
      rw [hlast_eq]
      exact havgp
    have hinf_mem : sInf S ∈ S := Nat.sInf_mem ⟨q, hq_mem⟩
    have hinf_le : sInf S ≤ q := Nat.sInf_le hq_mem
    have hinf_eq : sInf S = q := by
      by_contra hne
      have hlt : sInf S < q := by omega
      rcases hinf_mem with ⟨hp, hp3, hpnot, hpavg⟩
      rw [hlast_eq] at hpavg
      have hm12 := mod12_of_adm hlast12 hlast3 hp hp3 hpavg
      have hq12 := mod12_of_adm hlast12 hlast3 hqp hq3 havgp
      have hj_lt : sInf S / 12 < q / 12 := by omega
      have hspec := noSmallerAdm_spec pref last (q / 12) hnosm (sInf S / 12) hj_lt
      have heq_m : 12 * (sInf S / 12) + 1 = sInf S := by omega
      rw [heq_m] at hspec
      exact hspec ⟨(isPrimeFast_iff (sInf S) (by omega)).mpr hp,
        (isPrimeFast_iff ((sInf S + last) / 2) (by omega)).mpr hpavg, hpnot⟩
    change OMA.S_oeis_a217606.terms k ++ [sInf {p : ℕ | p.Prime ∧ 3 < p ∧ p ∉ OMA.S_oeis_a217606.terms k ∧ ((p + (OMA.S_oeis_a217606.terms k).getLastD 0) / 2).Prime}] = seq301.take (k + 2)
    rw [ih]
    change pref ++ [sInf S] = seq301.take (k + 2)
    rw [hinf_eq]
    exact (take_succ_eq seq301 (k + 1) (by rw [seq301_len]; omega)).symm

private lemma seq301_prime_all : ∀ k < 301, seq301.getD k 0 < 10201 ∧ isPrimeFast (seq301.getD k 0) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a217606_R1_H1_R1.H1 := by
  intro k hk
  unfold OMA.S_oeis_a217606.a
  rw [terms_eq_take k hk]
  have ht := take_succ_eq seq301 k (by rw [seq301_len]; omega)
  rw [ht, List.getLastD_concat]
  have hp := seq301_prime_all k (by omega)
  exact (isPrimeFast_iff _ hp.1).mp hp.2
-- recheck after GitHub tree infra fault
