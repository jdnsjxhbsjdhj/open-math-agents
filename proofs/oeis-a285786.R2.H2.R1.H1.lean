import OMAReductions.R_oeis_a285786_R2_H2_R1

/-!
# Pocklington primality certificates for odd `n` in `(250, 550]` (`OEIS A285786`)

We prove `OMA.R_oeis_a285786_R2_H2_R1.H1` unconditionally by exhibiting, for each of the
150 odd integers `n ∈ (250, 550]`, an explicit prime `p ∈ (2 * (n - 1)^2, 2 * n^2]` whose
`5`-smooth part `F = 2^e2 * 3^e3 * 5^e5` of `p - 1` satisfies `F^2 > p`.

Each prime is verified purely in the Lean kernel via:
1. Structurally recursive modular exponentiation `powModAux` (fuel `20`, covering `p ≤ 2^20`).
2. Structurally recursive Euclidean coprimality checker `isCoprimeAux` (fuel `40`).
3. Pocklington soundness (`prime_of_checkPock`): if `d = p.minFac < p`, then for every
   active prime `q ∈ {2, 3, 5}`, the order of `a` in `(ZMod d)` satisfies `q^e_q ∣ d - 1`,
   forcing `F ≤ d - 1 < d` and contradicting `d^2 ≤ p < F^2`.
4. Conversion from a prime in `(2 * (n - 1)^2, 2 * n^2]` to a prime divisor of
   `Nat.choose (2 * n^2) (n^2)` via `exists_prime_in_interval_iff_dvd_centralBinom`.
-/

namespace OMA.R_oeis_a285786_R2_H2_R1_Proof

private def powModAux (base exp m acc : ℕ) : ℕ → ℕ
  | 0 => acc
  | k + 1 =>
    match Nat.beq exp 0 with
    | true => acc
    | false =>
      let acc' := match Nat.beq (exp % 2) 1 with
        | true => (acc * base) % m
        | false => acc
      powModAux ((base * base) % m) (exp / 2) m acc' k

private theorem powModAux_eq (base exp m acc k : ℕ)
    (hacc : acc < m) (hexp : exp < 2 ^ k) :
    powModAux base exp m acc k = (acc * base ^ exp) % m := by
  induction k generalizing base exp acc with
  | zero =>
    have he : exp = 0 := by omega
    subst he
    simp [powModAux, Nat.mod_eq_of_lt hacc]
  | succ k ih =>
    unfold powModAux
    by_cases h0 : Nat.beq exp 0 = true
    · rw [h0]
      have he : exp = 0 := Nat.eq_of_beq_eq_true h0
      subst he
      simp [Nat.mod_eq_of_lt hacc]
    · have h0f : Nat.beq exp 0 = false := Bool.eq_false_iff.mpr h0
      rw [h0f]
      dsimp only
      have hm : 0 < m := by omega
      have hexp' : exp / 2 < 2 ^ k := by
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      by_cases hodd : Nat.beq (exp % 2) 1 = true
      · rw [hodd]
        dsimp only
        have hmod1 : exp % 2 = 1 := Nat.eq_of_beq_eq_true hodd
        have hacc' : (acc * base) % m < m := Nat.mod_lt _ hm
        rw [ih ((base * base) % m) (exp / 2) ((acc * base) % m) hacc' hexp']
        rw [Nat.mul_mod ((acc * base) % m), Nat.mod_mod, ← Nat.mul_mod]
        rw [Nat.mul_mod (acc * base), ← Nat.pow_mod, ← Nat.mul_mod]
        congr 1
        have hdiv : exp = 1 + 2 * (exp / 2) := by omega
        calc acc * base * (base * base) ^ (exp / 2)
            = acc * (base ^ 1 * (base ^ 2) ^ (exp / 2)) := by ring
          _ = acc * (base ^ 1 * base ^ (2 * (exp / 2))) := by rw [← pow_mul]
          _ = acc * base ^ (1 + 2 * (exp / 2)) := by rw [← pow_add]
          _ = acc * base ^ exp := by rw [← hdiv]
      · have hoddf : Nat.beq (exp % 2) 1 = false := Bool.eq_false_iff.mpr hodd
        rw [hoddf]
        dsimp only
        have hmodne : exp % 2 ≠ 1 := fun h => hodd (Nat.beq_eq.mpr h)
        rw [ih ((base * base) % m) (exp / 2) acc hacc hexp']
        rw [Nat.mul_mod acc, ← Nat.pow_mod, ← Nat.mul_mod]
        congr 1
        have hdiv : exp = 2 * (exp / 2) := by omega
        calc acc * (base * base) ^ (exp / 2)
            = acc * (base ^ 2) ^ (exp / 2) := by ring
          _ = acc * base ^ (2 * (exp / 2)) := by rw [← pow_mul]
          _ = acc * base ^ exp := by rw [← hdiv]

private def powMod (base exp m : ℕ) : ℕ :=
  powModAux (base % m) exp m 1 20

private theorem powMod_eq (base exp m : ℕ) (hm : 1 < m) (hexp : exp < 1048576) :
    powMod base exp m = base ^ exp % m := by
  unfold powMod
  have hexp' : exp < 2 ^ 20 := by
    have : 2 ^ 20 = 1048576 := by norm_num
    omega
  rw [powModAux_eq (base % m) exp m 1 20 hm hexp', one_mul, ← Nat.pow_mod]

private def isCoprimeAux (a b : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 =>
    match Nat.beq a 0 with
    | true => Nat.beq b 1
    | false => isCoprimeAux (b % a) a k

private theorem coprime_of_isCoprimeAux (a b k : ℕ) (h : isCoprimeAux a b k = true) :
    Nat.Coprime a b := by
  induction k generalizing a b with
  | zero => simp [isCoprimeAux] at h
  | succ k ih =>
    unfold isCoprimeAux at h
    by_cases ha : Nat.beq a 0 = true
    · rw [ha] at h
      dsimp only at h
      have ha0 : a = 0 := Nat.eq_of_beq_eq_true ha
      have hb1 : b = 1 := Nat.eq_of_beq_eq_true h
      rw [ha0, hb1]
      exact (Nat.coprime_zero_left 1).mpr rfl
    · have haf : Nat.beq a 0 = false := Bool.eq_false_iff.mpr ha
      rw [haf] at h
      dsimp only at h
      have hc : Nat.Coprime (b % a) a := ih (b % a) a h
      rw [Nat.Coprime, Nat.gcd_rec]
      exact hc

private lemma prime_pow_dvd_of_dvd_of_not_dvd_div {q n o e : ℕ}
    (hq : q.Prime) (hn : n ≠ 0) (he_pos : 0 < e) (he : q ^ e ∣ n)
    (ho : o ∣ n) (hno : ¬ o ∣ n / q) :
    q ^ e ∣ o := by
  have ho_ne : o ≠ 0 := fun h => hn (by rw [h] at ho; exact zero_dvd_iff.mp ho)
  have hq_dvd_n : q ∣ n := dvd_trans (dvd_pow_self q (by omega : e ≠ 0)) he
  have ht_eq : n = q * (n / q) := (Nat.mul_div_cancel' hq_dvd_n).symm
  have ht_ne : n / q ≠ 0 := fun h => hn (by rw [ht_eq, h, mul_zero])
  by_contra hnq
  apply hno
  rw [← Nat.factorization_le_iff_dvd ho_ne ht_ne, Finsupp.le_def]
  intro r
  have hn_fac : n.factorization r = q.factorization r + (n / q).factorization r := by
    conv_lhs => rw [ht_eq]
    rw [Nat.factorization_mul hq.ne_zero ht_ne, Finsupp.add_apply]
  by_cases hr : r = q
  · subst hr
    have hlt : o.factorization r < e := by
      by_contra hge
      push_neg at hge
      exact hnq ((hq.pow_dvd_iff_le_factorization ho_ne).mpr hge)
    have hle : e ≤ n.factorization r :=
      (hq.pow_dvd_iff_le_factorization hn).mp he
    rw [hq.factorization_self] at hn_fac
    omega
  · have hle : o.factorization r ≤ n.factorization r :=
      (Nat.factorization_le_iff_dvd ho_ne hn).mpr ho r
    have hqf : q.factorization r = 0 := by
      rw [hq.factorization, Finsupp.single_apply, if_neg (Ne.symm hr)]
    omega

private lemma prime_pow_dvd_pred_of_witness {p d a q e : ℕ}
    (hp : 1 < p) (hp_hi : p ≤ 1048576)
    (hd : d.Prime) (hdp : d ∣ p)
    (hq : q.Prime) (he_pos : 0 < e) (he : q ^ e ∣ p - 1)
    (h1 : powMod a (p - 1) p = 1)
    (h2 : isCoprimeAux (powMod a ((p - 1) / q) p - 1) p 40 = true) :
    q ^ e ∣ d - 1 := by
  haveI : Fact d.Prime := ⟨hd⟩
  let x : ZMod d := (a : ZMod d)
  have h1' : a ^ (p - 1) % p = 1 := by
    rw [← powMod_eq a (p - 1) p hp (by omega)]
    exact h1
  have hx_pow : x ^ (p - 1) = 1 := by
    have hmod_d : a ^ (p - 1) % d = 1 % d := by
      have hmod_p : a ^ (p - 1) ≡ 1 [MOD p] := by
        rw [Nat.ModEq, h1', Nat.mod_eq_of_lt hp]
      exact hmod_p.of_dvd hdp
    have hcast : ((a ^ (p - 1) : ℕ) : ZMod d) = (1 : ZMod d) := by
      rw [← ZMod.natCast_mod, hmod_d, ZMod.natCast_mod]
      exact Nat.cast_one
    simpa [x] using hcast
  have hx_ne : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_pow (by omega : p - 1 ≠ 0)] at hx_pow
    exact zero_ne_one hx_pow
  have hx_fermat : x ^ (d - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx_ne
  set r := powMod a ((p - 1) / q) p with hr_def
  have hcop : Nat.Coprime (r - 1) p := coprime_of_isCoprimeAux _ _ 40 h2
  have hr_ge2 : 2 ≤ r := by
    by_contra hlt
    have hr0 : r - 1 = 0 := by omega
    rw [hr0, Nat.coprime_zero_left] at hcop
    omega
  have hr_eq : a ^ ((p - 1) / q) % p = r := by
    rw [hr_def, powMod_eq a ((p - 1) / q) p hp
      (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
  have hx_ne_one : x ^ ((p - 1) / q) ≠ 1 := by
    intro heq
    have hmod : a ^ ((p - 1) / q) ≡ r [MOD p] := by
      have hr_lt : r < p := by rw [← hr_eq]; exact Nat.mod_lt _ (by omega)
      rw [Nat.ModEq, hr_eq, Nat.mod_eq_of_lt hr_lt]
    have hcast : ((r : ℕ) : ZMod d) = x ^ ((p - 1) / q) := by
      have hmd : a ^ ((p - 1) / q) % d = r % d := hmod.of_dvd hdp
      calc ((r : ℕ) : ZMod d)
          = ((r % d : ℕ) : ZMod d) := (ZMod.natCast_mod r d).symm
        _ = ((a ^ ((p - 1) / q) % d : ℕ) : ZMod d) := by rw [← hmd]
        _ = ((a ^ ((p - 1) / q) : ℕ) : ZMod d) := ZMod.natCast_mod _ _
        _ = x ^ ((p - 1) / q) := by push_cast [x]; rfl
    rw [heq] at hcast
    have hr1_eq : r = (r - 1) + 1 := by omega
    have hz : ((r - 1 : ℕ) : ZMod d) = 0 := by
      rw [hr1_eq, Nat.cast_add, Nat.cast_one] at hcast
      simpa using hcast
    have hd_dvd_r1 : d ∣ r - 1 := (ZMod.natCast_eq_zero_iff (r - 1) d).mp hz
    have hd_dvd_gcd : d ∣ Nat.gcd (r - 1) p := Nat.dvd_gcd hd_dvd_r1 hdp
    rw [hcop] at hd_dvd_gcd
    have hd_le1 : d ≤ 1 := Nat.le_of_dvd (by decide) hd_dvd_gcd
    have hd_ge2 : 2 ≤ d := hd.two_le
    omega
  have ho_dvd_pm1 : orderOf x ∣ p - 1 := orderOf_dvd_of_pow_eq_one hx_pow
  have ho_dvd_dm1 : orderOf x ∣ d - 1 := orderOf_dvd_of_pow_eq_one hx_fermat
  have ho_ndvd : ¬ orderOf x ∣ (p - 1) / q := fun hdvd =>
    hx_ne_one (orderOf_dvd_iff_pow_eq_one.mp hdvd)
  exact dvd_trans
    (prime_pow_dvd_of_dvd_of_not_dvd_div hq (by omega) he_pos he ho_dvd_pm1 ho_ndvd)
    ho_dvd_dm1

private def checkPock (p a e2 e3 e5 : ℕ) : Bool :=
  let F := 2 ^ e2 * 3 ^ e3 * 5 ^ e5
  Nat.ble 2 p &&
  Nat.ble p 1048576 &&
  Nat.beq ((p - 1) % F) 0 &&
  Nat.ble (p + 1) (F * F) &&
  Nat.beq (powMod a (p - 1) p) 1 &&
  (Nat.beq e2 0 || isCoprimeAux (powMod a ((p - 1) / 2) p - 1) p 40) &&
  (Nat.beq e3 0 || isCoprimeAux (powMod a ((p - 1) / 3) p - 1) p 40) &&
  (Nat.beq e5 0 || isCoprimeAux (powMod a ((p - 1) / 5) p - 1) p 40)

private theorem prime_of_checkPock {p a e2 e3 e5 : ℕ}
    (h : checkPock p a e2 e3 e5 = true) :
    Nat.Prime p := by
  simp only [checkPock, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hp2, hp_hi⟩, hFmod⟩, hp_lt_FF⟩, hpow1⟩, hc2⟩, hc3⟩, hc5⟩ := h
  by_contra hnp
  let d := p.minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ p := Nat.minFac_dvd p
  have hd_sq : d ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hF_dvd : 2 ^ e2 * 3 ^ e3 * 5 ^ e5 ∣ p - 1 := Nat.dvd_of_mod_eq_zero hFmod
  have h2_dvd : 2 ^ e2 ∣ d - 1 := by
    rcases Nat.eq_zero_or_pos e2 with rfl | hpos
    · simp
    · exact prime_pow_dvd_pred_of_witness (by omega) hp_hi hd hd_dvd Nat.prime_two hpos
        (dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hF_dvd) hpow1
        (hc2.resolve_left (by omega))
  have h3_dvd : 3 ^ e3 ∣ d - 1 := by
    rcases Nat.eq_zero_or_pos e3 with rfl | hpos
    · simp
    · exact prime_pow_dvd_pred_of_witness (by omega) hp_hi hd hd_dvd Nat.prime_three hpos
        (dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hF_dvd) hpow1
        (hc3.resolve_left (by omega))
  have h5_dvd : 5 ^ e5 ∣ d - 1 := by
    rcases Nat.eq_zero_or_pos e5 with rfl | hpos
    · simp
    · exact prime_pow_dvd_pred_of_witness (by omega) hp_hi hd hd_dvd (by decide) hpos
        (dvd_trans (dvd_mul_left _ _) hF_dvd) hpow1
        (hc5.resolve_left (by omega))
  have hcop23 : Nat.Coprime (2 ^ e2) (3 ^ e3) := (by decide : Nat.Coprime 2 3).pow e2 e3
  have hcop23_5 : Nat.Coprime (2 ^ e2 * 3 ^ e3) (5 ^ e5) :=
    ((by decide : Nat.Coprime 2 5).pow e2 e5).mul_left
      ((by decide : Nat.Coprime 3 5).pow e3 e5)
  have hF_dvd_d : 2 ^ e2 * 3 ^ e3 * 5 ^ e5 ∣ d - 1 :=
    hcop23_5.mul_dvd_of_dvd_of_dvd (hcop23.mul_dvd_of_dvd_of_dvd h2_dvd h3_dvd) h5_dvd
  have hd_ge2 : 2 ≤ d := hd.two_le
  have hF_le : 2 ^ e2 * 3 ^ e3 * 5 ^ e5 ≤ d - 1 :=
    Nat.le_of_dvd (by omega) hF_dvd_d
  have hF_sq : (2 ^ e2 * 3 ^ e3 * 5 ^ e5) * (2 ^ e2 * 3 ^ e3 * 5 ^ e5) ≤ (d - 1) * (d - 1) :=
    Nat.mul_le_mul hF_le hF_le
  have hd_lt : (d - 1) * (d - 1) < d * d := Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  have hd_sq' : d * d ≤ p := by simpa [pow_two] using hd_sq
  omega

private def checkEntry (n p a e2 e3 e5 : ℕ) : Bool :=
  Nat.ble (2 * (n - 1) ^ 2 + 1) p &&
  Nat.ble p (2 * n ^ 2) &&
  checkPock p a e2 e3 e5

private theorem exists_prime_of_checkEntry {n p a e2 e3 e5 : ℕ}
    (h : checkEntry n p a e2 e3 e5 = true) :
    ∃ p : ℕ, Nat.Prime p ∧ 2 * (n - 1) ^ 2 < p ∧ p ≤ 2 * n ^ 2 := by
  simp only [checkEntry, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨hlo, hhi⟩, hpock⟩ := h
  exact ⟨p, prime_of_checkPock hpock, by omega, hhi⟩

private def checkChunk (start : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (p, a, e2, e3, e5) :: rest =>
    checkEntry start p a e2 e3 e5 && checkChunk (start + 2) rest

private theorem exists_prime_of_checkChunk (start : ℕ) (cs : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (h : checkChunk start cs = true)
    {n : ℕ} (hlo : start ≤ n) (hhi : n < start + 2 * cs.length) (hpar : n % 2 = start % 2) :
    ∃ p : ℕ, Nat.Prime p ∧ 2 * (n - 1) ^ 2 < p ∧ p ≤ 2 * n ^ 2 := by
  induction cs generalizing start with
  | nil => simp at hhi; omega
  | cons hd tl ih =>
    obtain ⟨p, a, e2, e3, e5⟩ := hd
    simp only [checkChunk, Bool.and_eq_true] at h
    by_cases heq : n = start
    · subst heq
      exact exists_prime_of_checkEntry h.1
    · exact ih (start + 2) h.2 (by omega) (by simp at hhi; omega) (by omega)

private def chunk0 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (125441, 3, 9, 0, 1),
  (127819, 2, 1, 5, 0),
  (129277, 2, 2, 5, 0),
  (131501, 2, 2, 0, 3),
  (133633, 7, 9, 2, 0),
  (136193, 3, 10, 0, 0),
  (138241, 7, 10, 3, 1),
  (139483, 2, 1, 5, 0),
  (141697, 10, 7, 3, 0),
  (143873, 3, 9, 0, 0),
  (146801, 3, 4, 0, 2),
  (148609, 7, 7, 3, 0),
  (150401, 6, 7, 0, 2),
  (153089, 3, 9, 0, 0),
  (155501, 2, 2, 0, 3)
]

private def chunk1 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (156979, 3, 1, 5, 0),
  (159233, 3, 9, 0, 0),
  (161839, 3, 1, 7, 0),
  (163841, 3, 15, 0, 1),
  (166657, 10, 8, 1, 0),
  (168449, 3, 9, 0, 0),
  (171251, 2, 1, 0, 4),
  (173501, 2, 2, 0, 3),
  (176129, 3, 12, 0, 0),
  (178417, 5, 4, 3, 0),
  (180307, 2, 1, 5, 0),
  (182593, 5, 6, 2, 0),
  (185167, 5, 1, 6, 0),
  (188417, 3, 13, 0, 0),
  (190027, 2, 1, 5, 0)
]

private def chunk2 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (193051, 2, 1, 3, 2),
  (195697, 5, 4, 4, 0),
  (197803, 2, 1, 5, 0),
  (199873, 13, 6, 2, 0),
  (202753, 10, 11, 2, 0),
  (206081, 3, 8, 0, 1),
  (207523, 2, 1, 5, 0),
  (209953, 10, 5, 8, 0),
  (212869, 2, 2, 6, 0),
  (215681, 6, 7, 0, 1),
  (219001, 11, 3, 1, 3),
  (220673, 3, 9, 0, 0),
  (223361, 3, 7, 0, 1),
  (226817, 3, 9, 0, 0),
  (229601, 3, 5, 0, 2)
]

private def chunk3 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (231823, 3, 1, 7, 0),
  (235009, 13, 9, 3, 0),
  (238001, 3, 4, 0, 3),
  (240641, 3, 10, 0, 1),
  (243487, 3, 1, 6, 0),
  (246251, 2, 1, 0, 4),
  (248257, 5, 6, 2, 0),
  (251393, 3, 9, 0, 0),
  (253601, 3, 5, 0, 2),
  (257501, 2, 2, 0, 4),
  (260609, 3, 9, 0, 0),
  (263201, 3, 5, 0, 2),
  (265249, 7, 5, 3, 0),
  (268993, 5, 6, 2, 0),
  (271501, 6, 2, 1, 3)
]

private def chunk4 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (274177, 5, 8, 2, 0),
  (277601, 3, 5, 0, 2),
  (280001, 3, 6, 0, 4),
  (282881, 3, 8, 0, 1),
  (286721, 3, 13, 0, 1),
  (289001, 3, 3, 0, 3),
  (292573, 2, 2, 5, 0),
  (295937, 3, 10, 0, 0),
  (298369, 19, 7, 2, 0),
  (302593, 5, 9, 1, 0),
  (304723, 2, 1, 6, 0),
  (307639, 3, 1, 6, 0),
  (311681, 3, 7, 0, 1),
  (314113, 5, 8, 1, 0),
  (317089, 17, 5, 3, 0)
]

private def chunk5 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (320513, 3, 10, 0, 0),
  (324097, 10, 9, 1, 0),
  (326657, 3, 10, 0, 0),
  (329729, 3, 11, 0, 0),
  (333397, 2, 2, 5, 0),
  (336251, 2, 1, 0, 4),
  (340481, 3, 9, 0, 1),
  (344321, 3, 8, 0, 1),
  (347201, 6, 6, 0, 2),
  (350731, 2, 1, 4, 1),
  (354401, 3, 5, 0, 2),
  (357377, 3, 10, 0, 0),
  (361001, 3, 3, 0, 3),
  (363043, 3, 1, 7, 0),
  (366593, 3, 11, 0, 0)
]

private def chunk6 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (370009, 7, 3, 4, 0),
  (374977, 5, 6, 3, 0),
  (377137, 5, 4, 5, 0),
  (380929, 7, 12, 1, 0),
  (385001, 3, 3, 0, 4),
  (388481, 6, 7, 0, 1),
  (391717, 2, 2, 5, 0),
  (395119, 3, 1, 6, 0),
  (399493, 7, 2, 6, 0),
  (403001, 3, 3, 0, 3),
  (406501, 2, 2, 1, 3),
  (410401, 11, 5, 3, 2),
  (413251, 2, 1, 1, 3),
  (416989, 2, 2, 6, 0),
  (420097, 5, 8, 1, 0)
]

private def chunk7 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (424001, 3, 6, 0, 3),
  (428033, 3, 11, 0, 0),
  (431617, 5, 9, 1, 0),
  (434593, 5, 5, 3, 0),
  (438401, 6, 7, 0, 2),
  (441937, 5, 4, 4, 0),
  (446041, 11, 3, 3, 1),
  (450817, 7, 8, 1, 0),
  (453889, 11, 8, 2, 0),
  (457001, 3, 3, 0, 3),
  (462401, 3, 6, 0, 2),
  (464897, 3, 11, 0, 0),
  (469153, 7, 5, 4, 0),
  (472393, 5, 3, 10, 0),
  (478001, 3, 4, 0, 3)
]

private def chunk8 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (481001, 3, 3, 0, 3),
  (485029, 2, 2, 5, 0),
  (490001, 3, 4, 0, 4),
  (493001, 3, 3, 0, 3),
  (497501, 2, 2, 0, 4),
  (502001, 3, 4, 0, 3),
  (505927, 3, 1, 6, 0),
  (509441, 3, 9, 0, 1),
  (514049, 3, 11, 0, 0),
  (516251, 2, 1, 0, 4),
  (521251, 2, 1, 1, 4),
  (524801, 3, 9, 0, 2),
  (529153, 5, 8, 1, 0),
  (532993, 7, 9, 1, 0),
  (538001, 3, 4, 0, 3)
]

private def chunk9 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (541001, 3, 3, 0, 3),
  (545617, 15, 4, 4, 0),
  (549667, 5, 1, 6, 0),
  (553601, 6, 7, 0, 2),
  (558401, 3, 6, 0, 2),
  (562789, 2, 2, 6, 0),
  (566273, 3, 10, 0, 0),
  (572417, 3, 10, 0, 0),
  (575489, 3, 11, 0, 0),
  (580001, 3, 5, 0, 4),
  (585217, 10, 9, 2, 0),
  (589601, 3, 5, 0, 2),
  (592897, 5, 10, 1, 0),
  (597761, 3, 8, 0, 1),
  (602501, 2, 2, 0, 4)
]

private theorem ok0 : checkChunk 251 chunk0 = true := by rfl
private theorem ok1 : checkChunk 281 chunk1 = true := by rfl
private theorem ok2 : checkChunk 311 chunk2 = true := by rfl
private theorem ok3 : checkChunk 341 chunk3 = true := by rfl
private theorem ok4 : checkChunk 371 chunk4 = true := by rfl
private theorem ok5 : checkChunk 401 chunk5 = true := by rfl
private theorem ok6 : checkChunk 431 chunk6 = true := by rfl
private theorem ok7 : checkChunk 461 chunk7 = true := by rfl
private theorem ok8 : checkChunk 491 chunk8 = true := by rfl
private theorem ok9 : checkChunk 521 chunk9 = true := by rfl

private theorem exists_prime_odd_251_550 {n : ℕ} (hlo : 250 < n) (hhi : n ≤ 550) (hodd : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ 2 * (n - 1) ^ 2 < p ∧ p ≤ 2 * n ^ 2 := by
  have hpar : n % 2 = 1 := Nat.odd_iff.mp hodd
  by_cases h0 : n < 281
  · exact exists_prime_of_checkChunk 251 chunk0 ok0 (by omega)
      (by rw [show chunk0.length = 15 from rfl]; omega) (by omega)
  · by_cases h1 : n < 311
    · exact exists_prime_of_checkChunk 281 chunk1 ok1 (by omega)
        (by rw [show chunk1.length = 15 from rfl]; omega) (by omega)
    · by_cases h2 : n < 341
      · exact exists_prime_of_checkChunk 311 chunk2 ok2 (by omega)
          (by rw [show chunk2.length = 15 from rfl]; omega) (by omega)
      · by_cases h3 : n < 371
        · exact exists_prime_of_checkChunk 341 chunk3 ok3 (by omega)
            (by rw [show chunk3.length = 15 from rfl]; omega) (by omega)
        · by_cases h4 : n < 401
          · exact exists_prime_of_checkChunk 371 chunk4 ok4 (by omega)
              (by rw [show chunk4.length = 15 from rfl]; omega) (by omega)
          · by_cases h5 : n < 431
            · exact exists_prime_of_checkChunk 401 chunk5 ok5 (by omega)
                (by rw [show chunk5.length = 15 from rfl]; omega) (by omega)
            · by_cases h6 : n < 461
              · exact exists_prime_of_checkChunk 431 chunk6 ok6 (by omega)
                  (by rw [show chunk6.length = 15 from rfl]; omega) (by omega)
              · by_cases h7 : n < 491
                · exact exists_prime_of_checkChunk 461 chunk7 ok7 (by omega)
                    (by rw [show chunk7.length = 15 from rfl]; omega) (by omega)
                · by_cases h8 : n < 521
                  · exact exists_prime_of_checkChunk 491 chunk8 ok8 (by omega)
                      (by rw [show chunk8.length = 15 from rfl]; omega) (by omega)
                  · exact exists_prime_of_checkChunk 521 chunk9 ok9 (by omega)
                      (by rw [show chunk9.length = 15 from rfl]; omega) (by omega)

end OMA.R_oeis_a285786_R2_H2_R1_Proof

theorem OMA.solution : OMA.R_oeis_a285786_R2_H2_R1.H1 := by
  intro n hlo hhi hodd _ _
  exact (OMA.R_oeis_a285786_R2.exists_prime_in_interval_iff_dvd_centralBinom (by omega)).mp
    (OMA.R_oeis_a285786_R2_H2_R1_Proof.exists_prime_odd_251_550 hlo hhi hodd)
