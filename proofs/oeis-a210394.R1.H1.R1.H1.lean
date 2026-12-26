import OMAReductions.R_oeis_a210394_R1_H1_R1

/-!
A210394. Credit: @Falcury. We compute the least admissible moduli for n = 1..309,
including the strict upper bound for n > 1 in Zhi-Wei Sun, On functions taking
only prime values, Conjecture 1.4(i) and Remark 1.6 (arXiv:1202.6589).
The first 225 values agree with https://oeis.org/A210394/b210394.txt.
The reduction and elementary lemmas are due to @perturbedmuffin, the split at
304 to @walterreade. Prime enumeration adapts my A214196 certificate.

Multiply the factorial gaps 32 consecutive factors at a time by pairing the
extremes. For a candidate p above the preceding prime sum, all earlier
factorials have nonzero residues. We check disjointness between residues r
and complements p-r by reducing both sets modulo an auxiliary base. A false
collision can only cause this check to fail, never an incorrect acceptance.

Each row starts with a 16-bit base. There is then one 20-bit certificate
for each smaller modulus above the preceding sum in increasing order.
Low and high 10-bit fields give a pair of earlier indices with sum divisible
by that modulus, or a factor and zero for divisibility of both last terms.
The answer table itself is the six-bit gap function below.
-/

namespace OMA.FactorialPrimeSums

open OMA.S_oeis_a210394 OMA.R_oeis_a210394_R1

private def trialPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (n.sqrt + 1)).all (fun d => decide (d < 2 ∨ n % d ≠ 0))

private theorem trialPrime_iff (n : ℕ) : trialPrime n = true ↔ n.Prime := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun d hd hs hdvd => ?_⟩
    rcases h d (by omega) with hl | hnd
    · omega
    · exact hnd (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun d hd => or_iff_not_imp_left.mpr (fun hl hmod => ?_)⟩
    exact h d (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hmod)

private def primeBool (r : ℕ) : Bool :=
  if r ≤ 540 then trialPrime r else decide (Nat.gcd r (Nat.factorial 540) = 1)

private theorem primeBool_iff {r : ℕ} (hr : r < 291600) : primeBool r = true ↔ r.Prime := by
  unfold primeBool
  split
  · exact trialPrime_iff r
  · rename_i hbig
    rw [decide_eq_true_eq]
    constructor
    · intro hg
      by_contra hnp
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < r) hnp
      have hm : r.minFac ≤ 540 := by
        by_contra! hl
        have := Nat.mul_le_mul hl hl
        rw [pow_two] at hsq
        omega
      have hfac := Nat.dvd_factorial (Nat.minFac_pos r) hm
      have hdiv := Nat.dvd_gcd (Nat.minFac_dvd r) hfac
      rw [hg] at hdiv
      have := (Nat.minFac_prime (by omega : r ≠ 1)).two_le
      have := Nat.le_of_dvd one_pos hdiv
      omega
    · intro hp
      apply Nat.Coprime.gcd_eq_one
      rw [Nat.Prime.coprime_iff_not_dvd hp, hp.dvd_factorial]
      omega

private def Tp : ℕ := 0x7f703f681fac0fc207db03e981f3c0f9a07c903e181eec0f6a079f03ce81e340f16077903b981db40ec2075703aa81d440e9e074b03a281cdc0e4e071f038981c240dfa06fb037b81bc40dbe06d9036981b340d8a06bb035c81ab40d4606a1034e81a140d06067f033c819940cb606550329819340c9206470320818f40c5e062b03118187c0c2e061103068181c0bf605f302f38176c0baa05d102e78172c0b9205bf02d9816b40b5605a702cf816640b2a059302c7816040aee056502ae8155c0aa2052f02948149c0a360517028a814440a1605090281813fc09fa04eb027081354099e04cd026381304097a04b102548128c093a049302458120408fe046902318117408aa044f0224811140886043f02168109c084a041b020c8103c0812040701fe80fec07ea03f101f280f7c07ae03d101e580f1c077203b301d680ea40742039701c780e2c06ee037301b880db406be035b01ac80d54068e033d019d80cdc066a032b019480c7406260305018080be405ea02ef017380b8c05ba02d7016780b14057a02b3015580a9405420295014980a34050e02830140809dc04d6026901328097c04b2025701288092c0482023b011c808cc045a0223010e8082c041201fd00fb807cc03d601e700ef8074c039e01cd00e480704037601b700d8806bc034a01a300cc80644031a018500bf805ec02ea016f00b38058402ba015b00a88052c027a0139009b804cc024a011b008c80454021e010d00838040401f600f10077803a401ca00e3006f8034c018e00c50060802fc016a00b300568029c0146009d004b80254011600890041801fc00e2006d00358019c00ca0061002c8014c009e004900238010c007a003b001a800bc0056002900128007c003a0017000980044001a000b00038001400060002

private def T (i : ℕ) : ℕ := (Tp >>> (17 * i)) % 131072

private def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, c, e => decide (c = e)
  | f + 1, n, c, e =>
    if primeBool n then decide (T c = n) && scan f (n + 1) (c + 1) e
    else scan f (n + 1) c e

private def Pref (n : ℕ) : Prop := ∀ m < n, m.Prime → T (Nat.count Nat.Prime m) = m

private theorem scan_sound : ∀ (f n c e : ℕ), Pref n → Nat.count Nat.Prime n = c →
    n + f ≤ 291600 → scan f n c e = true → Pref (n + f) ∧ Nat.count Nat.Prime (n + f) = e
  | 0, n, c, e, hp, hc, _, h => by
    simp only [scan, decide_eq_true_eq] at h
    exact ⟨hp, by simpa using hc.trans h⟩
  | f + 1, n, c, e, hp, hc, hb, h => by
    have hn : n < 291600 := by omega
    unfold scan at h
    split at h
    · rename_i hpb
      have hpr := (primeBool_iff hn).mp hpb
      rw [Bool.and_eq_true, decide_eq_true_eq] at h
      have hc' : Nat.count Nat.Prime (n + 1) = c + 1 := by
        rw [Nat.count_succ, if_pos hpr, hc]
      have hp' : Pref (n + 1) := by
        intro m hm hmp
        by_cases hmn : m < n
        · exact hp m hmn hmp
        · have : m = n := by omega
          subst this
          rw [hc]; exact h.1
      have := scan_sound f (n + 1) (c + 1) e hp' hc' (by omega) h.2
      rw [show n + (f + 1) = n + 1 + f by omega]
      exact this
    · rename_i hpb
      have hnp : ¬ n.Prime := fun hpr => hpb ((primeBool_iff hn).mpr hpr)
      have hc' : Nat.count Nat.Prime (n + 1) = c := by
        rw [Nat.count_succ, if_neg hnp, hc, add_zero]
      have hp' : Pref (n + 1) := by
        intro m hm hmp
        by_cases hmn : m < n
        · exact hp m hmn hmp
        · have : m = n := by omega
          subst this
          exact absurd hmp hnp
      have := scan_sound f (n + 1) c e hp' hc' (by omega) h
      rw [show n + (f + 1) = n + 1 + f by omega]
      exact this

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blk0 : scan 2048 0 0 309 = true := by decide +kernel
private theorem pref0 : Pref 0 := fun m hm => absurd hm (Nat.not_lt_zero m)

private theorem prefAll : Pref 2048 ∧ Nat.count Nat.Prime 2048 = 309 := by
  have s0 : Pref 0 ∧ Nat.count Nat.Prime 0 = 0 := ⟨pref0, Nat.count_zero _⟩
  have s1 := scan_sound 2048 0 0 309 s0.1 s0.2 (by norm_num) blk0
  exact s1

private theorem nth_eq {i : ℕ} (hi : i < 309) : Nat.nth Nat.Prime i = T i := by
  have hcount : i < Nat.count Nat.Prime 2048 := by rw [prefAll.2]; omega
  have hlt := Nat.nth_lt_of_lt_count hcount
  have hpr := Nat.prime_nth_prime i
  have hc := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i
  have := prefAll.1 _ hlt hpr
  rw [hc] at this
  exact this.symm

private def s : ℕ → ℕ
  | 0 => 0
  | k + 1 => s k + T k

private def groupProd (a : ℕ) : ℕ :=
  let x := a * (a + 31)
  ((((x * (x + 30)) * ((x + 58) * (x + 84))) * (((x + 108) * (x + 130)) * ((x + 150) * (x + 168)))) * ((((x + 184) * (x + 198)) * ((x + 210) * (x + 220))) * (((x + 228) * (x + 234)) * ((x + 238) * (x + 240)))))

private def multi (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => multi a k * groupProd (a + 32 * k)

private def interval (a w : ℕ) : ℕ :=
  multi a (w / 32) * (a + 32 * (w / 32)).ascFactorial (w % 32)

private def step (k : ℕ) : ℕ := interval (s k + 1) (T k)

private def res (p : ℕ) : ℕ → ℕ
  | 0 => 1 % p
  | k + 1 => res p k * step k % p

private def mask (p base : ℕ) (neg : Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let r := res p (k + 1)
    mask p base neg k ||| (1 <<< ((if neg then p - r else r) % base))

private def reject (n m code : ℕ) : Bool :=
  let d := code % 1024
  let j := code / 1024
  if j = 0 then
    let b := m / d
    let t := if b = d then 2 * b else b
    decide (0 < d ∧ d < t ∧ t ≤ s n ∧ d * b = m)
  else decide (0 < d ∧ d < j ∧ j ≤ n ∧ (res m d + res m j) % m = 0)

private def failures (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | l + 1, z => reject n (s n + l + 1) ((z >>> (20 * l)) % 1048576) && failures n l z

private def certify (k p z : ℕ) : Bool :=
  let base := z % 65536
  decide (s k < p ∧ p < s (k + 1) ∧ p < 291600) && primeBool p &&
    decide (mask p base false k &&& mask p base true k = 0) && failures k (p - s k - 1) (z >>> 16)

/-- The gap after the preceding prime sum, in six-bit fields from n = 1 onward. -/
def gap (n : ℕ) : ℕ :=
  (0x41501540481523c204c05434c1420444c23682481423c225c2524423c20420c235e3420440da0dc2c48420421c40c21d83562501c21540660463443420c83480423d44c604c7d404e0420425ce1464543c6dcc1c65d0b4c2442521cc0442d82460489461c80c23480540c466004864a2440c61444440c42ca2e20cc2ca3c42500d01481500d615e65e1cc0462c20441440c61c415404614a1d80460c40424cc5d60cc0c82c21480ca0ce3c21542425440d22c255414a0de3cc2c43ca35214824205e04c0c274214a14234224a1422d40440423420440c61c20c20c20c20c20c20422420c2042042 >>> (6 * (n - 1))) % 64

def candidate (n : ℕ) : ℕ := s (n - 1) + gap n

private def checkRows : ℕ → List ℕ → Bool
  | _, [] => true
  | k, z :: zs =>
    certify k (candidate (k + 1)) z && decide (gap (k + 1) ≤ 55 ∧
      (gap (k + 1) = 55 ↔ k + 1 = 200)) && checkRows (k + 1) zs

private theorem groupProd_eq (a : ℕ) : groupProd a = a.ascFactorial 32 := by
  have h1 : a * (a + 31) + 30 = (a + 1) * (a + 30) := by ring
  have h2 : a * (a + 31) + 58 = (a + 2) * (a + 29) := by ring
  have h3 : a * (a + 31) + 84 = (a + 3) * (a + 28) := by ring
  have h4 : a * (a + 31) + 108 = (a + 4) * (a + 27) := by ring
  have h5 : a * (a + 31) + 130 = (a + 5) * (a + 26) := by ring
  have h6 : a * (a + 31) + 150 = (a + 6) * (a + 25) := by ring
  have h7 : a * (a + 31) + 168 = (a + 7) * (a + 24) := by ring
  have h8 : a * (a + 31) + 184 = (a + 8) * (a + 23) := by ring
  have h9 : a * (a + 31) + 198 = (a + 9) * (a + 22) := by ring
  have h10 : a * (a + 31) + 210 = (a + 10) * (a + 21) := by ring
  have h11 : a * (a + 31) + 220 = (a + 11) * (a + 20) := by ring
  have h12 : a * (a + 31) + 228 = (a + 12) * (a + 19) := by ring
  have h13 : a * (a + 31) + 234 = (a + 13) * (a + 18) := by ring
  have h14 : a * (a + 31) + 238 = (a + 14) * (a + 17) := by ring
  have h15 : a * (a + 31) + 240 = (a + 15) * (a + 16) := by ring
  simp only [groupProd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    Nat.ascFactorial_succ, Nat.ascFactorial_zero, Nat.add_zero, Nat.mul_one]
  ac_rfl

private theorem multi_eq (a k : ℕ) : multi a k = a.ascFactorial (32 * k) := by
  induction k with
  | zero => simp [multi]
  | succ k ih =>
    rw [multi, ih, groupProd_eq, Nat.ascFactorial_mul_ascFactorial, Nat.mul_succ]

private theorem interval_eq (a w : ℕ) : interval a w = a.ascFactorial w := by
  rw [interval, multi_eq, Nat.ascFactorial_mul_ascFactorial, Nat.div_add_mod]

private theorem s_eq {i : ℕ} (hi : i ≤ 309) : s i = S i := by
  induction i with
  | zero => simp [s, S]
  | succ i ih =>
    rw [s, ih (by omega), ← nth_eq (by omega : i < 309)]
    simp [S, Finset.sum_range_succ]

private theorem res_eq (p k : ℕ) : res p k = (s k).factorial % p := by
  induction k with
  | zero => simp [res, s]
  | succ k ih =>
    rw [res, ih, Nat.mod_mul_mod, step, interval_eq, Nat.factorial_mul_ascFactorial, s]

private theorem member_bit (p base : ℕ) (neg : Bool) {i k : ℕ} (hi : 0 < i) (hik : i ≤ k) :
    (mask p base neg k).testBit ((if neg then p - res p i else res p i) % base) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [mask, Nat.testBit_or, Bool.or_eq_true]
    rcases Nat.eq_or_lt_of_le hik with rfl | hl
    · right
      simp [Nat.testBit_shiftLeft]
    · exact Or.inl (ih (by omega))

private theorem two_dvd_fac {d t k : ℕ} (hd : 0 < d) (hlt : d < t) (hk : t ≤ k) :
    d * t ∣ k.factorial := by
  apply dvd_trans _ (Nat.factorial_dvd_factorial hk)
  cases t with
  | zero => omega
  | succ t =>
    rw [Nat.factorial_succ, Nat.mul_comm d]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_factorial hd (by omega))

private theorem reject_sound {k m z : ℕ} (hk : k < 309) (h1 : 0 < k)
    (hu : m ≤ S (k + 1)) (h : reject k m z = true) : ¬ IsAdmissible (k + 1) m := by
  let d := z % 1024
  let j := z / 1024
  let b := m / d
  let t := if b = d then 2 * b else b
  by_cases hj : j = 0
  · have hd : 0 < d ∧ d < t ∧ t ≤ s k ∧ d * b = m := by
      simpa only [reject, show z / 1024 = 0 from hj, if_true, decide_eq_true_eq] using h
    have hbt : b ∣ t := by
      dsimp [t]
      split
      · exact dvd_mul_left _ _
      · exact dvd_refl _
    apply not_adm_of_dvd_pred (by omega) hu
    rw [Nat.add_sub_cancel, ← s_eq (by omega : k ≤ 309), ← hd.2.2.2]
    exact dvd_trans (Nat.mul_dvd_mul_left d hbt) (two_dvd_fac hd.1 hd.2.1 hd.2.2.1)
  · have hd : 0 < d ∧ d < j ∧ j ≤ k ∧ (res m d + res m j) % m = 0 := by
      simpa only [reject, if_neg (show z / 1024 ≠ 0 from hj), decide_eq_true_eq] using h
    obtain ⟨h0, hdj, hjk, he⟩ := hd
    rw [res_eq, res_eq, s_eq (by omega : d ≤ 309), s_eq (by omega : j ≤ 309),
      Nat.mod_add_mod, Nat.add_mod_mod] at he
    exact fun ha => ha.2 d j h0 hdj (by omega) (Nat.dvd_of_mod_eq_zero he)

private theorem failures_sound {k l z : ℕ} (h : failures k l z = true)
    (m : ℕ) (hl : s k < m) (hu : m ≤ s k + l) :
    reject k m ((z >>> (20 * (m - s k - 1))) % 1048576) = true := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [failures, Bool.and_eq_true] at h
    by_cases hm : m ≤ s k + l
    · exact ih h.2 hm
    · rw [show m - s k - 1 = l by omega, show m = s k + l + 1 by omega]
      exact h.1

private theorem no_pair {k p base : ℕ} (hk : k < 309) (hp : p.Prime)
    (hl : S k < p) (hu : p < S (k + 1))
    (h : mask p base false k &&& mask p base true k = 0) : IsAdmissible (k + 1) p := by
  refine ⟨hp.one_lt, ?_⟩
  intro i j hi hij hj hd
  have hik : i ≤ k := by omega
  have hi' : S i < p := lt_of_le_of_lt (S_mono hik) hl
  have hn : ¬ p ∣ (S i).factorial := by rw [hp.dvd_factorial]; omega
  by_cases hjk : j ≤ k
  · have he : (res p i + res p j) % p = 0 := by
      rw [res_eq, res_eq, s_eq (by omega : i ≤ 309), s_eq (by omega : j ≤ 309),
        Nat.mod_add_mod, Nat.add_mod_mod]
      exact Nat.mod_eq_zero_of_dvd hd
    have hne : res p i ≠ 0 := by
      rw [res_eq, s_eq (by omega : i ≤ 309)]
      exact mt Nat.dvd_of_mod_eq_zero hn
    have hi0 : res p i < p := by rw [res_eq]; exact Nat.mod_lt _ hp.pos
    have hj0 : res p j < p := by rw [res_eq]; exact Nat.mod_lt _ hp.pos
    have hc : res p i = p - res p j := by
      by_cases hlt : res p i + res p j < p
      · rw [Nat.mod_eq_of_lt hlt] at he
        omega
      · rw [Nat.mod_eq_sub_mod (by omega : p ≤ res p i + res p j),
          Nat.mod_eq_of_lt (by omega : res p i + res p j - p < p)] at he
        omega
    have hbit : (mask p base false k &&& mask p base true k).testBit (res p i % base) = true := by
      rw [Nat.testBit_and, Bool.and_eq_true]
      refine ⟨member_bit p base false hi hik, ?_⟩
      rw [hc]
      exact member_bit p base true (by omega : 0 < j) hjk
    simp [h] at hbit
  · have hlast : j = k + 1 := by omega
    rw [hlast] at hd
    exact hn ((Nat.dvd_add_iff_left (Nat.dvd_factorial hp.pos hu.le)).mpr hd)

private def Good (n : ℕ) : Prop :=
  (candidate n).Prime ∧ S (n - 1) < candidate n ∧ candidate n < S n ∧
  IsLeast {m | IsAdmissible n m} (candidate n) ∧
  gap n ≤ 55 ∧ (gap n = 55 ↔ n = 200)

private theorem sound {k z : ℕ} (hk : k < 309) (h1 : 0 < k)
    (h : certify k (candidate (k + 1)) z = true)
    (hg : gap (k + 1) ≤ 55 ∧ (gap (k + 1) = 55 ↔ k + 1 = 200)) :
    Good (k + 1) := by
  let p := candidate (k + 1)
  simp only [certify, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hl, hu, hb⟩, hpr⟩, hmask⟩, hf⟩ := h
  have hp := (primeBool_iff hb).mp hpr
  rw [s_eq hk.le] at hl
  rw [s_eq hk] at hu
  refine ⟨hp, hl, hu, ⟨no_pair hk hp hl hu hmask, ?_⟩, hg⟩
  intro m hm
  change IsAdmissible (k + 1) m at hm
  change p ≤ m
  by_contra! hmp
  have hmu : m ≤ S (k + 1) := (lt_trans hmp hu).le
  have hml : s k < m := by
    rw [s_eq hk.le]
    by_contra! hle
    exact not_adm_of_dvd_pred (by omega) hmu
      (Nat.dvd_factorial (Nat.zero_lt_of_lt hm.1) hle) hm
  exact reject_sound hk h1 hmu (failures_sound hf m hml (by change m < candidate (k + 1) at hmp; omega)) hm

private theorem rows_sound {k : ℕ} {zs : List ℕ} (hc : checkRows k zs = true)
    (n : ℕ) (hl : k < n) (hu : n ≤ k + zs.length) (h2 : 2 ≤ n) (hn : n ≤ 309) : Good n := by
  induction zs generalizing k with
  | nil => simp at hu; omega
  | cons z zs ih =>
    rw [checkRows, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [List.length_cons] at hu
    by_cases he : n = k + 1
    · subst n
      exact sound (by omega) (by omega) hc.1.1 hc.1.2
    · exact ih hc.2 (by omega) (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all_good (n : ℕ) (hl : 2 ≤ n) (hu : n ≤ 309) : Good n := by
  by_cases h155 : n ≤ 155
  · have block : checkRows 1 [
      0x2,
      0x20006,
      0x2,
      0x2000a,
      0x2014030006,
      0x2000e,
      0x200005000020000300002008010000201402000b,
      0x20016,
      0x16,
      0x20016,
      0x200007000e,
      0x2001f,
      0x2034050022,
      0x2001a,
      0x200007001c,
      0x2002c,
      0x2000030032,
      0x2003f,
      0x2048010044,
      0x20044,
      0x200003000020000500002000170035,
      0x200003000020000d000020052,
      0x2000050053,
      0x20000500002005f,
      0x79,
      0x20052,
      0x2000030000200013000020001f000020000300002000070000200005006b,
      0x20072,
      0x8a,
      0x200005000020082,
      0x89,
      0x2000030000206c08000020000500002000030000206008000020000b000020000300002000050000200011000020076,
      0x2060120000200003000020700a000020000b00002000030099,
      0x20091,
      0x20002b00002000030096,
      0x2000050000200003000020000b00002000070000200ba,
      0x20801a0000200003000020000d000020000500aa,
      0x200ac,
      0x2000030000200025000020001700002000030000202007000020000500e8,
      0x200cc,
      0x200007000020000300fc,
      0x20000500002000030000200007000020a0120000200d9,
      0x20000b000020000300c9,
      0x200d3,
      0x2000050000200003000020b005000020a41100002000030000200005000020000d00002000030000200007000020000b00002000030000200025000020001d000020000300fe,
      0x200f4,
      0x200017010b,
      0x2000030000200007000020000d0000200003000020ac0d000020102,
      0x104,
      0x200003000020002500002000350000200003000020000b000020000500002000030000200007000020001700002000030000200005000020002f00002000030000204c06000020174,
      0x152,
      0x2014a,
      0x20000d0000200003000020001300002000070197,
      0x20000300002000050000200007000020162,
      0x20001100002000030152,
      0x20000d00002000030000200011000020000b0000200003000020c42300002000050000200003000020192,
      0x2000070000200003000020000d00002000050000200003000020d01f018f,
      0x200003000020000700002000050000200003000020164,
      0x200003000020001100002000070000200003000020000d000020002900002000030173,
      0x2000030000201d3,
      0x20003d000020000300002000070000200005000020000301a8,
      0x2000050000200003000020000700002000110000200003000020199,
      0x200003000020000d000020000b0000200003000020001f0000200005000020000301b7,
      0x20000b00002000030000200025000020000500002000030000200007000020003b00002000030000200005000020001d0000200003000020000b000020000700002000030000201c4,
      0x2000030211,
      0x200003000020000d00002000070000200003000020229,
      0x206c02000020000301ed,
      0x200003000020003b0000200005000020000300002000650000200007000020000300002000050000209810000020255,
      0x2000030000200005000020003d0000200003000020000700002000350000200003000020000d00002000530000200003021a,
      0x20217,
      0x2000070000200003000020000500002074070000200003020e,
      0x20000500002000030000200011000020000d000020000300002000050000200029000020000300002026d,
      0x2000030244,
      0x200007000020240,
      0x20002f00002000030000200007000020001d0000200003000020000b000020000500002000030000210008000020000702a6,
      0x20265,
      0x20000300002000050000200067000020000302aa,
      0x200003000020480300002124230000200003000020000d00002000050000200003000020001d00002000110000202a4,
      0x20001f000020000302d0,
      0x202c6,
      0x2000030000200007000020000500002000030000212836000020000d000020000302e7,
      0x200003000020000700002000050000200003000020ac270000200029000020399,
      0x20000302f9,
      0x20003d00002000030000200005000020002f0000202eb,
      0x20000b0358,
      0x200003000020003b0000200005000020316,
      0x20000500002000030351,
      0x20323,
      0x20002f00002000030000200005000020001700002000030342,
      0x2000030000200007000020000500002034d,
      0x200003041e,
      0x20000700002000030000200005000021441900002000030000203bb,
      0x20000303ef,
      0x2000030000200005000020002500002000030000200007000020000d0000200003000020000b0000200035000020000300002038a,
      0x21042f0000200003000020000700002000170000200003000020001d00002000050000200003000020000d000020000700002000030417,
      0x20001100002000030000200005000020000700002000030000203b7,
      0x2000050000200003000020000700002000110000200003000020000500002000130000200003000020ac2403cd,
      0x20439,
      0x3ef,
      0x20000300002041b,
      0x2000030458,
      0x20002b0000200003000020435,
      0x4f2,
      0x200003000020000b000020a0100000200003000020000700002000170000200003000020000d000020000500002000030000216402000020562,
      0x2000050000200003000020001d046a,
      0x2000030000200011000020000d000020000300002047c,
      0x200003000020000504a2,
      0x200003000020000b0000204ad,
      0x4bb,
      0x20000500002000030000200007000020000b0000200003000020000500002000110000200003000020001d000020502,
      0x200003000020000505ab,
      0x200003000020596,
      0x200011000020000300002000050523,
      0x20000d0000200003000020580,
      0x2000030590,
      0x2000030000205aa,
      0x20002b00002000030604,
      0x20000300002059d,
      0x5f3,
      0x20660,
      0x2000030000200005000020004f0000200003000020002505f3,
      0x2000050000200003000020614,
      0x665,
      0x200003000020000b000020000700002000030000212039000020622,
      0x2000ad00002000030000200007066e,
      0x200003000020000d000020000b00002000030000200035000020001f0000200003000020000700002000050000200003000020003d00002000170000200003000020000500002068e,
      0x2000050000200003000020000700002194600000200003000020000500002000250000200003000020005900002000070000200003000021600b0684,
      0x200003000020000b00002000050000200003000020d40d000021982c00002000030000200005000020002b00002000030000200053000020006d0000200003000020000d000020707,
      0x200003000020000706c7,
      0x200003000020000b00002000170000200003000020004f00002000070000200003000020c00d000020000500002000030000206c5,
      0x20000306fd,
      0x2000030000200005000020000b0000200003000020001700002144070000200003000020728,
      0x20000700002000030753,
      0x20000300002000050000200007000020762,
      0x20000500002000030753,
      0x2000050000200003000020003b000020000b00002000030000200005000020000d0000207b3,
      0x200003086b,
      0x2000050000200003000020000b000020001700002000030000200005000020000d0000207fb,
      0x200003000020000b000020003d00002000030882,
      0x2000030000208e9,
      0x2000030000200007000020001d00002000030000200095000020000d0000200003080e,
      0x20000300002000050000200035000020000300002083d,
      0x20001f00002000030000200007000020000500002000030893,
      0x20001100002000030000200005000020000700002000030000208f2,
      0x2000030856,
      0x200003000020000700002000050000200003000020000d00002000530000200003000020000500002000070000200003000020881a000020000b00002000030000223072000020001300002000030000208d4,
      0x20001f000020000300002000050000200007000020000308bb,
      0x2000030000200043000020000d0000200003000020946,
      0x2000050000200003000021741e000020000d000020000309ad,
      0x200003000020942,
      0x200003092f,
      0x20000300002093b,
      0x20000500002000030000200013000020000b00002000030000200005000020006500002000030a90,
      0x200003000020980] = true := by decide +kernel
    exact rows_sound block n (by omega) (by change n ≤ 155; omega) hl hu
  by_cases h221 : n ≤ 221
  · have block : checkRows 155 [
      0x200007000020000309d4,
      0x2000130000200003000020a28,
      0x2000030a1e,
      0x200003000020a31,
      0x2000030000200005000020000700002000030a2b,
      0x200003000020002900002000050000200003000020a4f,
      0x20000b0000200003000020000700002000050000200003000020002500002000170000200003000020000500002000070000200003000020000b0afc,
      0x2000c700002000030000200013000020a6e,
      0xac1,
      0x2000a30000200003000020000500002000670000200003000020001100002000170000200003000020000b000020000700002000030000200025000020000500002000030000200013000020b0b,
      0x200003000020000d00002000050000200003000020000700002000130000200003000020000500002000170000200003000020009500002000070bf7,
      0x200097000020b14,
      0x2000070b75,
      0x2000050000200003000020000d00002000070000200003000020000500002000130000200003000021b028000020b78,
      0xbac,
      0x2000050000200003000020001f000020c6e,
      0x200003000020000700002000050000200003000020002900002000110bec,
      0x20c29,
      0x2000070c15,
      0x20002b00002000030000200005000020bff,
      0x20001f000020000300002000070c67,
      0x2000030000200007000020cef,
      0x206c120000200003000020000d0000200007000020000300002000e500002000050000200003000021fc7700002000df00002000030000200005000020002900002000030000200017000020000d000020000300002000070c66,
      0x20001f00002000030000200005000020d38,
      0xd16,
      0x2164020000200003000020cce,
      0x2000030000200007000020000500002000030d30,
      0x20000500002000030000200017000020000d00002000030000200005000020002b00002000030000200007000020008b0000200003000020dba,
      0x20000500002000030000200007000020006100002000030d8a,
      0x200003000020d77,
      0xe79,
      0x200003000020000d00002000130000200003000020003b000020da9,
      0x2000490000200003000020000b0e1e,
      0x2000250000200003000020003d00002000050000200003000020001d000020000d0000200003000020f07,
      0x200003000020000700002000d300002000030e47,
      0x200003000020fdb,
      0x200003000020001f000020000d00002000030ef8,
      0x2000070000200003000020005300002000050000200003000020f93,
      0x200003000020000b000020001d0000200003000020000d000020000500002000030000200007000020001f00002000030000200005000020002500002000030000200013000020000700002000030000223050000020000d00002000030000226825000020000500002000030eed,
      0x200003000020000500002000070000200003000020004f000020000b0000200003000020f68,
      0x200003000020011b000022386600002000030000200007000020003b0000200003000020000d00002000050000200003000022a08d0f36,
      0x20000300002000050000210b0,
      0x20000d000020000300002000050f83,
      0x2000110000200003000020000b00002000070000200003000020fdd,
      0x20006d0000200003000020002900002000070000200003000020000b00002000050000200003000020007100002000350000200003000020000500002000650000200003000020003b00002000a7000020000300002000070000200011000020000300002000170000200005000020000300002000130000200007000020000300002000051048,
      0x2000030000200097000021040,
      0x2000110000200003000020000500002001010000200003000020000700002000651116,
      0x200005000020000300002000a7000020000b0000200003000020000500002000110000200003000020000d0000210f5,
      0x200003000020000700002000050000200003000020000b000020001f000020000300002000051081,
      0x21740a0000200003000021130,
      0x200003000020000d1111,
      0x2000c1000020000300002000070000200005000020000300002000170000210fa,
      0x200003000020000d000020000500002000030000200025000020001700002000030000200005000020003d00002000030000215c4d11be,
      0x2115f,
      0x11d7,
      0x2117c,
      0x122b,
      0x20001f0000200003000020001d0000200005000020000300002000d30000211e8,
      0x125c,
      0x20000700002000030000200047000020015b0000200003000020001d000020000500002000030000200011000021227,
      0x2000030000200005000020002b000020000300002000e5000020000b0000200003000020000700002000350000200003000020001100002000050000200003000020000d0000200007126b,
      0x200003000020000d0000200005000020000300002000290000212eb,
      0x134c,
      0x200003000020002f000021323,
      0x200003000020000700002000c50000200003000020000d000020001f0000200003000020004f0000200005133b,
      0x200003000020001300002000070000200003000020016700002000050000200003000022bc3a000020000b000021341] = true := by decide +kernel
    exact rows_sound block n (by omega) (by change n ≤ 221; omega) hl hu
  by_cases h265 : n ≤ 265
  · have block : checkRows 221 [
      0x20001d00002000030000200071000020000500002000030000200013000022bc8d1356,
      0x21412,
      0x149e,
      0x200005000020000300002000070000213d0,
      0x200003000020000500002000130000200003000020000700002000711422,
      0x2000e30000200003000020000700002147c,
      0x20000b146a,
      0x21490,
      0x20000300002000070000200043000020000300002000670000200005160f,
      0x20004700002155e,
      0x2000030000200011000020000500002000030000200007000020000d15de,
      0x200003000020003b000021628,
      0x156b,
      0x200005000020000300002000a300002000070000200003000020000500002001150000200003000020018d0000200011000020000300002000ad00002001670000200003000020000b00002000050000200003000020000700002160c,
      0x15f3,
      0x2000670000200003000020000700002000d30000200003000020000b000020000500002000030000200133000021611,
      0x200003000020015b1681,
      0x216d9,
      0x2000030000200097000022248116d9,
      0x2000050000200003000020b81e00002000c10000200003000020000500002000970000216db,
      0x2000030000200011000020000700002000031708,
      0x2000050000200003000020001d00002000470000200003000020000500002000130000200003000020000b0000235ca600002171d,
      0x200003000020000700002000050000200003000020001f000020000b17b4,
      0x2000030000223060000020000500002000030000200007000022342b000020000300002000050000200011000020000300002001750000217ce,
      0x200003000020010f000020000717f0,
      0x217e8,
      0x20005918c6,
      0x200095000021881,
      0x200003000020004900002000171977,
      0x218a1,
      0x1919,
      0x2191a,
      0x2000030000200047000020001300002000030000200083000020000500002000030000200035000020006b00002000030000200005000020000b00002000030000200029000023a4200000200003195c,
      0x2000050000219ed,
      0x20000500002000030000200007000020006b000020000319d7,
      0x200003000020000700002000110000200003000023dc1500002000250000200003000020001300002000050000200003000020007100002000e900002000030000219ee,
      0x2000031a53,
      0x2000030000200005000022043b0000200003000020000b00002000170000200003000020000700002000bf000020000300002000110000200005000021a90,
      0x2000031b50,
      0x20003b000021ada,
      0x1afe,
      0x21ba7,
      0x200003000020000500002000110000200003000020010700002000171b4e,
      0x200003000020000500002001b700002000030000200007000020000b00002000030000200011000020001d0000200003000020000d000020000500002000030000200013000021c43] = true := by decide +kernel
    exact rows_sound block n (by omega) (by change n ≤ 265; omega) hl hu
  have block : checkRows 265 [
      0x2000030000200005000020008b00002000030000200007000020000d1c68,
      0x21db2,
      0x2000051c62,
      0x21c9a,
      0x1d62,
      0x21ccf,
      0x20000500002000030000200007000020000b0000200003000020000500002000291d72,
      0x21d1f,
      0x200003000020000500002000670000200003000020000d000020000b00002000030000238c7b1d98,
      0x20000d000020000300002000c700002000130000200003000020000b00002000050000200003000021dd0,
      0x200003000020003d00002001c100002000031e6f,
      0x200043000020000300002000130000200047000020000300002001c10000200005000020000300002000070000228858000020000300002000050000200035000021e03,
      0x200003000020000b000020001d00002000031e32,
      0x21e7e,
      0x20003b00002000030000200007000020000500002000030000200013000020000b1f48,
      0x2202e,
      0x20000500002000031f64,
      0x20000300002000070000200005000022021,
      0x2000030000200005000020006100002000031fa9,
      0x20001700002000030000200005000020002b0000200003000020000d0000200013000020000300002001370000200007000020000300002000110000200005000020000300002001a5000020002500002000030000200005000020000b000021fd6,
      0x2000030000204c0200002000050000200003000020009d00002000072039,
      0x22045,
      0x2000030000200011000020000500002000030000200007000020000d00002000030000200005000020000b2069,
      0x20000d00002219e,
      0x217c,
      0x22153,
      0x200047000020000321af,
      0x2000050000200003000020000700002001d3000020000300002224c,
      0x2000070000200003000020000500002000110000200003000020003d222e,
      0x20015d0000200003000020000b0000200007000020000300002000c700002000050000200003000020017f00002220a,
      0x2283,
      0x2000030000200007000020001100002000030000200059000022288,
      0x2318,
      0x2230a,
      0x20000700002000030000200029000020003500002000030000200017000020000523af,
      0x2000030000200005000020000b000020000300002000a30000229c450000200003000020000d000022379,
      0x200003000020000523bc,
      0x20001700002000030000241845000022431,
      0x244a,
      0x20000d0000200003000020001d0000200005000020000300002000b3000020000b000020000300002000050000224ed,
      0x2000030000200005258e,
      0x200003000024b8f50000200083000020000300002000070000200005000020000300002254f,
      0x200003000020000b251c,
      0x2000030000226c7] = true := by decide +kernel
  exact rows_sound block n (by omega) (by change n ≤ 309; omega) hl hu

/-- Exact least admissible moduli for the first 309 terms. The strict bounds
for n > 1 are the ones in Sun, Conjecture 1.4(i) and Remark 1.6. -/
theorem least_through_309 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 309) :
    IsLeast {m | IsAdmissible n m} (candidate n) ∧ (candidate n).Prime ∧
    candidate n ≤ S n ∧ (1 < n → S (n - 1) < candidate n ∧ candidate n < S n) := by
  by_cases hn : n = 1
  · subst n
    rw [show candidate 1 = 2 by decide +kernel]
    refine ⟨⟨⟨by decide, fun i j hi hij hj => by omega⟩, ?_⟩, Nat.prime_two, ?_, by omega⟩
    · exact fun m hm => (show IsAdmissible 1 m from hm).1
    · simp [S, Nat.nth_prime_zero_eq_two]
  · obtain ⟨hp, hlt, hgt, hm, _⟩ := all_good n (by omega) hu
    exact ⟨hm, hp, hgt.le, fun _ => ⟨hlt, hgt⟩⟩

/-- The excess over the previous sum of primes has a unique maximum. -/
theorem sharp_bound (n m : ℕ) (hl : 1 ≤ n) (hu : n ≤ 309)
    (hm : IsLeast {a | IsAdmissible n a} m) :
    m ≤ S (n - 1) + 55 ∧ (m = S (n - 1) + 55 ↔ n = 200) := by
  rw [hm.unique (least_through_309 n hl hu).1, candidate, s_eq (by omega : n - 1 ≤ 309)]
  by_cases hn : n = 1
  · subst n
    rw [show gap 1 = 2 by decide +kernel]
    omega
  · obtain ⟨_, _, _, _, h1, h2⟩ := all_good n (by omega) hu
    omega

end OMA.FactorialPrimeSums

theorem OMA.solution : OMA.R_oeis_a210394_R1_H1_R1.H1 := by
  intro n hn hu
  obtain ⟨hm, hp, _, h⟩ :=
    OMA.FactorialPrimeSums.least_through_309 n (by omega) (by omega)
  obtain ⟨hl, hr⟩ := h (by omega)
  have ha : OMA.S_oeis_a210394.IsAdmissible n
      (OMA.FactorialPrimeSums.candidate n) := hm.1
  exact ⟨_, hp, hl, hr.le, fun i j hi hij hj => ha.2 i j hi hij hj.le⟩
