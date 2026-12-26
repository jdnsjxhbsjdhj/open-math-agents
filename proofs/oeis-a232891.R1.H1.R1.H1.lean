import OMAReductions.R_oeis_a232891_R1_H1_R1

/-!
Proof of oeis-a232891.R1.H1.R1.H1:
For every n with 0 < n <= 300 and every r < n, there exists k with 1 <= k and 2 * k <= n ^ 2 + 6
such that (k * Nat.nth Nat.Prime (k - 1)) % n = r.

Method:
1. Certify the 11224-bit odd-prime bitmask M (bit i marks primality of 2 * i + 1 for 1 <= i < 11224,
   covering all odd integers up to 22447) via disjointness from and union with the geometric-series
   composite masks for the 34 odd primes <= 149 (since 150 * 150 = 22500 > 22447).
2. Partition the 2510 odd prime indices into 40 contiguous chunks of size <= 64. Verify each chunk
   strictly increases, lies in [lo, hi), and its bitmask matches the corresponding slice of M. This
   directly certifies Nat.nth Nat.Prime j = 2 * i + 1 for every index across all 40 chunks.
3. For each n in [1, 300], compute the bitmask of residues (k * Nat.nth Nat.Prime (k - 1)) % n
   for 1 <= k <= (n ^ 2 + 6) / 2 and confirm it equals 2 ^ n - 1.
-/

namespace OMA.P_oeis_a232891_R1_H1_R1_H1

private def pow2Aux : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, n =>
    if n = 0 then 1
    else
      let h := pow2Aux f (n / 2)
      if n % 2 = 0 then h * h else 2 * h * h

private def pow2 (n : ℕ) : ℕ := pow2Aux 16 n

private lemma pow2Aux_eq : ∀ f n, n < 2 ^ f → pow2Aux f n = 2 ^ n
  | 0, n, hn => by
    have : n = 0 := by omega
    subst this; rfl
  | f + 1, n, hn => by
    unfold pow2Aux
    split_ifs with h0 he
    · subst h0; rfl
    · have hhalf : n / 2 < 2 ^ f := by
        rw [pow_succ] at hn; omega
      rw [pow2Aux_eq f (n / 2) hhalf, ← pow_add]
      congr 1; omega
    · have hhalf : n / 2 < 2 ^ f := by
        rw [pow_succ] at hn; omega
      rw [pow2Aux_eq f (n / 2) hhalf, mul_assoc, ← pow_add, ← pow_succ']
      congr 1; omega

private lemma pow2_eq {n : ℕ} (hn : n < 65536) : pow2 n = 2 ^ n :=
  pow2Aux_eq 16 n (by norm_num; exact hn)

private lemma testBit_add_mul_two_pow (a b p i : ℕ) (ha : a < 2 ^ p) :
    (a + 2 ^ p * b).testBit i = if i < p then a.testBit i else b.testBit (i - p) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  split_ifs with hi
  · have hsub : p = (p - i) + i := by omega
    have hdiv : (a + 2 ^ p * b) / 2 ^ i = a / 2 ^ i + 2 ^ (p - i) * b := by
      rw [hsub, pow_add, mul_right_comm, mul_comm (2 ^ (p - i)) b]
      have hpos : 0 < 2 ^ i := by positivity
      rw [Nat.add_mul_div_right _ _ hpos, Nat.add_sub_cancel, mul_comm b]
    rw [hdiv]
    have h2 : 2 ∣ 2 ^ (p - i) := dvd_pow_self 2 (by omega)
    have hmod : (a / 2 ^ i + 2 ^ (p - i) * b) % 2 = (a / 2 ^ i) % 2 := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd h2, zero_mul, Nat.zero_mod, add_zero,
        Nat.mod_mod]
    simp [hmod]
  · have hsub : i = p + (i - p) := by omega
    have hpos_p : 0 < 2 ^ p := by positivity
    have hdiv : (a + 2 ^ p * b) / 2 ^ i = b / 2 ^ (i - p) := by
      rw [hsub, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hpos_p,
        Nat.div_eq_of_lt ha, zero_add, Nat.add_sub_cancel_left]
    simp [hdiv]

private def geom (p k : ℕ) : ℕ := (pow2 (k * p) - 1) / (pow2 p - 1)

private def geomRec (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 1 + 2 ^ p * geomRec p k

private lemma geomRec_mul (p : ℕ) : ∀ k, geomRec p k * (2 ^ p - 1) = 2 ^ (k * p) - 1
  | 0 => by simp [geomRec]
  | k + 1 => by
    have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (k * p) := Nat.one_le_two_pow
    simp only [geomRec]
    rw [add_mul, one_mul, mul_assoc, geomRec_mul p k]
    have hmul : 2 ^ p * (2 ^ (k * p) - 1) = 2 ^ (k * p + p) - 2 ^ p := by
      rw [Nat.mul_sub, mul_one, ← pow_add, add_comm p (k * p)]
    rw [hmul, add_mul, one_mul]
    have h3 : 2 ^ p ≤ 2 ^ (k * p + p) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

private lemma geom_eq_geomRec {p k : ℕ} (hp : 0 < p) (hpB : p < 65536) (hkpB : k * p < 65536) :
    geom p k = geomRec p k := by
  unfold geom
  rw [pow2_eq hkpB, pow2_eq hpB, ← geomRec_mul p k]
  have hpos : 0 < 2 ^ p - 1 := by
    have : 2 ≤ 2 ^ p := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
    omega
  exact Nat.mul_div_cancel _ hpos

private lemma testBit_geomRec {p : ℕ} (hp : 0 < p) :
    ∀ k i, (geomRec p k).testBit i = decide (p ∣ i ∧ i < k * p)
  | 0, _ => by simp [geomRec]
  | k + 1, i => by
    simp only [geomRec]
    have h1 : (1 : ℕ) < 2 ^ p := Nat.one_lt_two_pow (by omega)
    rw [testBit_add_mul_two_pow 1 (geomRec p k) p i h1]
    split_ifs with hi
    · have hbit1 : (1 : ℕ).testBit i = decide (i = 0) := by
        cases i with
        | zero => rfl
        | succ n =>
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have : 1 < 2 ^ (n + 1) := Nat.one_lt_two_pow (by omega)
          rw [Nat.div_eq_of_lt this]
      rw [hbit1]
      simp only [decide_eq_decide]
      constructor
      · intro h0; subst h0; exact ⟨dvd_zero p, by positivity⟩
      · rintro ⟨hd, _⟩
        by_contra h0
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd
        omega
    · rw [testBit_geomRec hp k (i - p)]
      simp only [decide_eq_decide]
      constructor
      · rintro ⟨hd, hlt⟩
        refine ⟨?_, ?_⟩
        · have : i = (i - p) + p := by omega
          rw [this]; exact Nat.dvd_add hd (dvd_refl p)
        · rw [add_mul, one_mul]; omega
      · rintro ⟨hd, hlt⟩
        refine ⟨?_, ?_⟩
        · exact (Nat.dvd_sub_iff_left (by omega) (dvd_refl p)).mpr hd
        · rw [add_mul, one_mul] at hlt; omega

private def allRange (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, len => if len = 0 then true else f lo
  | fuel + 1, lo, len =>
    if len = 0 then true
    else if len = 1 then f lo
    else
      let h := len / 2
      allRange f fuel lo h && allRange f fuel (lo + h) (len - h)

private lemma allRange_spec (f : ℕ → Bool) :
    ∀ fuel lo len, len ≤ 2 ^ fuel → allRange f fuel lo len = true →
      ∀ x, lo ≤ x → x < lo + len → f x = true
  | 0, lo, len, hlen, hall, x, hlo, hhi => by
    have hle1 : len ≤ 1 := by simpa using hlen
    unfold allRange at hall
    split_ifs at hall with h0
    · omega
    · have hx : x = lo := by omega
      subst hx; exact hall
  | fuel + 1, lo, len, hlen, hall, x, hlo, hhi => by
    unfold allRange at hall
    split_ifs at hall with h0 h1
    · omega
    · have : x = lo := by omega
      subst this; exact hall
    · rw [Bool.and_eq_true] at hall
      have hpow : len ≤ 2 * 2 ^ fuel := by rw [pow_succ'] at hlen; exact hlen
      have hh1 : len / 2 ≤ 2 ^ fuel := by omega
      have hh2 : len - len / 2 ≤ 2 ^ fuel := by omega
      by_cases hx : x < lo + len / 2
      · exact allRange_spec f fuel lo (len / 2) hh1 hall.1 x hlo hx
      · exact allRange_spec f fuel (lo + len / 2) (len - len / 2) hh2 hall.2 x (by omega) (by omega)

private def L : ℕ := 11224

private def oddPrimes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149]

private lemma oddPrimes_props : ∀ p ∈ oddPrimes, 3 ≤ p ∧ p ≤ 149 ∧ p % 2 = 1 := by decide

private def isPrimeBool (q : ℕ) : Bool :=
  (2 ≤ q) && allRange (fun d => d * d > q || q % d != 0) 4 2 12

private lemma isPrimeBool_of_prime {q : ℕ} (hq : q.Prime) (hqB : q < 150) :
    isPrimeBool q = true := by
  have hall : allRange (fun d => d * d > q || q % d != 0) 4 2 12 = true := by
    by_contra hnot
    have aux : ∀ fuel lo len,
        (∀ d, lo ≤ d → d < lo + len → (d * d > q || q % d != 0) = true) →
        allRange (fun d => d * d > q || q % d != 0) fuel lo len = true := by
      intro fuel
      induction fuel with
      | zero =>
        intro lo len hd
        unfold allRange; split_ifs with h0
        · rfl
        · exact hd lo le_rfl (by omega)
      | succ fuel ih =>
        intro lo len hd
        unfold allRange; split_ifs with h0 h1
        · rfl
        · exact hd lo le_rfl (by omega)
        · rw [Bool.and_eq_true]
          exact ⟨ih lo (len / 2) (fun d h1 h2 => hd d h1 (by omega)),
                 ih (lo + len / 2) (len - len / 2) (fun d h1 h2 => hd d (by omega) (by omega))⟩
    apply hnot
    apply aux
    intro d hd2 _
    by_cases hsq : d * d > q
    · simp [hsq]
    · simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
      right
      intro hmod
      rcases hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | hs
      · omega
      · subst hs; nlinarith [hq.two_le]
  unfold isPrimeBool
  simp [hq.two_le, hall]

private def inListBool (xs : List ℕ) (q : ℕ) : Bool := xs.any (fun x => x == q)

private lemma oddPrimes_complete : ∀ q < 150, Nat.Prime q → q = 2 ∨ q ∈ oddPrimes := by
  have h : allRange (fun q => !isPrimeBool q || (q == 2) || inListBool oddPrimes q) 8 0 150 = true :=
    rfl
  intro q hq hp
  have h1 := allRange_spec _ 8 0 150 (by norm_num) h q (Nat.zero_le q) (by omega)
  have hpb := isPrimeBool_of_prime hp hq
  rw [hpb] at h1
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1 with h2 | hin
  · exact Or.inl h2
  · right
    unfold inListBool at hin
    rw [List.any_eq_true] at hin
    rcases hin with ⟨x, hx, hxq⟩
    exact beq_iff_eq.mp hxq ▸ hx

private def compMask (p : ℕ) : ℕ :=
  let r := (3 * p - 1) / 2
  let k := (L - r + p - 1) / p
  geom p k <<< r

private lemma testBit_compMask {p i : ℕ} (hp : 3 ≤ p) (hodd : p % 2 = 1)
    (hpB : p ≤ 149) (hi : i < L) :
    (compMask p).testBit i = decide (p ∣ 2 * i + 1 ∧ p < 2 * i + 1) := by
  unfold compMask
  set r := (3 * p - 1) / 2
  set k := (L - r + p - 1) / p
  have h2r : 2 * r + 1 = 3 * p := by omega
  have hrB : r ≤ 223 := by omega
  have hcov : L ≤ r + k * p := by
    have hdiv := Nat.div_add_mod (L - r + p - 1) p
    have hmod : (L - r + p - 1) % p < p := Nat.mod_lt _ (by omega)
    rw [mul_comm] at hdiv
    change k * p + (L - r + p - 1) % p = L - r + p - 1 at hdiv
    omega
  have hkpB : k * p < 65536 := by
    have hdiv := Nat.div_add_mod (L - r + p - 1) p
    rw [mul_comm] at hdiv
    change k * p + (L - r + p - 1) % p = L - r + p - 1 at hdiv
    have : k * p ≤ L - r + p - 1 := by omega
    simp only [L] at this ⊢
    omega
  rw [Nat.testBit_shiftLeft]
  by_cases hri : r ≤ i
  · have hge : (decide (i ≥ r)) = true := decide_eq_true hri
    rw [hge, Bool.true_and]
    rw [show (L - r + p - 1) / p = k from rfl]
    rw [geom_eq_geomRec (by omega) (by omega) hkpB, testBit_geomRec (by omega)]
    simp only [decide_eq_decide]
    have hlt : i - r < k * p := by omega
    have hgt : p < 2 * i + 1 := by omega
    have hcop : Nat.Coprime p 2 := (Nat.coprime_two_right).mpr (Nat.odd_iff.mpr hodd)
    have hrewrite : 2 * i + 1 = 3 * p + 2 * (i - r) := by omega
    constructor
    · rintro ⟨hd, _⟩
      refine ⟨?_, hgt⟩
      rw [hrewrite]
      exact Nat.dvd_add (dvd_mul_left p 3) (dvd_mul_of_dvd_right hd 2)
    · rintro ⟨hd, _⟩
      refine ⟨?_, hlt⟩
      rw [hrewrite] at hd
      have hd2 : p ∣ 2 * (i - r) := (Nat.dvd_add_right (dvd_mul_left p 3)).mp hd
      exact hcop.dvd_of_dvd_mul_left hd2
  · simp only [decide_eq_false (by omega : ¬ r ≤ i), Bool.false_and]
    symm
    simp only [decide_eq_false_iff_not]
    rintro ⟨hd, hgt⟩
    rcases hd with ⟨q, hq⟩
    have hq1 : 1 < q := by nlinarith
    have hq3 : q < 3 := by nlinarith
    have hq2 : q = 2 := by omega
    subst hq2
    omega

private def M : ℕ := 0x910010484180480002822d82080400014020d20520c06092820ca04248101009100804108a2180502820484830810402104180016186112c001340a69020001020948b0002402d000244008024201a21244a01024100260008b6100c028221100b0890110000180406096820c20410080182020900020c84106002c00030802894010d244a0010804410182010094106812524100882804c20582430410890030024430024110102982084430900400000124092090c20024124c90916d020a6400004084410122104826800c02406010000994020480510024082000d820004200800025204044820904208840040100128001060340841005229204140228104101a41804160149208841004869801104061b0004006520c02130c82100820c20080c80106110120030430002810c065008200841324a01208301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e

private def allCover : ℕ := oddPrimes.foldl (fun acc p => acc ||| compMask p) 0

private lemma no_overlap : oddPrimes.all (fun p => (M &&& compMask p) == 0) = true := rfl

private lemma full_cover : ((M ||| allCover) &&& (pow2 L - 2)) = pow2 L - 2 := rfl

private lemma testBit_foldl_lor (ps : List ℕ) (acc i : ℕ) :
    (ps.foldl (fun a p => a ||| compMask p) acc).testBit i = true →
      acc.testBit i = true ∨ ∃ p ∈ ps, (compMask p).testBit i = true := by
  induction ps generalizing acc with
  | nil => intro h; exact Or.inl h
  | cons p ps ih =>
    simp only [List.foldl_cons]
    intro h
    rcases ih (acc ||| compMask p) h with h1 | ⟨q, hq, hb⟩
    · rw [Nat.testBit_lor, Bool.or_eq_true] at h1
      rcases h1 with ha | hp
      · exact Or.inl ha
      · exact Or.inr ⟨p, by simp, hp⟩
    · exact Or.inr ⟨q, by simp [hq], hb⟩

private lemma M_prime_iff {i : ℕ} (hi1 : 1 ≤ i) (hiL : i < L) :
    (2 * i + 1).Prime ↔ M.testBit i = true := by
  constructor
  · intro hp
    by_contra hM
    have hMf : M.testBit i = false := Bool.eq_false_iff.mpr hM
    have hmask : (pow2 L - 2).testBit i = true := by
      have heq : pow2 L - 2 = 2 * (2 ^ (L - 1) - 1) := by
        rw [pow2_eq (by simp [L])]
        have : 2 ^ L = 2 * 2 ^ (L - 1) := by
          have : L = (L - 1) + 1 := by simp [L]
          conv_lhs => rw [this, pow_succ']
        omega
      rw [heq]
      have : 2 * (2 ^ (L - 1) - 1) = 0 + 2 ^ 1 * (2 ^ (L - 1) - 1) := by ring
      rw [this, testBit_add_mul_two_pow 0 _ 1 i (by norm_num)]
      rw [if_neg (by omega), Nat.testBit_two_pow_sub_one]
      simp only [decide_eq_true_eq]
      omega
    have hbit : ((M ||| allCover) &&& (pow2 L - 2)).testBit i = true := by
      rw [full_cover]; exact hmask
    rw [Nat.testBit_land, Nat.testBit_lor, hMf, Bool.false_or, Bool.and_eq_true] at hbit
    rcases testBit_foldl_lor oddPrimes 0 i hbit.1 with h0 | ⟨p, hpMem, hpb⟩
    · simp at h0
    · rcases oddPrimes_props p hpMem with ⟨hp3, hpB, hpOdd⟩
      rw [testBit_compMask hp3 hpOdd hpB hiL] at hpb
      simp only [decide_eq_true_eq] at hpb
      rcases hp.eq_one_or_self_of_dvd p hpb.1 with h1 | hs <;> omega
  · intro hM
    by_contra hnp
    have hm_gt : 1 < 2 * i + 1 := by omega
    have hq_prime : (2 * i + 1).minFac.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : (2 * i + 1).minFac ∣ (2 * i + 1) := Nat.minFac_dvd (2 * i + 1)
    have hq_sq : (2 * i + 1).minFac * (2 * i + 1).minFac ≤ 2 * i + 1 := by
      have := Nat.minFac_sq_le_self (by omega : 0 < 2 * i + 1) hnp
      rwa [sq] at this
    have hq_lt150 : (2 * i + 1).minFac < 150 := by
      by_contra hge
      have h150 : 150 * 150 ≤ (2 * i + 1).minFac * (2 * i + 1).minFac :=
        Nat.mul_le_mul (by omega) (by omega)
      have hi_lt : i < 11224 := hiL
      omega
    have hq_ne2 : (2 * i + 1).minFac ≠ 2 := by
      intro h2
      rw [h2] at hq_dvd
      omega
    have hq_mem : (2 * i + 1).minFac ∈ oddPrimes :=
      (oddPrimes_complete (2 * i + 1).minFac hq_lt150 hq_prime).resolve_left hq_ne2
    have hq_lt_m : (2 * i + 1).minFac < 2 * i + 1 := by
      rcases Nat.eq_or_lt_of_le (Nat.minFac_le (by omega : 0 < 2 * i + 1)) with heq | hlt
      · rw [heq] at hq_prime; exact absurd hq_prime hnp
      · exact hlt
    rcases oddPrimes_props (2 * i + 1).minFac hq_mem with ⟨hp3, hpB, hpOdd⟩
    have hno := (List.all_eq_true.mp no_overlap) (2 * i + 1).minFac hq_mem
    simp only [beq_iff_eq] at hno
    have hbit : (M &&& compMask (2 * i + 1).minFac).testBit i = false := by rw [hno]; simp
    rw [Nat.testBit_land, hM, Bool.true_and, testBit_compMask hp3 hpOdd hpB hiL] at hbit
    simp only [decide_eq_false_iff_not] at hbit
    exact hbit ⟨hq_dvd, hq_lt_m⟩

private def strictIn (prev hi : ℕ) : List ℕ → Bool
  | [] => true
  | i :: rest => decide (prev ≤ i) && decide (i < hi) && strictIn (i + 1) hi rest

private lemma strictIn_lb {p hi : ℕ} {xs : List ℕ}
    (hs : strictIn p hi xs = true) : ∀ x ∈ xs, p ≤ x := by
  induction xs generalizing p with
  | nil => intro x hx; simp at hx
  | cons a as iha =>
    simp only [strictIn, Bool.and_eq_true, decide_eq_true_eq] at hs
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hs.1.1
    · have := iha hs.2 x hx'; omega

private def sumPow2Sub (lo : ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: rest => (1 <<< (i - lo)) + sumPow2Sub lo rest

private lemma dvd_sumPow2Sub {lo prev hi : ℕ} {is : List ℕ}
    (hs : strictIn prev hi is = true) :
    2 ^ (prev - lo) ∣ sumPow2Sub lo is := by
  induction is generalizing prev with
  | nil => simp [sumPow2Sub]
  | cons i rest ih =>
    simp only [strictIn, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases hs with ⟨⟨hpi, _⟩, hrest⟩
    unfold sumPow2Sub
    apply Nat.dvd_add
    · rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_dvd_pow 2 (by omega)
    · exact dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (ih hrest)

private lemma testBit_sumPow2Sub {lo prev hi : ℕ} {is : List ℕ}
    (hlp : lo ≤ prev) (hs : strictIn prev hi is = true) (t : ℕ) :
    (sumPow2Sub lo is).testBit t = decide (lo + t ∈ is) := by
  induction is generalizing prev with
  | nil => simp [sumPow2Sub]
  | cons i rest ih =>
    simp only [strictIn, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases hs with ⟨⟨hpi, _⟩, hrest⟩
    have hd : 2 ^ (i + 1 - lo) ∣ sumPow2Sub lo rest := dvd_sumPow2Sub hrest
    rcases hd with ⟨q, hq⟩
    have heq : sumPow2Sub lo (i :: rest) = 2 ^ (i - lo) + 2 ^ (i - lo + 1) * q := by
      unfold sumPow2Sub
      rw [Nat.shiftLeft_eq, one_mul, hq]
      have : i + 1 - lo = i - lo + 1 := by omega
      rw [this]
    have hlt : 2 ^ (i - lo) < 2 ^ (i - lo + 1) := by
      have hp : 0 < 2 ^ (i - lo) := by positivity
      rw [pow_succ]
      omega
    rw [heq, testBit_add_mul_two_pow _ _ (i - lo + 1) t hlt]
    split_ifs with ht
    · rw [Nat.testBit_two_pow]
      simp only [decide_eq_decide]
      constructor
      · intro he
        exact List.mem_cons.mpr (Or.inl (by omega))
      · intro hmem
        rcases List.mem_cons.mp hmem with he | hmem'
        · omega
        · exfalso
          have := strictIn_lb hrest (lo + t) hmem'
          omega
    · have hih := ih (by omega) hrest
      have hq_bit : q.testBit (t - (i - lo + 1)) = (sumPow2Sub lo rest).testBit t := by
        rw [hq, show i + 1 - lo = i - lo + 1 by omega]
        have h := testBit_add_mul_two_pow 0 q (i - lo + 1) t (by positivity)
        simp only [zero_add] at h
        rw [h, if_neg ht]
      rw [hq_bit, hih]
      simp only [decide_eq_decide, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (he | hmem')
        · omega
        · exact hmem'

private def checkChunk (c : ℕ × ℕ × ℕ × List ℕ) : Bool :=
  let (_, lo, hi, is) := c
  decide (lo ≤ hi) &&
    strictIn lo hi is &&
    (sumPow2Sub lo is == (M >>> lo) &&& ((1 <<< (hi - lo)) - 1))

private def checkChunksSeq : ℕ → ℕ → List (ℕ × ℕ × ℕ × List ℕ) → Bool
  | _, lo, [] => lo == L
  | j, lo, (j0, lo', hi, is) :: rest =>
    (j == j0) && (lo == lo') && checkChunk (j0, lo', hi, is) &&
      checkChunksSeq (j + is.length) hi rest

private def is0 : List ℕ := [1, 2, 3, 5, 6, 8, 9, 11, 14, 15, 18, 20, 21, 23, 26, 29, 30, 33, 35, 36, 39, 41, 44, 48, 50, 51, 53, 54, 56, 63, 65, 68, 69, 74, 75, 78, 81, 83, 86, 89, 90, 95, 96, 98, 99, 105, 111, 113, 114, 116, 119, 120, 125, 128, 131, 134, 135, 138, 140, 141, 146, 153, 155, 156]
private def is1 : List ℕ := [158, 165, 168, 173, 174, 176, 179, 183, 186, 189, 191, 194, 198, 200, 204, 209, 210, 215, 216, 219, 221, 224, 228, 230, 231, 233, 239, 243, 245, 249, 251, 254, 260, 261, 270, 273, 278, 281, 284, 285, 288, 293, 296, 299, 300, 303, 306, 308, 309, 315, 320, 321, 323, 326, 329, 330, 336, 338, 341, 345, 350, 354, 359, 363]
private def is2 : List ℕ := [366, 369, 371, 375, 378, 380, 384, 386, 393, 398, 404, 405, 410, 411, 413, 414, 419, 426, 428, 429, 431, 438, 440, 441, 443, 453, 455, 459, 464, 468, 470, 473, 476, 483, 485, 488, 491, 495, 498, 504, 506, 509, 510, 515, 516, 519, 524, 525, 530, 531, 534, 543, 545, 546, 548, 551, 554, 558, 561, 564, 575, 576, 581, 585]
private def is3 : List ℕ := [590, 593, 596, 600, 606, 608, 611, 614, 615, 618, 624, 629, 638, 639, 641, 644, 645, 648, 650, 651, 653, 659, 660, 663, 680, 683, 686, 690, 699, 704, 711, 713, 714, 716, 719, 723, 725, 726, 729, 735, 740, 741, 743, 744, 746, 749, 755, 761, 765, 771, 774, 776, 779, 783, 785, 789, 791, 798, 800, 803, 804, 806, 809, 810]
private def is4 : List ℕ := [813, 818, 828, 831, 833, 834, 846, 848, 849, 854, 860, 861, 866, 870, 873, 876, 879, 888, 891, 893, 894, 900, 905, 911, 915, 923, 930, 933, 935, 936, 938, 939, 944, 950, 953, 956, 965, 966, 974, 975, 986, 989, 993, 996, 998, 999, 1001, 1005, 1008, 1013, 1014, 1019, 1026, 1031, 1034, 1040, 1041, 1043, 1044, 1049, 1055, 1056, 1064, 1065]
private def is5 : List ℕ := [1068, 1070, 1071, 1076, 1080, 1089, 1101, 1103, 1106, 1110, 1118, 1119, 1121, 1125, 1133, 1134, 1136, 1140, 1143, 1146, 1148, 1154, 1155, 1166, 1169, 1170, 1173, 1175, 1178, 1185, 1188, 1190, 1191, 1194, 1196, 1199, 1205, 1208, 1211, 1218, 1220, 1223, 1229, 1233, 1236, 1238, 1251, 1260, 1265, 1269, 1271, 1274, 1275, 1278, 1289, 1295, 1296, 1304, 1308, 1310, 1316, 1323, 1328, 1329]
private def is6 : List ℕ := [1331, 1335, 1338, 1341, 1343, 1344, 1346, 1349, 1353, 1355, 1356, 1359, 1364, 1365, 1370, 1374, 1376, 1383, 1388, 1394, 1395, 1398, 1400, 1401, 1409, 1416, 1418, 1421, 1425, 1428, 1430, 1439, 1443, 1448, 1451, 1454, 1458, 1463, 1469, 1476, 1478, 1481, 1484, 1485, 1499, 1500, 1505, 1509, 1511, 1518, 1520, 1524, 1530, 1533, 1539, 1541, 1544, 1554, 1559, 1560, 1568, 1581, 1583, 1584]
private def is7 : List ℕ := [1590, 1593, 1595, 1601, 1604, 1608, 1610, 1614, 1625, 1626, 1628, 1629, 1635, 1649, 1650, 1653, 1656, 1659, 1661, 1664, 1665, 1671, 1673, 1679, 1680, 1685, 1686, 1694, 1695, 1703, 1706, 1716, 1724, 1728, 1730, 1731, 1733, 1734, 1745, 1749, 1755, 1758, 1763, 1764, 1766, 1769, 1770, 1773, 1778, 1779, 1785, 1790, 1791, 1796, 1803, 1806, 1808, 1811, 1815, 1818, 1821, 1829, 1835, 1836]
private def is8 : List ℕ := [1838, 1845, 1848, 1850, 1854, 1859, 1863, 1866, 1869, 1880, 1883, 1884, 1889, 1896, 1898, 1901, 1910, 1911, 1916, 1923, 1925, 1926, 1931, 1938, 1940, 1944, 1953, 1955, 1958, 1959, 1961, 1964, 1965, 1971, 1973, 1983, 1994, 2000, 2001, 2003, 2006, 2009, 2010, 2013, 2024, 2025, 2028, 2036, 2039, 2045, 2046, 2049, 2055, 2063, 2064, 2066, 2069, 2076, 2078, 2079, 2088, 2100, 2105, 2108]
private def is9 : List ℕ := [2109, 2114, 2115, 2120, 2121, 2126, 2129, 2130, 2135, 2136, 2141, 2144, 2148, 2163, 2168, 2169, 2174, 2178, 2181, 2186, 2195, 2198, 2204, 2210, 2211, 2220, 2223, 2225, 2228, 2231, 2240, 2241, 2246, 2253, 2256, 2258, 2259, 2261, 2273, 2274, 2280, 2283, 2291, 2295, 2298, 2301, 2310, 2318, 2319, 2321, 2324, 2325, 2328, 2331, 2336, 2339, 2345, 2351, 2360, 2361, 2364, 2366, 2375, 2379]
private def is10 : List ℕ := [2391, 2393, 2394, 2396, 2399, 2400, 2406, 2408, 2415, 2430, 2435, 2438, 2444, 2451, 2454, 2459, 2465, 2466, 2468, 2471, 2475, 2478, 2483, 2484, 2486, 2493, 2496, 2499, 2501, 2504, 2505, 2510, 2511, 2519, 2525, 2529, 2538, 2540, 2543, 2549, 2550, 2553, 2556, 2559, 2573, 2576, 2583, 2585, 2589, 2594, 2598, 2604, 2613, 2615, 2616, 2618, 2630, 2636, 2639, 2640, 2648, 2651, 2654, 2661]
private def is11 : List ℕ := [2666, 2673, 2675, 2690, 2693, 2696, 2699, 2703, 2706, 2708, 2709, 2715, 2718, 2720, 2721, 2724, 2735, 2738, 2739, 2741, 2750, 2751, 2753, 2759, 2760, 2763, 2765, 2778, 2781, 2784, 2786, 2790, 2795, 2811, 2819, 2820, 2823, 2825, 2826, 2828, 2829, 2834, 2841, 2844, 2846, 2850, 2855, 2858, 2868, 2870, 2871, 2874, 2889, 2891, 2895, 2900, 2903, 2906, 2910, 2913, 2919, 2921, 2924, 2925]
private def is12 : List ℕ := [2928, 2930, 2933, 2934, 2939, 2940, 2948, 2951, 2961, 2963, 2969, 2976, 2990, 2993, 3003, 3005, 3014, 3018, 3021, 3023, 3026, 3033, 3036, 3039, 3044, 3045, 3050, 3056, 3060, 3065, 3066, 3071, 3075, 3081, 3086, 3098, 3099, 3101, 3105, 3108, 3110, 3114, 3123, 3128, 3131, 3134, 3135, 3138, 3143, 3149, 3150, 3155, 3158, 3161, 3164, 3168, 3171, 3176, 3179, 3180, 3183, 3186, 3189, 3194]
private def is13 : List ℕ := [3198, 3210, 3213, 3224, 3225, 3234, 3236, 3240, 3245, 3260, 3264, 3273, 3275, 3276, 3281, 3284, 3285, 3288, 3290, 3299, 3303, 3309, 3318, 3326, 3329, 3330, 3336, 3339, 3344, 3345, 3350, 3351, 3354, 3359, 3366, 3368, 3380, 3381, 3389, 3390, 3395, 3396, 3401, 3411, 3413, 3414, 3416, 3420, 3428, 3431, 3434, 3435, 3441, 3449, 3453, 3455, 3458, 3473, 3474, 3479, 3480, 3483, 3485, 3488]
private def is14 : List ℕ := [3491, 3495, 3498, 3500, 3506, 3509, 3513, 3519, 3521, 3528, 3534, 3539, 3551, 3554, 3560, 3563, 3564, 3575, 3579, 3588, 3593, 3596, 3603, 3605, 3606, 3609, 3614, 3618, 3621, 3623, 3626, 3641, 3648, 3653, 3654, 3660, 3665, 3666, 3674, 3675, 3684, 3696, 3705, 3708, 3716, 3725, 3728, 3729, 3738, 3740, 3743, 3744, 3749, 3753, 3758, 3761, 3764, 3768, 3770, 3773, 3774, 3779, 3780, 3786]
private def is15 : List ℕ := [3788, 3791, 3794, 3795, 3801, 3803, 3810, 3819, 3821, 3824, 3834, 3836, 3840, 3843, 3845, 3849, 3851, 3858, 3861, 3863, 3870, 3876, 3878, 3879, 3894, 3896, 3908, 3911, 3914, 3920, 3926, 3933, 3936, 3938, 3939, 3941, 3950, 3953, 3959, 3963, 3966, 3968, 3974, 3975, 3981, 3996, 4004, 4005, 4008, 4019, 4026, 4029, 4034, 4040, 4043, 4044, 4046, 4050, 4055, 4058, 4061, 4073, 4080, 4083]
private def is16 : List ℕ := [4085, 4089, 4095, 4104, 4109, 4110, 4115, 4116, 4118, 4121, 4131, 4134, 4136, 4143, 4145, 4146, 4148, 4155, 4158, 4164, 4176, 4181, 4184, 4188, 4193, 4194, 4209, 4211, 4214, 4215, 4221, 4223, 4230, 4233, 4250, 4256, 4260, 4263, 4268, 4269, 4271, 4281, 4286, 4290, 4298, 4299, 4304, 4311, 4313, 4314, 4320, 4323, 4331, 4334, 4338, 4340, 4344, 4346, 4349, 4353, 4356, 4359, 4365, 4368]
private def is17 : List ℕ := [4370, 4373, 4376, 4380, 4389, 4391, 4401, 4403, 4409, 4410, 4415, 4418, 4419, 4424, 4430, 4431, 4433, 4443, 4446, 4461, 4464, 4466, 4470, 4475, 4481, 4484, 4485, 4499, 4500, 4503, 4505, 4506, 4514, 4520, 4521, 4524, 4529, 4533, 4545, 4551, 4554, 4563, 4566, 4568, 4575, 4578, 4580, 4586, 4590, 4593, 4599, 4601, 4604, 4610, 4613, 4619, 4620, 4628, 4638, 4640, 4641, 4646, 4655, 4659]
private def is18 : List ℕ := [4661, 4668, 4670, 4671, 4674, 4685, 4688, 4695, 4698, 4701, 4706, 4709, 4710, 4715, 4716, 4718, 4719, 4730, 4731, 4733, 4736, 4739, 4745, 4748, 4755, 4760, 4766, 4769, 4773, 4775, 4793, 4800, 4806, 4809, 4811, 4814, 4815, 4821, 4824, 4830, 4838, 4839, 4844, 4848, 4859, 4860, 4866, 4869, 4871, 4874, 4883, 4884, 4890, 4893, 4895, 4901, 4905, 4908, 4914, 4916, 4919, 4925, 4928, 4929]
private def is19 : List ℕ := [4935, 4941, 4943, 4950, 4953, 4961, 4964, 4965, 4970, 4974, 4983, 4986, 5003, 5004, 5018, 5019, 5030, 5033, 5034, 5039, 5045, 5046, 5049, 5051, 5055, 5066, 5069, 5070, 5075, 5079, 5081, 5084, 5088, 5090, 5096, 5105, 5111, 5121, 5123, 5126, 5129, 5133, 5135, 5136, 5144, 5150, 5151, 5156, 5160, 5165, 5166, 5168, 5171, 5178, 5184, 5195, 5199, 5213, 5214, 5216, 5226, 5228, 5229, 5231]
private def is20 : List ℕ := [5238, 5243, 5249, 5250, 5256, 5264, 5265, 5279, 5283, 5294, 5298, 5300, 5303, 5306, 5313, 5315, 5319, 5325, 5328, 5331, 5333, 5343, 5345, 5354, 5355, 5361, 5364, 5366, 5369, 5376, 5385, 5390, 5394, 5399, 5415, 5418, 5423, 5426, 5429, 5430, 5433, 5441, 5444, 5445, 5451, 5454, 5468, 5469, 5474, 5478, 5486, 5489, 5493, 5496, 5501, 5513, 5523, 5528, 5529, 5534, 5535, 5541, 5543, 5546]
private def is21 : List ℕ := [5556, 5558, 5559, 5565, 5574, 5579, 5580, 5585, 5586, 5588, 5598, 5606, 5619, 5621, 5625, 5628, 5630, 5636, 5639, 5643, 5649, 5655, 5658, 5660, 5664, 5675, 5676, 5684, 5691, 5696, 5699, 5705, 5711, 5718, 5721, 5723, 5733, 5735, 5741, 5744, 5745, 5748, 5751, 5759, 5763, 5774, 5775, 5789, 5793, 5796, 5798, 5808, 5810, 5816, 5828, 5838, 5840, 5844, 5849, 5850, 5858, 5859, 5865, 5871]
private def is22 : List ℕ := [5888, 5889, 5891, 5894, 5900, 5903, 5906, 5910, 5913, 5915, 5916, 5919, 5931, 5933, 5943, 5948, 5951, 5954, 5961, 5963, 5966, 5969, 5970, 5976, 5979, 5984, 5985, 5990, 5993, 6003, 6005, 6018, 6020, 6021, 6024, 6035, 6036, 6048, 6050, 6053, 6054, 6056, 6059, 6071, 6074, 6078, 6080, 6081, 6098, 6101, 6105, 6113, 6119, 6120, 6125, 6126, 6131, 6134, 6138, 6140, 6144, 6150, 6161, 6164]
private def is23 : List ℕ := [6171, 6173, 6186, 6188, 6189, 6195, 6200, 6204, 6206, 6210, 6216, 6218, 6225, 6228, 6236, 6239, 6243, 6245, 6248, 6251, 6255, 6258, 6263, 6269, 6270, 6273, 6276, 6284, 6288, 6291, 6294, 6300, 6305, 6306, 6309, 6318, 6320, 6323, 6326, 6329, 6335, 6344, 6348, 6351, 6356, 6360, 6369, 6371, 6378, 6381, 6390, 6395, 6399, 6404, 6410, 6411, 6414, 6420, 6426, 6444, 6446, 6449, 6453, 6455]
private def is24 : List ℕ := [6458, 6459, 6461, 6470, 6476, 6479, 6483, 6486, 6489, 6491, 6500, 6501, 6503, 6504, 6516, 6518, 6521, 6524, 6531, 6546, 6549, 6551, 6554, 6560, 6563, 6573, 6575, 6579, 6581, 6585, 6588, 6591, 6593, 6608, 6609, 6614, 6620, 6624, 6629, 6633, 6645, 6648, 6654, 6656, 6663, 6665, 6668, 6669, 6683, 6690, 6698, 6699, 6705, 6708, 6710, 6720, 6725, 6728, 6731, 6734, 6738, 6743, 6749, 6756]
private def is25 : List ℕ := [6761, 6768, 6776, 6783, 6788, 6795, 6798, 6806, 6809, 6813, 6816, 6824, 6834, 6839, 6840, 6843, 6845, 6846, 6848, 6854, 6855, 6860, 6861, 6864, 6875, 6878, 6879, 6881, 6890, 6894, 6899, 6903, 6914, 6915, 6920, 6929, 6936, 6938, 6939, 6941, 6950, 6951, 6953, 6956, 6960, 6965, 6966, 6981, 6983, 6998, 6999, 7004, 7005, 7014, 7016, 7025, 7028, 7035, 7040, 7041, 7043, 7053, 7071, 7074]
private def is26 : List ℕ := [7076, 7079, 7086, 7088, 7098, 7103, 7110, 7121, 7124, 7125, 7140, 7146, 7151, 7160, 7161, 7163, 7170, 7173, 7184, 7193, 7194, 7200, 7203, 7205, 7209, 7211, 7215, 7218, 7223, 7224, 7230, 7239, 7244, 7251, 7259, 7266, 7268, 7271, 7274, 7275, 7278, 7280, 7281, 7295, 7296, 7310, 7313, 7314, 7316, 7319, 7326, 7328, 7334, 7341, 7349, 7356, 7358, 7361, 7365, 7368, 7370, 7373, 7376, 7379]
private def is27 : List ℕ := [7383, 7385, 7389, 7391, 7398, 7406, 7410, 7413, 7415, 7421, 7425, 7433, 7434, 7439, 7443, 7445, 7448, 7461, 7464, 7469, 7473, 7475, 7478, 7484, 7491, 7506, 7508, 7515, 7526, 7530, 7536, 7538, 7541, 7545, 7550, 7553, 7560, 7565, 7568, 7569, 7574, 7580, 7586, 7593, 7596, 7599, 7608, 7613, 7616, 7620, 7629, 7631, 7634, 7635, 7638, 7643, 7644, 7649, 7653, 7656, 7659, 7664, 7665, 7674]
private def is28 : List ℕ := [7679, 7680, 7686, 7688, 7691, 7695, 7700, 7706, 7713, 7719, 7721, 7725, 7730, 7733, 7736, 7746, 7748, 7755, 7763, 7770, 7775, 7779, 7784, 7790, 7791, 7800, 7803, 7809, 7814, 7820, 7821, 7823, 7824, 7830, 7833, 7835, 7839, 7841, 7863, 7865, 7866, 7868, 7869, 7874, 7880, 7883, 7886, 7893, 7895, 7898, 7901, 7904, 7908, 7911, 7929, 7938, 7940, 7943, 7944, 7950, 7953, 7956, 7959, 7961]
private def is29 : List ℕ := [7968, 7979, 7985, 7986, 7995, 8000, 8003, 8016, 8028, 8030, 8031, 8033, 8034, 8036, 8043, 8045, 8048, 8051, 8055, 8063, 8069, 8070, 8091, 8093, 8094, 8096, 8108, 8111, 8114, 8115, 8124, 8126, 8133, 8136, 8150, 8159, 8166, 8169, 8174, 8180, 8181, 8184, 8190, 8205, 8208, 8210, 8213, 8216, 8223, 8225, 8226, 8238, 8240, 8243, 8246, 8259, 8264, 8273, 8276, 8280, 8283, 8286, 8301, 8303]
private def is30 : List ℕ := [8309, 8315, 8316, 8324, 8325, 8328, 8330, 8336, 8345, 8346, 8349, 8351, 8364, 8370, 8373, 8379, 8381, 8393, 8405, 8411, 8414, 8415, 8421, 8435, 8439, 8441, 8444, 8450, 8451, 8460, 8463, 8465, 8468, 8471, 8481, 8489, 8490, 8493, 8496, 8505, 8510, 8513, 8514, 8516, 8520, 8523, 8526, 8538, 8546, 8549, 8553, 8558, 8561, 8568, 8579, 8583, 8591, 8594, 8595, 8601, 8603, 8604, 8615, 8619]
private def is31 : List ℕ := [8628, 8645, 8646, 8649, 8658, 8660, 8663, 8666, 8670, 8675, 8679, 8688, 8691, 8693, 8694, 8696, 8700, 8708, 8709, 8715, 8721, 8724, 8733, 8735, 8738, 8741, 8744, 8745, 8748, 8754, 8759, 8769, 8775, 8784, 8786, 8789, 8790, 8798, 8799, 8804, 8811, 8813, 8828, 8829, 8834, 8840, 8841, 8853, 8856, 8864, 8868, 8873, 8874, 8880, 8891, 8894, 8895, 8903, 8913, 8918, 8919, 8925, 8931, 8940]
private def is32 : List ℕ := [8945, 8951, 8954, 8955, 8960, 8961, 8964, 8969, 8978, 8979, 8985, 8988, 8990, 8993, 8994, 9006, 9020, 9021, 9023, 9024, 9029, 9030, 9038, 9044, 9048, 9059, 9060, 9063, 9065, 9066, 9071, 9074, 9084, 9090, 9095, 9099, 9105, 9108, 9111, 9114, 9116, 9125, 9126, 9128, 9134, 9143, 9144, 9150, 9153, 9155, 9156, 9164, 9170, 9176, 9183, 9185, 9189, 9198, 9200, 9206, 9213, 9216, 9219, 9221]
private def is33 : List ℕ := [9225, 9228, 9230, 9240, 9246, 9251, 9258, 9260, 9261, 9269, 9270, 9276, 9291, 9293, 9296, 9308, 9318, 9330, 9335, 9339, 9345, 9350, 9356, 9359, 9365, 9371, 9374, 9378, 9386, 9393, 9396, 9398, 9401, 9419, 9429, 9434, 9449, 9455, 9456, 9458, 9459, 9473, 9479, 9486, 9489, 9500, 9504, 9506, 9515, 9518, 9525, 9534, 9536, 9539, 9540, 9543, 9560, 9569, 9570, 9578, 9581, 9590, 9591, 9603]
private def is34 : List ℕ := [9605, 9606, 9609, 9615, 9618, 9624, 9629, 9633, 9636, 9644, 9650, 9654, 9659, 9666, 9686, 9689, 9690, 9693, 9695, 9701, 9708, 9710, 9711, 9713, 9714, 9716, 9720, 9723, 9728, 9731, 9734, 9735, 9738, 9741, 9744, 9750, 9753, 9765, 9770, 9771, 9776, 9779, 9785, 9788, 9791, 9798, 9801, 9804, 9830, 9840, 9843, 9848, 9849, 9854, 9858, 9863, 9869, 9875, 9876, 9879, 9881, 9888, 9896, 9900]
private def is35 : List ℕ := [9906, 9909, 9920, 9921, 9926, 9930, 9933, 9944, 9945, 9956, 9959, 9963, 9968, 9974, 9980, 9981, 9986, 9989, 9995, 9996, 9998, 10005, 10010, 10011, 10014, 10023, 10025, 10031, 10035, 10044, 10050, 10053, 10056, 10058, 10061, 10064, 10071, 10073, 10074, 10080, 10086, 10088, 10091, 10100, 10109, 10115, 10116, 10124, 10130, 10134, 10143, 10148, 10161, 10163, 10166, 10170, 10173, 10176, 10178, 10179, 10184, 10194, 10196, 10199]
private def is36 : List ℕ := [10203, 10205, 10215, 10220, 10221, 10238, 10239, 10241, 10253, 10254, 10260, 10266, 10271, 10274, 10275, 10281, 10296, 10299, 10305, 10313, 10319, 10320, 10331, 10340, 10346, 10353, 10358, 10359, 10365, 10371, 10373, 10374, 10376, 10379, 10385, 10386, 10394, 10403, 10404, 10424, 10428, 10436, 10439, 10443, 10448, 10449, 10451, 10460, 10464, 10469, 10473, 10479, 10481, 10490, 10491, 10500, 10505, 10506, 10508, 10509, 10511, 10515, 10529, 10530]
private def is37 : List ℕ := [10533, 10544, 10550, 10553, 10560, 10569, 10571, 10574, 10578, 10581, 10584, 10589, 10593, 10595, 10596, 10605, 10610, 10613, 10623, 10634, 10638, 10641, 10656, 10658, 10659, 10661, 10670, 10673, 10688, 10689, 10691, 10695, 10698, 10700, 10703, 10709, 10716, 10733, 10740, 10743, 10745, 10746, 10749, 10751, 10758, 10760, 10761, 10764, 10778, 10779, 10781, 10784, 10788, 10793, 10794, 10799, 10800, 10805, 10806, 10808, 10823, 10824, 10830, 10836]
private def is38 : List ℕ := [10841, 10850, 10856, 10863, 10868, 10869, 10875, 10878, 10883, 10886, 10893, 10899, 10901, 10908, 10910, 10919, 10920, 10925, 10929, 10931, 10935, 10940, 10946, 10955, 10964, 10968, 10971, 10980, 10988, 10995, 10998, 11001, 11006, 11013, 11015, 11018, 11019, 11025, 11031, 11033, 11036, 11039, 11045, 11046, 11054, 11055, 11061, 11064, 11066, 11073, 11076, 11078, 11079, 11085, 11094, 11096, 11114, 11123, 11129, 11135, 11136, 11138, 11139, 11141]
private def is39 : List ℕ := [11145, 11151, 11153, 11171, 11174, 11183, 11184, 11190, 11195, 11198, 11204, 11216, 11220, 11223]

private lemma c0_ok : checkChunk (1, 1, 157, is0) = true := rfl
private lemma c1_ok : checkChunk (65, 157, 364, is1) = true := rfl
private lemma c2_ok : checkChunk (129, 364, 586, is2) = true := rfl
private lemma c3_ok : checkChunk (193, 586, 811, is3) = true := rfl
private lemma c4_ok : checkChunk (257, 811, 1066, is4) = true := rfl
private lemma c5_ok : checkChunk (321, 1066, 1330, is5) = true := rfl
private lemma c6_ok : checkChunk (385, 1330, 1585, is6) = true := rfl
private lemma c7_ok : checkChunk (449, 1585, 1837, is7) = true := rfl
private lemma c8_ok : checkChunk (513, 1837, 2109, is8) = true := rfl
private lemma c9_ok : checkChunk (577, 2109, 2380, is9) = true := rfl
private lemma c10_ok : checkChunk (641, 2380, 2662, is10) = true := rfl
private lemma c11_ok : checkChunk (705, 2662, 2926, is11) = true := rfl
private lemma c12_ok : checkChunk (769, 2926, 3195, is12) = true := rfl
private lemma c13_ok : checkChunk (833, 3195, 3489, is13) = true := rfl
private lemma c14_ok : checkChunk (897, 3489, 3787, is14) = true := rfl
private lemma c15_ok : checkChunk (961, 3787, 4084, is15) = true := rfl
private lemma c16_ok : checkChunk (1025, 4084, 4369, is16) = true := rfl
private lemma c17_ok : checkChunk (1089, 4369, 4660, is17) = true := rfl
private lemma c18_ok : checkChunk (1153, 4660, 4930, is18) = true := rfl
private lemma c19_ok : checkChunk (1217, 4930, 5232, is19) = true := rfl
private lemma c20_ok : checkChunk (1281, 5232, 5547, is20) = true := rfl
private lemma c21_ok : checkChunk (1345, 5547, 5872, is21) = true := rfl
private lemma c22_ok : checkChunk (1409, 5872, 6165, is22) = true := rfl
private lemma c23_ok : checkChunk (1473, 6165, 6456, is23) = true := rfl
private lemma c24_ok : checkChunk (1537, 6456, 6757, is24) = true := rfl
private lemma c25_ok : checkChunk (1601, 6757, 7075, is25) = true := rfl
private lemma c26_ok : checkChunk (1665, 7075, 7380, is26) = true := rfl
private lemma c27_ok : checkChunk (1729, 7380, 7675, is27) = true := rfl
private lemma c28_ok : checkChunk (1793, 7675, 7962, is28) = true := rfl
private lemma c29_ok : checkChunk (1857, 7962, 8304, is29) = true := rfl
private lemma c30_ok : checkChunk (1921, 8304, 8620, is30) = true := rfl
private lemma c31_ok : checkChunk (1985, 8620, 8941, is31) = true := rfl
private lemma c32_ok : checkChunk (2049, 8941, 9222, is32) = true := rfl
private lemma c33_ok : checkChunk (2113, 9222, 9604, is33) = true := rfl
private lemma c34_ok : checkChunk (2177, 9604, 9901, is34) = true := rfl
private lemma c35_ok : checkChunk (2241, 9901, 10200, is35) = true := rfl
private lemma c36_ok : checkChunk (2305, 10200, 10531, is36) = true := rfl
private lemma c37_ok : checkChunk (2369, 10531, 10837, is37) = true := rfl
private lemma c38_ok : checkChunk (2433, 10837, 11142, is38) = true := rfl
private lemma c39_ok : checkChunk (2497, 11142, 11224, is39) = true := rfl

private lemma is0_len : is0.length = 64 := rfl
private lemma is1_len : is1.length = 64 := rfl
private lemma is2_len : is2.length = 64 := rfl
private lemma is3_len : is3.length = 64 := rfl
private lemma is4_len : is4.length = 64 := rfl
private lemma is5_len : is5.length = 64 := rfl
private lemma is6_len : is6.length = 64 := rfl
private lemma is7_len : is7.length = 64 := rfl
private lemma is8_len : is8.length = 64 := rfl
private lemma is9_len : is9.length = 64 := rfl
private lemma is10_len : is10.length = 64 := rfl
private lemma is11_len : is11.length = 64 := rfl
private lemma is12_len : is12.length = 64 := rfl
private lemma is13_len : is13.length = 64 := rfl
private lemma is14_len : is14.length = 64 := rfl
private lemma is15_len : is15.length = 64 := rfl
private lemma is16_len : is16.length = 64 := rfl
private lemma is17_len : is17.length = 64 := rfl
private lemma is18_len : is18.length = 64 := rfl
private lemma is19_len : is19.length = 64 := rfl
private lemma is20_len : is20.length = 64 := rfl
private lemma is21_len : is21.length = 64 := rfl
private lemma is22_len : is22.length = 64 := rfl
private lemma is23_len : is23.length = 64 := rfl
private lemma is24_len : is24.length = 64 := rfl
private lemma is25_len : is25.length = 64 := rfl
private lemma is26_len : is26.length = 64 := rfl
private lemma is27_len : is27.length = 64 := rfl
private lemma is28_len : is28.length = 64 := rfl
private lemma is29_len : is29.length = 64 := rfl
private lemma is30_len : is30.length = 64 := rfl
private lemma is31_len : is31.length = 64 := rfl
private lemma is32_len : is32.length = 64 := rfl
private lemma is33_len : is33.length = 64 := rfl
private lemma is34_len : is34.length = 64 := rfl
private lemma is35_len : is35.length = 64 := rfl
private lemma is36_len : is36.length = 64 := rfl
private lemma is37_len : is37.length = 64 := rfl
private lemma is38_len : is38.length = 64 := rfl

private def primeChunks : List (ℕ × ℕ × ℕ × List ℕ) := [
  (1, 1, 157, is0),
  (65, 157, 364, is1),
  (129, 364, 586, is2),
  (193, 586, 811, is3),
  (257, 811, 1066, is4),
  (321, 1066, 1330, is5),
  (385, 1330, 1585, is6),
  (449, 1585, 1837, is7),
  (513, 1837, 2109, is8),
  (577, 2109, 2380, is9),
  (641, 2380, 2662, is10),
  (705, 2662, 2926, is11),
  (769, 2926, 3195, is12),
  (833, 3195, 3489, is13),
  (897, 3489, 3787, is14),
  (961, 3787, 4084, is15),
  (1025, 4084, 4369, is16),
  (1089, 4369, 4660, is17),
  (1153, 4660, 4930, is18),
  (1217, 4930, 5232, is19),
  (1281, 5232, 5547, is20),
  (1345, 5547, 5872, is21),
  (1409, 5872, 6165, is22),
  (1473, 6165, 6456, is23),
  (1537, 6456, 6757, is24),
  (1601, 6757, 7075, is25),
  (1665, 7075, 7380, is26),
  (1729, 7380, 7675, is27),
  (1793, 7675, 7962, is28),
  (1857, 7962, 8304, is29),
  (1921, 8304, 8620, is30),
  (1985, 8620, 8941, is31),
  (2049, 8941, 9222, is32),
  (2113, 9222, 9604, is33),
  (2177, 9604, 9901, is34),
  (2241, 9901, 10200, is35),
  (2305, 10200, 10531, is36),
  (2369, 10531, 10837, is37),
  (2433, 10837, 11142, is38),
  (2497, 11142, 11224, is39)
]

private lemma primeChunks_ok : checkChunksSeq 1 1 primeChunks = true := by
  simp only [primeChunks, checkChunksSeq, c0_ok, is0_len, c1_ok, is1_len, c2_ok, is2_len, c3_ok, is3_len, c4_ok, is4_len, c5_ok, is5_len, c6_ok, is6_len, c7_ok, is7_len, c8_ok, is8_len, c9_ok, is9_len, c10_ok, is10_len, c11_ok, is11_len, c12_ok, is12_len, c13_ok, is13_len, c14_ok, is14_len, c15_ok, is15_len, c16_ok, is16_len, c17_ok, is17_len, c18_ok, is18_len, c19_ok, is19_len, c20_ok, is20_len, c21_ok, is21_len, c22_ok, is22_len, c23_ok, is23_len, c24_ok, is24_len, c25_ok, is25_len, c26_ok, is26_len, c27_ok, is27_len, c28_ok, is28_len, c29_ok, is29_len, c30_ok, is30_len, c31_ok, is31_len, c32_ok, is32_len, c33_ok, is33_len, c34_ok, is34_len, c35_ok, is35_len, c36_ok, is36_len, c37_ok, is37_len, c38_ok, is38_len, c39_ok, Bool.and_true]
  rfl

private lemma count_prime_gap {u v : ℕ} (huv : u ≤ v)
    (hnp : ∀ m, u ≤ m → m < v → ¬ m.Prime) :
    Nat.count Nat.Prime v = Nat.count Nat.Prime u := by
  induction v with
  | zero =>
    have : u = 0 := by omega
    subst this; rfl
  | succ v ih =>
    rcases Nat.eq_or_lt_of_le huv with rfl | hlt
    · rfl
    · rw [Nat.count_succ, if_neg (hnp v (by omega) (by omega))]
      exact ih (by omega) (fun m h1 h2 => hnp m h1 (by omega))

private lemma not_prime_even {m : ℕ} (hge : 4 ≤ m) (he : m % 2 = 0) : ¬ m.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero he) with h1 | h2 <;> omega

private lemma chunk_spec {lo hi j : ℕ} {is : List ℕ}
    (hle : lo ≤ hi) (hlo1 : 1 ≤ lo) (_hhiL : hi ≤ L)
    (hs : strictIn lo hi is = true)
    (hiff : ∀ i, lo ≤ i → i < hi → ((2 * i + 1).Prime ↔ i ∈ is))
    (hcnt : Nat.count Nat.Prime (2 * lo + 1) = j) :
    (∀ t (ht : t < is.length), Nat.nth Nat.Prime (j + t) = 2 * is[t] + 1) ∧
    Nat.count Nat.Prime (2 * hi + 1) = j + is.length := by
  induction is generalizing lo j with
  | nil =>
    refine ⟨by intro t ht; simp at ht, ?_⟩
    simp only [List.length_nil, add_zero]
    rw [count_prime_gap (by omega : 2 * lo + 1 ≤ 2 * hi + 1)]
    · exact hcnt
    · intro m hm1 hm2
      by_cases he : m % 2 = 0
      · exact not_prime_even (by omega) he
      · have hmem := (hiff (m / 2) (by omega) (by omega)).mp
        intro hp
        have hm_eq : 2 * (m / 2) + 1 = m := by omega
        rw [hm_eq] at hmem
        exact List.not_mem_nil (hmem hp)
  | cons i rest ih =>
    simp only [strictIn, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases hs with ⟨⟨hloi, hihi⟩, hrest⟩
    have hgap : Nat.count Nat.Prime (2 * i + 1) = j := by
      rw [count_prime_gap (by omega : 2 * lo + 1 ≤ 2 * i + 1)]
      · exact hcnt
      · intro m hm1 hm2
        by_cases he : m % 2 = 0
        · exact not_prime_even (by omega) he
        · intro hp
          have hm_eq : 2 * (m / 2) + 1 = m := by omega
          have hmem_fn := (hiff (m / 2) (by omega) (by omega)).mp
          rw [hm_eq] at hmem_fn
          have hmem := hmem_fn hp
          rcases List.mem_cons.mp hmem with h_eq | h_r
          · omega
          · have := strictIn_lb hrest (m / 2) h_r
            omega
    have hip : (2 * i + 1).Prime := (hiff i hloi hihi).mpr (by simp)
    have hnth0 : Nat.nth Nat.Prime j = 2 * i + 1 := by
      rw [← hgap]
      exact Nat.nth_count hip
    have hcnt_next : Nat.count Nat.Prime (2 * (i + 1) + 1) = j + 1 := by
      have e1 : 2 * (i + 1) + 1 = (2 * i + 1) + 2 := by omega
      rw [e1, Nat.count_succ, if_neg (not_prime_even (by omega) (by omega)),
          Nat.count_succ, if_pos hip, hgap]
    have hiff_rest : ∀ x, i + 1 ≤ x → x < hi → ((2 * x + 1).Prime ↔ x ∈ rest) := by
      intro x hx1 hx2
      have h := hiff x (by omega) hx2
      simp only [List.mem_cons] at h
      constructor
      · intro hp
        rcases h.mp hp with h_eq | h_r
        · omega
        · exact h_r
      · intro hr; exact h.mpr (Or.inr hr)
    rcases ih (by omega) (by omega) hrest hiff_rest hcnt_next with ⟨hrest_nth, hrest_cnt⟩
    refine ⟨?_, by simp only [List.length_cons]; omega⟩
    intro t ht
    cases t with
    | zero => simpa using hnth0
    | succ t =>
      have ht' : t < rest.length := by simp at ht; omega
      have h := hrest_nth t ht'
      simpa [show j + (t + 1) = (j + 1) + t by omega] using h

private lemma checkChunk_iff {j0 lo hi : ℕ} {is : List ℕ}
    (hlo1 : 1 ≤ lo) (hhiL : hi ≤ L)
    (hc : checkChunk (j0, lo, hi, is) = true) :
    lo ≤ hi ∧ strictIn lo hi is = true ∧
      ∀ i, lo ≤ i → i < hi → ((2 * i + 1).Prime ↔ i ∈ is) := by
  simp only [checkChunk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  rcases hc with ⟨⟨hle, hs⟩, hmask⟩
  refine ⟨hle, hs, fun i hi1 hi2 => ?_⟩
  have ht := congrArg (fun x => x.testBit (i - lo)) hmask
  rw [testBit_sumPow2Sub le_rfl hs (i - lo), show lo + (i - lo) = i by omega] at ht
  rw [Nat.testBit_land, Nat.testBit_shiftRight, show lo + (i - lo) = i by omega,
      Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
      decide_eq_true (by omega : i - lo < hi - lo), Bool.and_true] at ht
  rw [M_prime_iff (by omega) (by omega), ← ht]
  simp

private def covBits (n lim : ℕ) : ℕ → List ℕ → ℕ → ℕ
  | _, [], mask => mask
  | j, i :: rest, mask =>
    let mask' := if j < lim then mask ||| (1 <<< (((j + 1) * (2 * i + 1)) % n)) else mask
    covBits n lim (j + 1) rest mask'

private lemma covBits_sound {n lim j0 : ℕ} {is : List ℕ} {mask r : ℕ}
    (hvalid : ∀ t (ht : t < is.length), Nat.nth Nat.Prime (j0 + t) = 2 * is[t] + 1)
    (hbit : (covBits n lim j0 is mask).testBit r = true) :
    mask.testBit r = true ∨
      ∃ k, 1 ≤ k ∧ k ≤ lim ∧ (k * Nat.nth Nat.Prime (k - 1)) % n = r := by
  induction is generalizing j0 mask with
  | nil => exact Or.inl hbit
  | cons i rest ih =>
    unfold covBits at hbit
    have hrest : ∀ t (ht : t < rest.length), Nat.nth Nat.Prime ((j0 + 1) + t) = 2 * rest[t] + 1 := by
      intro t ht
      have h := hvalid (t + 1) (by simp; omega)
      simpa [show j0 + (t + 1) = (j0 + 1) + t by omega] using h
    rcases ih hrest hbit with hm | hex
    · split_ifs at hm with hj
      · rw [Nat.testBit_lor, Bool.or_eq_true] at hm
        rcases hm with h0 | h1
        · exact Or.inl h0
        · right
          rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at h1
          have h0 := hvalid 0 (by simp)
          simp only [add_zero, List.getElem_cons_zero] at h0
          refine ⟨j0 + 1, by omega, by omega, ?_⟩
          simp only [Nat.add_sub_cancel, h0]
          exact h1
      · exact Or.inl hm
    · exact Or.inr hex

private def covChunks (n lim target mask : ℕ) : List (ℕ × ℕ × ℕ × List ℕ) → ℕ
  | [] => mask
  | (j0, _, _, is) :: rest =>
    if mask == target || lim ≤ j0 then mask
    else covChunks n lim target (covBits n lim j0 is mask) rest

private lemma covChunks_sound {n lim target mask j lo r : ℕ}
    {cs : List (ℕ × ℕ × ℕ × List ℕ)}
    (hlo1 : 1 ≤ lo)
    (hok : checkChunksSeq j lo cs = true)
    (hcnt : Nat.count Nat.Prime (2 * lo + 1) = j)
    (hbit : (covChunks n lim target mask cs).testBit r = true) :
    mask.testBit r = true ∨
      ∃ k, 1 ≤ k ∧ k ≤ lim ∧ (k * Nat.nth Nat.Prime (k - 1)) % n = r := by
  induction cs generalizing j lo mask with
  | nil => exact Or.inl hbit
  | cons c rest ih =>
    rcases c with ⟨j0, lo', hi, is⟩
    simp only [checkChunksSeq, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨hj, hlo⟩, hc⟩, hrest⟩
    subst hj; subst hlo
    have hhiL : hi ≤ L := by
      have aux : ∀ j' l' cs', checkChunksSeq j' l' cs' = true → l' ≤ L := by
        intro j' l' cs'
        induction cs' generalizing j' l' with
        | nil => simp [checkChunksSeq]; omega
        | cons d ds ihd =>
          rcases d with ⟨j1, l1, h1, xs⟩
          simp only [checkChunksSeq, Bool.and_eq_true, beq_iff_eq]
          intro ⟨⟨⟨_, hl1⟩, hc1⟩, hds⟩
          subst hl1
          simp only [checkChunk, Bool.and_eq_true, decide_eq_true_eq] at hc1
          have := ihd (j' + xs.length) h1 hds
          omega
      exact aux (j + is.length) hi rest hrest
    rcases checkChunk_iff hlo1 hhiL hc with ⟨hle, hs, hiff⟩
    rcases chunk_spec hle hlo1 hhiL hs hiff hcnt with ⟨hnth, hcnt_hi⟩
    unfold covChunks at hbit
    split_ifs at hbit
    · exact Or.inl hbit
    · rcases ih (by omega) hrest hcnt_hi hbit with hmid | hex
      · exact covBits_sound hnth hmid
      · exact Or.inr hex

private def checkN (n : ℕ) : Bool :=
  let lim := (n * n + 6) / 2
  let target := (1 <<< n) - 1
  covChunks n lim target (1 <<< (2 % n)) primeChunks == target

private lemma checkN_1_50 : allRange checkN 6 1 50 = true := rfl
private lemma checkN_51_100 : allRange checkN 6 51 50 = true := rfl
private lemma checkN_101_150 : allRange checkN 6 101 50 = true := rfl
private lemma checkN_151_200 : allRange checkN 6 151 50 = true := rfl
private lemma checkN_201_250 : allRange checkN 6 201 50 = true := rfl
private lemma checkN_251_300 : allRange checkN 6 251 50 = true := rfl

private lemma checkN_all {n : ℕ} (hn1 : 1 ≤ n) (hn300 : n ≤ 300) : checkN n = true := by
  by_cases h1 : n ≤ 50
  · exact allRange_spec checkN 6 1 50 (by norm_num) checkN_1_50 n hn1 (by omega)
  by_cases h2 : n ≤ 100
  · exact allRange_spec checkN 6 51 50 (by norm_num) checkN_51_100 n (by omega) (by omega)
  by_cases h3 : n ≤ 150
  · exact allRange_spec checkN 6 101 50 (by norm_num) checkN_101_150 n (by omega) (by omega)
  by_cases h4 : n ≤ 200
  · exact allRange_spec checkN 6 151 50 (by norm_num) checkN_151_200 n (by omega) (by omega)
  by_cases h5 : n ≤ 250
  · exact allRange_spec checkN 6 201 50 (by norm_num) checkN_201_250 n (by omega) (by omega)
  · exact allRange_spec checkN 6 251 50 (by norm_num) checkN_251_300 n (by omega) (by omega)

private lemma count_prime_three : Nat.count Nat.Prime 3 = 1 := by
  simp [Nat.count_succ, Nat.prime_two, Nat.not_prime_zero, Nat.not_prime_one]

end OMA.P_oeis_a232891_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a232891_R1_H1_R1.H1 := by
  intro n hpos hle r hr
  have hc := OMA.P_oeis_a232891_R1_H1_R1_H1.checkN_all hpos hle
  unfold OMA.P_oeis_a232891_R1_H1_R1_H1.checkN at hc
  simp only [beq_iff_eq] at hc
  have hbit : ((1 <<< n) - 1).testBit r = true := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hr
  rw [← hc] at hbit
  rcases OMA.P_oeis_a232891_R1_H1_R1_H1.covChunks_sound (by norm_num)
      OMA.P_oeis_a232891_R1_H1_R1_H1.primeChunks_ok
      OMA.P_oeis_a232891_R1_H1_R1_H1.count_prime_three hbit with h0 | ⟨k, hk1, hklim, hmod⟩
  · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at h0
    refine ⟨1, le_rfl, by rw [sq]; nlinarith, ?_⟩
    simp only [Nat.sub_self, Nat.nth_prime_zero_eq_two, one_mul]
    exact h0
  · exact ⟨k, hk1, by rw [sq]; omega, hmod⟩
