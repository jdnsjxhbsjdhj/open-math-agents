import OMAReductions.R_oeis_a237615_R1_H4_R1

/-!
# Step oeis-a237615.R1.H4.R1.H1

Proves that for every integer `n` with `15 < n ≤ 315`, there exists `k` with `0 < k < n`
such that `Nat.primeCounting k - 1` and `Nat.primeCounting (k * n)` are both prime.

Method:
- Certify a single 9728-bit odd-prime bitmask `M` (bit `i` marks primality of `2 * i + 1`
  for `1 ≤ i < 9728`) via disjointness from and union coverage with the composite
  geometric-progression masks of all 33 odd primes `< 140`.
- Compute prefix popcounts incrementally across sorted prime-plateau checkpoints using
  5-step SWAR lane-sum reduction on 1024-bit slices.
- Verify 11 `k`-plateaus and 66 `k * n`-plateaus
  (with zero-gap checks inside each plateau and primality checks via `M`), then verify all
  300 witnesses for `16 ≤ n ≤ 315` by kernel reduction.
-/

namespace OMA.S_oeis_a237615_R1_H4_R1_H1

private def L : ℕ := 9728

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
    · have hhalf : n / 2 < 2 ^ f := by rw [pow_succ] at hn; omega
      rw [pow2Aux_eq f (n / 2) hhalf, ← pow_add]
      congr 1; omega
    · have hhalf : n / 2 < 2 ^ f := by rw [pow_succ] at hn; omega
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
  | 0, i => by simp [geomRec]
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

private lemma testBit_mul_geomRec {w : ℕ} (hw : 0 < w) :
    ∀ m t, ((2 ^ w - 1) * geomRec (2 * w) m).testBit t =
      decide (t % (2 * w) < w ∧ t < m * (2 * w))
  | 0, t => by simp [geomRec]
  | m + 1, t => by
    simp only [geomRec]
    have hmul : (2 ^ w - 1) * (1 + 2 ^ (2 * w) * geomRec (2 * w) m) =
        (2 ^ w - 1) + 2 ^ (2 * w) * ((2 ^ w - 1) * geomRec (2 * w) m) := by ring
    rw [hmul]
    have hlt : 2 ^ w - 1 < 2 ^ (2 * w) := by
      have : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
      omega
    rw [testBit_add_mul_two_pow (2 ^ w - 1) ((2 ^ w - 1) * geomRec (2 * w) m) (2 * w) t hlt]
    split_ifs with ht
    · rw [Nat.testBit_two_pow_sub_one]
      simp [Nat.mod_eq_of_lt ht]
      have : 2 * w ≤ (m + 1) * (2 * w) := by rw [add_mul, one_mul]; omega
      omega
    · rw [testBit_mul_geomRec hw m (t - 2 * w)]
      simp only [decide_eq_decide]
      have hmod : (t - 2 * w) % (2 * w) = t % (2 * w) := by
        calc (t - 2 * w) % (2 * w)
            = ((t - 2 * w) + 2 * w) % (2 * w) := (Nat.add_mod_right _ _).symm
          _ = t % (2 * w) := by rw [Nat.sub_add_cancel (by omega)]
      rw [hmod]
      constructor
      · rintro ⟨hm, hl⟩; exact ⟨hm, by rw [add_mul, one_mul]; omega⟩
      · rintro ⟨hm, hl⟩; exact ⟨hm, by rw [add_mul, one_mul] at hl; omega⟩

private def oddPrimes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]

private lemma oddPrimes_props : ∀ p ∈ oddPrimes, 3 ≤ p ∧ p ≤ 139 ∧ p % 2 = 1 := by
  decide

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

private def isPrimeBool (q : ℕ) : Bool :=
  (2 ≤ q) && allRange (fun d => d * d > q || q % d != 0) 4 2 11

private lemma isPrimeBool_of_prime {q : ℕ} (hq : q.Prime) (hqB : q < 140) : isPrimeBool q = true := by
  have hall : allRange (fun d => d * d > q || q % d != 0) 4 2 11 = true := by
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
    intro d hd2 hd13
    by_cases hsq : d * d > q
    · simp [hsq]
    · simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
      right
      intro hmod
      have hdiv : d ∣ q := Nat.dvd_of_mod_eq_zero hmod
      rcases hq.eq_one_or_self_of_dvd d hdiv with h1 | hs
      · omega
      · subst hs; nlinarith [hq.two_le]
  unfold isPrimeBool
  simp [hq.two_le, hall]

private def inListBool (xs : List ℕ) (q : ℕ) : Bool := xs.any (fun x => x == q)

private lemma oddPrimes_complete : ∀ q < 140, Nat.Prime q → q = 2 ∨ q ∈ oddPrimes := by
  have h : allRange (fun q => !isPrimeBool q || (q == 2) || inListBool oddPrimes q) 8 0 140 = true :=
    rfl
  intro q hq hp
  have h1 := allRange_spec _ 8 0 140 (by norm_num) h q (Nat.zero_le q) (by omega)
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
    (hpB : p ≤ 139) (hi : i < L) :
    (compMask p).testBit i = decide (p ∣ 2 * i + 1 ∧ p < 2 * i + 1) := by
  unfold compMask
  set r := (3 * p - 1) / 2
  set k := (L - r + p - 1) / p
  have h2r : 2 * r + 1 = 3 * p := by omega
  have hrB : r ≤ 210 := by omega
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
  · have hlt : i < r := by omega
    simp only [decide_eq_false (by omega : ¬ r ≤ i), Bool.false_and]
    symm
    simp only [decide_eq_false_iff_not]
    rintro ⟨hd, hgt⟩
    rcases hd with ⟨q, hq⟩
    have hq1 : 1 < q := by nlinarith
    have hq3 : q < 3 := by nlinarith
    have hq2 : q = 2 := by omega
    subst hq2
    omega

private def M : ℕ := 0x916d020a6400004084410122104826800c02406010000994020480510024082000d820004200800025204044820904208840040100128001060340841005229204140228104101a41804160149208841004869801104061b0004006520c02130c82100820c20080c80106110120030430002810c065008200841324a01208301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e

private def allCover : ℕ := oddPrimes.foldl (fun acc p => acc ||| compMask p) 0

private lemma M_bit0 : M.testBit 0 = false := rfl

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
    · obtain ⟨hp3, hpB, hpOdd⟩ := oddPrimes_props p hpMem
      rw [testBit_compMask hp3 hpOdd hpB hiL] at hpb
      simp only [decide_eq_true_eq] at hpb
      rcases hp.eq_one_or_self_of_dvd p hpb.1 with h1 | hself <;> omega
  · intro hMt
    by_contra hnp
    set q := Nat.minFac (2 * i + 1)
    have hqp : q.Prime := Nat.minFac_prime (by omega)
    have hqd : q ∣ 2 * i + 1 := Nat.minFac_dvd (2 * i + 1)
    have hqsq : q * q ≤ 2 * i + 1 := by
      have := Nat.minFac_sq_le_self (by omega) hnp
      rwa [sq] at this
    have hqLt : q < 140 := by
      simp only [L] at hiL
      nlinarith
    have hqNe2 : q ≠ 2 := by
      intro h2; rw [h2] at hqd; omega
    have hqMem : q ∈ oddPrimes := by
      rcases oddPrimes_complete q hqLt hqp with h2 | hm
      · exact absurd h2 hqNe2
      · exact hm
    obtain ⟨hq3, hqB, hqOdd⟩ := oddPrimes_props q hqMem
    have hqLtN : q < 2 * i + 1 := by nlinarith [hqp.two_le]
    have hcb : (compMask q).testBit i = true := by
      rw [testBit_compMask hq3 hqOdd hqB hiL]
      exact decide_eq_true ⟨hqd, hqLtN⟩
    have hand0 : (M &&& compMask q) = 0 := by
      have hall := List.all_eq_true.mp no_overlap q hqMem
      exact beq_iff_eq.mp hall
    have htb : (M &&& compMask q).testBit i = true := by
      rw [Nat.testBit_land, hMt, hcb]; rfl
    rw [hand0] at htb
    simp at htb

private def bitSum (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | w + 1 => bitSum x w + if x.testBit w then 1 else 0

private lemma bitSum_add (x a : ℕ) : ∀ b, bitSum x (a + b) = bitSum x a + bitSum (x >>> a) b
  | 0 => by simp [bitSum]
  | b + 1 => by
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1, bitSum, bitSum, bitSum_add x a b, add_assoc]
    congr 2
    rw [Nat.testBit_shiftRight]

private lemma bitSum_eq_of_lt {x K N : ℕ} (hK : K ≤ N) (hx : x < 2 ^ K) :
    bitSum x N = bitSum x K := by
  induction N with
  | zero =>
    have : K = 0 := by omega
    subst this; rfl
  | succ n ih =>
    by_cases h : K ≤ n
    · simp only [bitSum]
      have hbf : x.testBit n = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) h))
      rw [hbf, if_neg (by decide), add_zero]
      exact ih h
    · have : K = n + 1 := by omega
      subst this; rfl

private lemma bitSum_and_mask (x K : ℕ) : ∀ m, m ≤ K → bitSum (x &&& (2 ^ K - 1)) m = bitSum x m
  | 0, _ => rfl
  | m + 1, hm => by
    simp only [bitSum]
    rw [bitSum_and_mask x K m (by omega)]
    rw [Nat.testBit_land, Nat.testBit_two_pow_sub_one]
    simp [show m < K by omega]

private lemma bitSum_zero (w : ℕ) : bitSum 0 w = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [bitSum, ih]

private lemma count_prime_eq_bitSum (K : ℕ) (hK : 1 ≤ K) (hKL : K ≤ L) :
    Nat.count Nat.Prime (2 * K + 1) = 1 + bitSum M K := by
  induction K, hK using Nat.le_induction with
  | base =>
    have hc3 : Nat.count Nat.Prime 3 = 1 := by decide
    have h0 : M % 2 = 0 := by simpa [Nat.testBit] using M_bit0
    simp [bitSum, hc3, h0]
  | succ k hk ih =>
    have hkL : k < L := by omega
    have hstep1 : Nat.count Nat.Prime (2 * (k + 1) + 1) =
        Nat.count Nat.Prime (2 * k + 1) +
          (if (2 * k + 1).Prime then 1 else 0) +
          (if (2 * k + 2).Prime then 1 else 0) := by
      have h1 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
      have h2 : 2 * k + 2 = (2 * k + 1) + 1 := by omega
      rw [h1, Nat.count_succ, h2, Nat.count_succ, add_assoc]
    have heven : ¬ (2 * k + 2).Prime := by
      intro hp
      have h2 : 2 ∣ 2 * k + 2 := ⟨k + 1, by ring⟩
      rcases hp.eq_one_or_self_of_dvd 2 h2 with h1 | hs <;> omega
    rw [hstep1, if_neg heven, add_zero, ih (by omega)]
    simp only [bitSum]
    have hiff := M_prime_iff hk hkL
    by_cases hbt : M.testBit k = true
    · rw [if_pos (hiff.mpr hbt), if_pos hbt]; omega
    · rw [if_neg (fun hp => hbt (hiff.mp hp)), if_neg hbt]; omega

private lemma primeCounting_plateau_of_bits {a b p : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbL : b ≤ L)
    (hbs : bitSum M a + 1 = p)
    (hgap : ((M >>> a) &&& (pow2 (b - a) - 1)) = 0) :
    ∀ x, 2 * a - 1 ≤ x → x ≤ 2 * b → Nat.primeCounting x = p := by
  have hlo : Nat.primeCounting (2 * a - 1) = p := by
    have heq : 2 * a - 1 + 1 = 2 * a := by omega
    change Nat.count Nat.Prime (2 * a - 1 + 1) = p
    rw [heq]
    have hodd : ¬ (2 * a).Prime := by
      intro hp
      have h2 : 2 ∣ 2 * a := ⟨a, by ring⟩
      rcases hp.eq_one_or_self_of_dvd 2 h2 with h1 | hs <;> omega
    have : Nat.count Nat.Prime (2 * a) = Nat.count Nat.Prime (2 * a + 1) := by
      rw [Nat.count_succ, if_neg hodd, add_zero]
    rw [this, count_prime_eq_bitSum a (by omega) (le_trans hab hbL)]
    omega
  have hhi : Nat.primeCounting (2 * b) = p := by
    change Nat.count Nat.Prime (2 * b + 1) = p
    rw [count_prime_eq_bitSum b (by omega) hbL]
    have hb_eq : b = a + (b - a) := by omega
    rw [hb_eq, bitSum_add]
    have hzero : bitSum (M >>> a) (b - a) = 0 := by
      rw [← bitSum_and_mask (M >>> a) (b - a) (b - a) le_rfl]
      rw [← pow2_eq (by simp [L] at hbL; omega), hgap, bitSum_zero]
    rw [hzero, add_zero]
    omega
  intro x hx1 hx2
  have m1 := Nat.monotone_primeCounting hx1
  have m2 := Nat.monotone_primeCounting hx2
  omega

private def lane (w x i : ℕ) : ℕ := (x >>> (i * w)) &&& (2 ^ w - 1)

private lemma lane_eq_mod (w x i : ℕ) : lane w x i = (x / 2 ^ (i * w)) % 2 ^ w := by
  simp [lane, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]

private def sumLanes (w x : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => sumLanes w x m + lane w x m

private lemma sumLanes_one (x : ℕ) : ∀ m, sumLanes 1 x m = bitSum x m
  | 0 => rfl
  | m + 1 => by
    simp only [sumLanes, bitSum, sumLanes_one x m]
    congr 1
    simp [lane_eq_mod, Nat.testBit, Nat.shiftRight_eq_div_pow]
    by_cases h : (x / 2 ^ m) % 2 = 1
    · simp [h]
    · have : (x / 2 ^ m) % 2 = 0 := by omega
      simp [this]

private lemma lane_add_of_lt {W : ℕ} :
    ∀ j a b, (∀ i, lane W a i + lane W b i < 2 ^ W) →
      lane W (a + b) j = lane W a j + lane W b j
  | 0, a, b, h => by
    have h0 := h 0
    simp only [lane_eq_mod, zero_mul, pow_zero, Nat.div_one] at h0 ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
  | j + 1, a, b, h => by
    have h0 := h 0
    simp only [lane_eq_mod, zero_mul, pow_zero, Nat.div_one] at h0
    have hpos : 0 < 2 ^ W := by positivity
    have hdiv : (a + b) / 2 ^ W = a / 2 ^ W + b / 2 ^ W := by
      have ha : a = 2 ^ W * (a / 2 ^ W) + a % 2 ^ W := (Nat.div_add_mod a (2 ^ W)).symm
      have hb : b = 2 ^ W * (b / 2 ^ W) + b % 2 ^ W := (Nat.div_add_mod b (2 ^ W)).symm
      have hrew : a + b = (a % 2 ^ W + b % 2 ^ W) + 2 ^ W * (a / 2 ^ W + b / 2 ^ W) := by linarith
      rw [hrew, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt h0, zero_add]
    have hshift (x i : ℕ) : lane W (x / 2 ^ W) i = lane W x (i + 1) := by
      simp only [lane_eq_mod, Nat.div_div_eq_div_mul, ← pow_add]
      congr 2; ring
    rw [← hshift (a + b) j, hdiv,
      lane_add_of_lt j (a / 2 ^ W) (b / 2 ^ W) (fun i => by rw [hshift, hshift]; exact h (i + 1)),
      hshift, hshift]

private def swarMask (w m : ℕ) : ℕ := (pow2 w - 1) * geom (2 * w) m

private def swarStep (w m x : ℕ) : ℕ :=
  (x &&& swarMask w m) + ((x >>> w) &&& swarMask w m)

private lemma lane_and_swarMask {w m : ℕ} (hw : 0 < w) (hwB : 2 * w < 65536)
    (hmwB : m * (2 * w) < 65536) (x j : ℕ) :
    lane (2 * w) (x &&& swarMask w m) j = if j < m then lane w x (2 * j) else 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [lane, Nat.testBit_land, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hk2 : k < 2 * w
  · rw [decide_eq_true hk2, Bool.and_true]
    have hsm : swarMask w m = (2 ^ w - 1) * geomRec (2 * w) m := by
      unfold swarMask
      rw [pow2_eq (by omega), geom_eq_geomRec (by omega) hwB hmwB]
    rw [hsm, testBit_mul_geomRec hw m (j * (2 * w) + k)]
    have hmod : (j * (2 * w) + k) % (2 * w) = k := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk2]
    have hlt_iff : j * (2 * w) + k < m * (2 * w) ↔ j < m := by
      constructor <;> intro h <;> nlinarith
    simp only [hmod, hlt_iff]
    split_ifs with hjm
    · simp only [Nat.testBit_land, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
      have hidx : j * (2 * w) + k = 2 * j * w + k := by ring
      rw [hidx]
      by_cases hkw : k < w <;> simp [hkw, hjm]
    · simp [hjm]
  · rw [decide_eq_false hk2, Bool.and_false]
    split_ifs with hjm
    · simp only [Nat.testBit_land, Nat.testBit_two_pow_sub_one]
      rw [decide_eq_false (by omega : ¬ k < w), Bool.and_false]
    · simp

private lemma lane_shift_and_swarMask {w m : ℕ} (hw : 0 < w) (hwB : 2 * w < 65536)
    (hmwB : m * (2 * w) < 65536) (x j : ℕ) :
    lane (2 * w) ((x >>> w) &&& swarMask w m) j = if j < m then lane w x (2 * j + 1) else 0 := by
  rw [lane_and_swarMask hw hwB hmwB (x >>> w) j]
  split_ifs with hjm
  · simp only [lane, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
    congr 3; ring
  · rfl

private lemma swarStep_lane {w m x : ℕ} (hw : 0 < w) (hwB : 2 * w < 65536)
    (hmwB : m * (2 * w) < 65536) (hb : ∀ i, lane w x i ≤ w) (j : ℕ) :
    lane (2 * w) (swarStep w m x) j =
      if j < m then lane w x (2 * j) + lane w x (2 * j + 1) else 0 := by
  unfold swarStep
  have hbound : 2 * w < 2 ^ (2 * w) := Nat.lt_two_pow_self
  have hnc : ∀ i, lane (2 * w) (x &&& swarMask w m) i +
      lane (2 * w) ((x >>> w) &&& swarMask w m) i < 2 ^ (2 * w) := by
    intro i
    rw [lane_and_swarMask hw hwB hmwB x i, lane_shift_and_swarMask hw hwB hmwB x i]
    split_ifs
    · have := hb (2 * i); have := hb (2 * i + 1); omega
    · positivity
  rw [lane_add_of_lt j _ _ hnc, lane_and_swarMask hw hwB hmwB x j,
    lane_shift_and_swarMask hw hwB hmwB x j]
  split_ifs <;> rfl

private lemma swarStep_bound {w m x : ℕ} (hw : 0 < w) (hwB : 2 * w < 65536)
    (hmwB : m * (2 * w) < 65536) (hb : ∀ i, lane w x i ≤ w) (j : ℕ) :
    lane (2 * w) (swarStep w m x) j ≤ 2 * w := by
  rw [swarStep_lane hw hwB hmwB hb j]
  split_ifs
  · have := hb (2 * j); have := hb (2 * j + 1); omega
  · omega

private lemma swarStep_sumLanes {w m x : ℕ} (hw : 0 < w) (hwB : 2 * w < 65536)
    (hmwB : m * (2 * w) < 65536) (hb : ∀ i, lane w x i ≤ w) :
    ∀ k, k ≤ m → sumLanes (2 * w) (swarStep w m x) k = sumLanes w x (2 * k)
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [sumLanes, swarStep_sumLanes hw hwB hmwB hb k (by omega)]
    rw [swarStep_lane hw hwB hmwB hb k, if_pos (by omega)]
    have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2k, sumLanes, sumLanes, add_assoc]

private lemma swarStep_lt {w m x : ℕ} (hw : 0 < w) (hwB : 2 * w < 65536)
    (hmwB : m * (2 * w) < 65536) (hb : ∀ i, lane w x i ≤ w) :
    swarStep w m x < 2 ^ (m * (2 * w)) := by
  have hz : swarStep w m x / 2 ^ (m * (2 * w)) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
    set t := m * (2 * w) + k
    have ht : m * (2 * w) ≤ t := Nat.le_add_right _ _
    have hq : m ≤ t / (2 * w) := (Nat.le_div_iff_mul_le (by omega)).mpr ht
    set j := t / (2 * w)
    set r := t % (2 * w)
    have htr : t = j * (2 * w) + r := by
      have := Nat.div_add_mod t (2 * w)
      rw [mul_comm] at this
      exact this.symm
    have hrlt : r < 2 * w := Nat.mod_lt _ (by omega)
    have hlj : lane (2 * w) (swarStep w m x) j = 0 := by
      rw [swarStep_lane hw hwB hmwB hb j, if_neg (by omega)]
    have hbit : (lane (2 * w) (swarStep w m x) j).testBit r = false := by
      rw [hlj]; simp
    simp only [lane, Nat.testBit_land, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      decide_eq_true hrlt, Bool.and_true] at hbit
    rwa [htr]
  rcases Nat.div_eq_zero_iff.mp hz with h0 | hlt
  · exfalso; exact (Nat.two_pow_pos _).ne' h0
  · exact hlt

private lemma sumLanes_shift (W x : ℕ) : ∀ m, sumLanes W x (m + 1) = lane W x 0 + sumLanes W (x / 2 ^ W) m
  | 0 => by simp [sumLanes]
  | m + 1 => by
    rw [sumLanes, sumLanes_shift W x m, sumLanes]
    have hshift : lane W (x / 2 ^ W) m = lane W x (m + 1) := by
      simp only [lane_eq_mod, Nat.div_div_eq_div_mul, ← pow_add]
      congr 2; ring
    rw [hshift, add_assoc]

private lemma sumLanes_mod {W : ℕ} (hW : 2 ≤ W) :
    ∀ m x, x < 2 ^ (m * W) → sumLanes W x m % (2 ^ W - 1) = x % (2 ^ W - 1)
  | 0, x, hx => by simp at hx; subst hx; simp [sumLanes]
  | m + 1, x, hx => by
    rw [sumLanes_shift]
    have hdiv_lt : x / 2 ^ W < 2 ^ (m * W) := by
      rw [add_mul, one_mul, pow_add] at hx
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have ih := sumLanes_mod hW m (x / 2 ^ W) hdiv_lt
    have hpow_ge : 4 ≤ 2 ^ W := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
    have h1lt : 1 < 2 ^ W - 1 := by omega
    have hpow_mod : 2 ^ W % (2 ^ W - 1) = 1 := by
      have hsub : 2 ^ W = 1 + (2 ^ W - 1) := by omega
      conv_lhs => arg 1; rw [hsub]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt h1lt]
    have hl0 : lane W x 0 = x % 2 ^ W := by simp [lane_eq_mod]
    rw [hl0]
    have hx_split : x = 2 ^ W * (x / 2 ^ W) + x % 2 ^ W := (Nat.div_add_mod x (2 ^ W)).symm
    calc (x % 2 ^ W + sumLanes W (x / 2 ^ W) m) % (2 ^ W - 1)
        = (x % 2 ^ W % (2 ^ W - 1) + sumLanes W (x / 2 ^ W) m % (2 ^ W - 1)) % (2 ^ W - 1) := Nat.add_mod _ _ _
      _ = (x % 2 ^ W % (2 ^ W - 1) + x / 2 ^ W % (2 ^ W - 1)) % (2 ^ W - 1) := by rw [ih]
      _ = (x / 2 ^ W % (2 ^ W - 1) + x % 2 ^ W % (2 ^ W - 1)) % (2 ^ W - 1) := by rw [add_comm]
      _ = ((2 ^ W % (2 ^ W - 1) * (x / 2 ^ W % (2 ^ W - 1))) % (2 ^ W - 1) +
            x % 2 ^ W % (2 ^ W - 1)) % (2 ^ W - 1) := by rw [hpow_mod, one_mul, Nat.mod_mod]
      _ = ((2 ^ W * (x / 2 ^ W)) % (2 ^ W - 1) + x % 2 ^ W % (2 ^ W - 1)) % (2 ^ W - 1) := by rw [← Nat.mul_mod]
      _ = (2 ^ W * (x / 2 ^ W) + x % 2 ^ W) % (2 ^ W - 1) := (Nat.add_mod _ _ _).symm
      _ = x % (2 ^ W - 1) := by rw [← hx_split]

private lemma sumLanes_le {W x : ℕ} (hb : ∀ i, lane W x i ≤ W) : ∀ m, sumLanes W x m ≤ m * W
  | 0 => by simp [sumLanes]
  | m + 1 => by
    simp only [sumLanes]
    have h1 := sumLanes_le hb m
    have h2 := hb m
    rw [add_mul, one_mul]; omega

private def swarPop1024 (x : ℕ) : ℕ :=
  let x1 := swarStep 1 512 x
  let x2 := swarStep 2 256 x1
  let x3 := swarStep 4 128 x2
  let x4 := swarStep 8 64 x3
  let x5 := swarStep 16 32 x4
  x5 % (pow2 32 - 1)

private lemma swarPop1024_eq_bitSum (x : ℕ) : swarPop1024 x = bitSum x 1024 := by
  have b0 : ∀ i, lane 1 x i ≤ 1 := by intro i; rw [lane_eq_mod]; norm_num; omega
  have b1 := swarStep_bound (w := 1) (m := 512) (by norm_num) (by norm_num) (by norm_num) b0
  have b2 := swarStep_bound (w := 2) (m := 256) (by norm_num) (by norm_num) (by norm_num) b1
  have b3 := swarStep_bound (w := 4) (m := 128) (by norm_num) (by norm_num) (by norm_num) b2
  have b4 := swarStep_bound (w := 8) (m := 64) (by norm_num) (by norm_num) (by norm_num) b3
  have b5 := swarStep_bound (w := 16) (m := 32) (by norm_num) (by norm_num) (by norm_num) b4
  have hlt5 := swarStep_lt (w := 16) (m := 32) (by norm_num) (by norm_num) (by norm_num) b4
  have hsum :
      sumLanes 32 (swarStep 16 32 (swarStep 8 64 (swarStep 4 128 (swarStep 2 256 (swarStep 1 512 x))))) 32 =
        bitSum x 1024 := by
    rw [swarStep_sumLanes (by norm_num) (by norm_num) (by norm_num) b4 32 le_rfl]
    rw [swarStep_sumLanes (by norm_num) (by norm_num) (by norm_num) b3 64 le_rfl]
    rw [swarStep_sumLanes (by norm_num) (by norm_num) (by norm_num) b2 128 le_rfl]
    rw [swarStep_sumLanes (by norm_num) (by norm_num) (by norm_num) b1 256 le_rfl]
    rw [swarStep_sumLanes (by norm_num) (by norm_num) (by norm_num) b0 512 le_rfl]
    exact sumLanes_one x 1024
  have hle5 : sumLanes 32 (swarStep 16 32 (swarStep 8 64 (swarStep 4 128 (swarStep 2 256 (swarStep 1 512 x))))) 32 < 2 ^ 32 - 1 := by
    have := sumLanes_le b5 32; norm_num at this ⊢; omega
  unfold swarPop1024
  rw [pow2_eq (by norm_num), ← sumLanes_mod (by norm_num) 32 _ hlt5, Nat.mod_eq_of_lt hle5, hsum]

private lemma bitSum_M_step {a w s : ℕ} (hw : w ≤ 1024)
    (h : swarPop1024 ((M >>> a) &&& (pow2 w - 1)) = s) :
    bitSum M (a + w) = bitSum M a + s := by
  rw [bitSum_add]
  congr 1
  have hlt : (M >>> a) &&& (pow2 w - 1) < 2 ^ w := by
    rw [pow2_eq (by omega), Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by positivity)
  rw [← bitSum_and_mask (M >>> a) w w le_rfl]
  rw [← pow2_eq (by omega)]
  rw [← bitSum_eq_of_lt hw hlt]
  rw [← swarPop1024_eq_bitSum, h]

-- Certified incremental prefix popcounts at every plateau start `a`.
private def bsSteps : List (ℕ × ℕ) :=
  [(3, 2), (1, 3), (3, 5), (3, 7), (9, 11), (3, 13), (9, 17), (5, 19), (9, 23), (12, 29), (9, 31), (13, 36), (11, 40), (16, 46), (15, 52), (45, 66), (18, 72), (17, 78), (30, 88), (24, 96), (27, 102), (12, 106), (93, 136), (12, 138), (133, 178), (45, 190), (24, 196), (8, 198), (96, 222), (12, 226), (19, 232), (14, 238), (12, 240), (73, 262), (27, 268), (50, 280), (12, 282), (108, 310), (79, 330), (60, 346), (5, 348), (63, 366), (66, 378), (55, 396), (42, 408), (333, 486), (279, 556), (53, 568), (70, 586), (62, 598), (33, 606), (52, 618), (48, 630), (62, 642), (136, 676), (345, 756), (51, 768), (836, 952), (289, 1018), (138, 1048), (192, 1092), (23, 1096), (243, 1150), (340, 1228), (18, 1230), (450, 1326), (362, 1398), (117, 1422), (996, 1636), (124, 1662), (198, 1698), (590, 1830), (852, 1998), (331, 2068), (284, 2128), (51, 2136), (357, 2202)]

private def checkSteps (curA curBS : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (w, tgt) :: rest =>
    (w ≤ 1024) && (curBS + swarPop1024 ((M >>> curA) &&& (pow2 w - 1)) == tgt) &&
    checkSteps (curA + w) tgt rest

private lemma bsSteps_ok : checkSteps 0 0 bsSteps = true := rfl

private def bsTableAux (curA _curBS : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (w, tgt) :: rest => (curA + w, tgt) :: bsTableAux (curA + w) tgt rest

private lemma bsTableAux_sound :
    ∀ steps curA curBS, bitSum M curA = curBS → checkSteps curA curBS steps = true →
      ∀ entry ∈ bsTableAux curA curBS steps, bitSum M entry.1 = entry.2
  | [], _, _, _, _, _, h => by simp [bsTableAux] at h
  | (w, tgt) :: rest, curA, curBS, hbs, hchk, entry, hmem => by
    simp only [checkSteps, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    have hstep : bitSum M (curA + w) = tgt := by
      have := bitSum_M_step (a := curA) (w := w) (s := swarPop1024 ((M >>> curA) &&& (pow2 w - 1))) hchk.1.1 rfl
      omega
    simp only [bsTableAux, List.mem_cons] at hmem
    rcases hmem with rfl | htail
    · exact hstep
    · exact bsTableAux_sound rest (curA + w) tgt hstep hchk.2 entry htail

private lemma bs_sound : ∀ entry ∈ bsTableAux 0 0 bsSteps, bitSum M entry.1 = entry.2 :=
  bsTableAux_sound bsSteps 0 0 rfl bsSteps_ok

private def hasBS (a bs : ℕ) : Bool :=
  (bsTableAux 0 0 bsSteps).any (fun e => e.1 == a && e.2 == bs)

private lemma bitSum_of_hasBS {a bs : ℕ} (h : hasBS a bs = true) : bitSum M a = bs := by
  unfold hasBS at h
  rw [List.any_eq_true] at h
  rcases h with ⟨e, he, hbeq⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hbeq
  have := bs_sound e he
  rw [hbeq.1, hbeq.2] at this
  exact this

private def isPrimeFast (p : ℕ) : Bool :=
  p == 2 || (3 ≤ p && p % 2 == 1 && (p - 1) / 2 < L && M.testBit ((p - 1) / 2))

private lemma prime_of_isPrimeFast {p : ℕ} (h : isPrimeFast p = true) : p.Prime := by
  unfold isPrimeFast at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with rfl | ⟨⟨⟨hp3, hodd⟩, hlt⟩, hbit⟩
  · norm_num
  · have hEq : 2 * ((p - 1) / 2) + 1 = p := by omega
    rw [← hEq]
    exact (M_prime_iff (by omega) hlt).mpr hbit

-- A plateau entry `(a, b, p)` certifies `Nat.primeCounting x = p` for `2*a - 1 ≤ x ≤ 2*b`.
private def checkPlat (t : ℕ × ℕ × ℕ) : Bool :=
  let (a, b, p) := t
  (2 ≤ a) && (a ≤ b) && (b ≤ L) && (1 ≤ p) &&
  hasBS a (p - 1) && (((M >>> a) &&& (pow2 (b - a) - 1)) == 0)

private lemma plat_sound {a b p : ℕ} (h : checkPlat (a, b, p) = true) :
    ∀ x, 2 * a - 1 ≤ x → x ≤ 2 * b → Nat.primeCounting x = p := by
  simp only [checkPlat, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨ha, hab⟩, hbL⟩, hp1⟩, hbs⟩, hgap⟩
  exact primeCounting_plateau_of_bits ha hab hbL (by have := bitSum_of_hasBS hbs; omega) hgap

private def kPlats : List (ℕ × ℕ × ℕ) :=
  [(3, 3, 3), (4, 5, 4), (7, 8, 6), (10, 11, 8), (19, 20, 12), (22, 23, 14), (31, 33, 18), (36, 36, 20), (45, 48, 24), (57, 63, 30), (66, 68, 32)]

private def knPlats : List (ℕ × ℕ × ℕ) :=
  [(79, 81, 37), (90, 90, 41), (106, 111, 47), (121, 125, 53), (166, 168, 67), (184, 186, 73), (201, 204, 79), (231, 231, 89), (255, 260, 97), (282, 284, 103), (294, 296, 107), (387, 393, 137), (399, 404, 139), (532, 534, 179), (577, 581, 191), (601, 606, 197), (609, 611, 199), (705, 711, 223), (717, 719, 227), (736, 740, 233), (750, 755, 239), (762, 765, 241), (835, 846, 263), (862, 866, 269), (912, 915, 281), (924, 930, 283), (1032, 1034, 311), (1111, 1118, 331), (1171, 1173, 347), (1176, 1178, 349), (1239, 1251, 367), (1305, 1308, 379), (1360, 1364, 397), (1402, 1409, 409), (1735, 1745, 487), (2014, 2024, 557), (2067, 2069, 569), (2137, 2141, 587), (2199, 2204, 599), (2232, 2240, 607), (2284, 2291, 619), (2332, 2336, 631), (2394, 2394, 643), (2530, 2538, 677), (2875, 2889, 757), (2926, 2928, 769), (3762, 3764, 953), (4051, 4055, 1019), (4189, 4193, 1049), (4381, 4389, 1093), (4404, 4409, 1097), (4647, 4655, 1151), (4987, 5003, 1229), (5005, 5018, 1231), (5455, 5468, 1327), (5817, 5828, 1399), (5934, 5943, 1423), (6930, 6936, 1637), (7054, 7071, 1663), (7252, 7259, 1699), (7842, 7863, 1831), (8694, 8694, 1999), (9025, 9029, 2069), (9309, 9318, 2129), (9360, 9365, 2137), (9717, 9720, 2203)]

private lemma kPlats_ok : kPlats.all (fun t => checkPlat t && isPrimeFast (t.2.2 - 1)) = true := rfl

private lemma knPlats_ok : knPlats.all (fun t => checkPlat t && isPrimeFast t.2.2) = true := rfl

private def getPlat (ps : List (ℕ × ℕ × ℕ)) (i : ℕ) : ℕ × ℕ × ℕ :=
  ps.getD i (0, 0, 0)

private lemma mem_of_lt_length {α : Type} (xs : List α) (i : ℕ) (d : α) (hi : i < xs.length) :
    xs.getD i d ∈ xs := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

-- Witness entry `(k, kPlatIdx, knPlatIdx)` for each `n = 16, 17, ..., 315`, split into 5 chunks of 60
-- so kernel reduction stays well under the default recursion limit.
private def witnesses0 : List (ℕ × ℕ × ℕ) :=
  [
    (10, 1, 0), (13, 2, 2), (9, 1, 0), (13, 2, 3), (8, 1, 0), (16, 2, 4), (10, 1, 2), (7, 1, 0), (9, 1, 2), (10, 1, 3), (20, 3, 8), (19, 3, 8),
    (21, 3, 10), (14, 2, 6), (6, 0, 1), (7, 1, 2), (16, 2, 8), (14, 2, 7), (15, 2, 8), (7, 1, 3), (6, 0, 2), (14, 2, 8), (21, 3, 12), (20, 3, 11),
    (13, 2, 8), (19, 3, 11), (40, 4, 22), (39, 4, 22), (38, 4, 22), (9, 1, 6), (8, 1, 5), (44, 5, 26), (38, 4, 24), (16, 2, 11), (37, 4, 25), (10, 1, 8),
    (10, 1, 8), (39, 4, 26), (46, 5, 30), (21, 3, 14), (14, 2, 11), (9, 1, 8), (43, 5, 30), (10, 1, 10), (13, 2, 11), (19, 3, 14), (40, 4, 30), (9, 1, 9),
    (39, 4, 30), (8, 1, 8), (7, 1, 7), (37, 4, 30), (40, 4, 32), (62, 6, 37), (64, 6, 39), (20, 3, 17), (62, 6, 39), (7, 1, 8), (7, 1, 8), (20, 3, 20)
  ]

private def witnesses1 : List (ℕ × ℕ × ℕ) :=
  [
    (22, 3, 22), (15, 2, 14), (10, 1, 11), (19, 3, 20), (21, 3, 22), (71, 7, 44), (13, 2, 13), (22, 3, 24), (20, 3, 22), (6, 0, 8), (6, 0, 8), (9, 1, 11),
    (19, 3, 22), (19, 3, 22), (64, 6, 44), (19, 3, 23), (44, 5, 35), (62, 6, 44), (15, 2, 17), (45, 5, 37), (19, 3, 24), (8, 1, 11), (8, 1, 11), (89, 8, 50),
    (15, 2, 20), (14, 2, 17), (5, 0, 8), (5, 0, 8), (5, 0, 8), (16, 2, 22), (38, 4, 35), (40, 4, 37), (16, 2, 23), (13, 2, 17), (91, 8, 53), (7, 1, 11),
    (15, 2, 22), (22, 3, 30), (16, 2, 24), (15, 2, 23), (16, 2, 25), (19, 3, 27), (21, 3, 30), (21, 3, 30), (14, 2, 22), (37, 4, 39), (15, 2, 24), (118, 9, 59),
    (20, 3, 30), (20, 3, 30), (38, 4, 42), (66, 6, 48), (45, 5, 44), (13, 2, 22), (13, 2, 22), (19, 3, 30), (14, 2, 25), (13, 2, 23), (43, 5, 44), (65, 6, 49)
  ]

private def witnesses2 : List (ℕ × ℕ × ℕ) :=
  [
    (20, 3, 32), (136, 10, 63), (135, 10, 63), (134, 10, 63), (133, 10, 63), (10, 1, 17), (10, 1, 17), (13, 2, 25), (40, 4, 44), (8, 1, 14), (95, 8, 57), (16, 2, 29),
    (39, 4, 44), (125, 9, 63), (10, 1, 20), (10, 1, 20), (38, 4, 44), (10, 1, 21), (121, 9, 63), (16, 2, 30), (16, 2, 30), (9, 1, 17), (9, 1, 17), (63, 6, 53),
    (117, 9, 64), (62, 6, 52), (115, 9, 63), (89, 8, 59), (61, 6, 52), (7, 1, 14), (15, 2, 30), (10, 1, 22), (10, 1, 22), (10, 1, 22), (16, 2, 32), (13, 2, 27),
    (13, 2, 27), (10, 1, 23), (15, 2, 31), (43, 5, 46), (62, 6, 54), (14, 2, 30), (14, 2, 30), (61, 6, 54), (66, 6, 56), (13, 2, 29), (64, 6, 55), (10, 1, 24),
    (22, 3, 35), (10, 1, 25), (9, 1, 22), (9, 1, 22), (9, 1, 22), (92, 8, 61), (95, 8, 62), (13, 2, 30), (13, 2, 30), (6, 0, 14), (96, 8, 63), (96, 8, 64)
  ]

private def witnesses3 : List (ℕ × ℕ × ℕ) :=
  [
    (95, 8, 63), (21, 3, 36), (38, 4, 46), (71, 7, 58), (22, 3, 38), (13, 2, 31), (7, 1, 17), (7, 1, 17), (43, 5, 49), (43, 5, 50), (9, 1, 25), (90, 8, 63),
    (90, 8, 64), (8, 1, 22), (8, 1, 22), (8, 1, 22), (19, 3, 35), (19, 3, 35), (20, 3, 37), (7, 1, 20), (8, 1, 23), (46, 5, 52), (46, 5, 53), (37, 4, 47),
    (20, 3, 38), (71, 7, 60), (45, 5, 52), (45, 5, 53), (20, 3, 39), (19, 3, 37), (39, 4, 50), (44, 5, 52), (8, 1, 24), (20, 3, 40), (22, 3, 43), (8, 1, 25),
    (8, 1, 25), (43, 5, 53), (62, 6, 59), (6, 0, 17), (6, 0, 17), (6, 0, 17), (61, 6, 59), (7, 1, 22), (7, 1, 22), (7, 1, 22), (5, 0, 15), (45, 5, 54),
    (5, 0, 16), (38, 4, 51), (6, 0, 19), (7, 1, 23), (10, 1, 30), (10, 1, 30), (10, 1, 30), (6, 0, 20), (16, 2, 35), (16, 2, 35), (43, 5, 54), (6, 0, 21)
  ]

private def witnesses4 : List (ℕ × ℕ × ℕ) :=
  [
    (39, 4, 52), (39, 4, 53), (8, 1, 26), (45, 5, 55), (72, 7, 64), (7, 1, 24), (22, 3, 44), (38, 4, 52), (7, 1, 25), (7, 1, 25), (22, 3, 45), (19, 3, 43),
    (13, 2, 34), (15, 2, 35), (37, 4, 52), (37, 4, 53), (10, 1, 32), (40, 4, 54), (21, 3, 44), (21, 3, 44), (9, 1, 30), (9, 1, 30), (9, 1, 30), (6, 0, 22),
    (6, 0, 22), (6, 0, 22), (6, 0, 22), (5, 0, 17), (5, 0, 17), (15, 2, 37), (16, 2, 40), (5, 0, 18), (20, 3, 44), (14, 2, 35), (9, 1, 31), (64, 6, 63),
    (16, 2, 41), (8, 1, 28), (8, 1, 29), (37, 4, 54), (5, 0, 19), (40, 4, 56), (15, 2, 39), (65, 6, 65), (5, 0, 20), (5, 0, 20), (5, 0, 20), (19, 3, 44),
    (19, 3, 44), (6, 0, 24), (5, 0, 21), (61, 6, 64), (6, 0, 25), (6, 0, 25), (8, 1, 30), (8, 1, 30), (8, 1, 30), (9, 1, 33), (45, 5, 58), (37, 4, 55)
  ]

private def checkOneWitness (n : ℕ) (w : ℕ × ℕ × ℕ) : Bool :=
  let (k, ki, kni) := w
  let (ka, kb, _) := getPlat kPlats ki
  let (qa, qb, _) := getPlat knPlats kni
  (0 < k) && (k < n) && (ki < kPlats.length) && (kni < knPlats.length) &&
  (2 * ka - 1 ≤ k) && (k ≤ 2 * kb) &&
  (2 * qa - 1 ≤ k * n) && (k * n ≤ 2 * qb)

private def checkAllWitnesses : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | n, w :: rest => checkOneWitness n w && checkAllWitnesses (n + 1) rest

private lemma witnesses0_len : witnesses0.length = 60 := rfl
private lemma witnesses1_len : witnesses1.length = 60 := rfl
private lemma witnesses2_len : witnesses2.length = 60 := rfl
private lemma witnesses3_len : witnesses3.length = 60 := rfl
private lemma witnesses4_len : witnesses4.length = 60 := rfl

private lemma witnesses0_ok : checkAllWitnesses 16 witnesses0 = true := rfl
private lemma witnesses1_ok : checkAllWitnesses 76 witnesses1 = true := rfl
private lemma witnesses2_ok : checkAllWitnesses 136 witnesses2 = true := rfl
private lemma witnesses3_ok : checkAllWitnesses 196 witnesses3 = true := rfl
private lemma witnesses4_ok : checkAllWitnesses 256 witnesses4 = true := rfl

private lemma checkAllWitnesses_sound :
    ∀ (ws : List (ℕ × ℕ × ℕ)) (base n : ℕ),
      checkAllWitnesses base ws = true → base ≤ n → n < base + ws.length →
      ∃ w, w ∈ ws ∧ checkOneWitness n w = true
  | [], _, _, _, h1, h2 => by simp at h2; omega
  | w :: rest, base, n, hchk, h1, h2 => by
    simp only [checkAllWitnesses, Bool.and_eq_true] at hchk
    by_cases hbase : n = base
    · subst hbase; exact ⟨w, by simp, hchk.1⟩
    · have hlen : (w :: rest).length = rest.length + 1 := rfl
      rcases checkAllWitnesses_sound rest (base + 1) n hchk.2 (by omega) (by omega) with ⟨w', hw', hok⟩
      exact ⟨w', by simp [hw'], hok⟩

private lemma find_witness (n : ℕ) (hlo : 16 ≤ n) (hhi : n ≤ 315) :
    ∃ w, checkOneWitness n w = true := by
  by_cases h0 : n < 76
  · rcases checkAllWitnesses_sound witnesses0 16 n witnesses0_ok hlo (by rw [witnesses0_len]; omega) with ⟨w, _, hw⟩
    exact ⟨w, hw⟩
  · by_cases h1 : n < 136
    · rcases checkAllWitnesses_sound witnesses1 76 n witnesses1_ok (by omega) (by rw [witnesses1_len]; omega) with ⟨w, _, hw⟩
      exact ⟨w, hw⟩
    · by_cases h2 : n < 196
      · rcases checkAllWitnesses_sound witnesses2 136 n witnesses2_ok (by omega) (by rw [witnesses2_len]; omega) with ⟨w, _, hw⟩
        exact ⟨w, hw⟩
      · by_cases h3 : n < 256
        · rcases checkAllWitnesses_sound witnesses3 196 n witnesses3_ok (by omega) (by rw [witnesses3_len]; omega) with ⟨w, _, hw⟩
          exact ⟨w, hw⟩
        · rcases checkAllWitnesses_sound witnesses4 256 n witnesses4_ok (by omega) (by rw [witnesses4_len]; omega) with ⟨w, _, hw⟩
          exact ⟨w, hw⟩

end OMA.S_oeis_a237615_R1_H4_R1_H1

theorem OMA.solution : OMA.R_oeis_a237615_R1_H4_R1.H1 := by
  intro n hlo hhi
  rcases OMA.S_oeis_a237615_R1_H4_R1_H1.find_witness n (by omega) hhi with ⟨⟨k, ki, kni⟩, hok⟩
  simp only [OMA.S_oeis_a237615_R1_H4_R1_H1.checkOneWitness, Bool.and_eq_true,
    decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨hkpos, hkn⟩, hki⟩, hkni⟩, hka⟩, hkb⟩, hqa⟩, hqb⟩
  set kp := OMA.S_oeis_a237615_R1_H4_R1_H1.getPlat OMA.S_oeis_a237615_R1_H4_R1_H1.kPlats ki
  set qp := OMA.S_oeis_a237615_R1_H4_R1_H1.getPlat OMA.S_oeis_a237615_R1_H4_R1_H1.knPlats kni
  have hkp_mem : kp ∈ OMA.S_oeis_a237615_R1_H4_R1_H1.kPlats :=
    OMA.S_oeis_a237615_R1_H4_R1_H1.mem_of_lt_length _ ki _ hki
  have hqp_mem : qp ∈ OMA.S_oeis_a237615_R1_H4_R1_H1.knPlats :=
    OMA.S_oeis_a237615_R1_H4_R1_H1.mem_of_lt_length _ kni _ hkni
  have hkp_ok := List.all_eq_true.mp OMA.S_oeis_a237615_R1_H4_R1_H1.kPlats_ok kp hkp_mem
  have hqp_ok := List.all_eq_true.mp OMA.S_oeis_a237615_R1_H4_R1_H1.knPlats_ok qp hqp_mem
  rw [Bool.and_eq_true] at hkp_ok hqp_ok
  obtain ⟨ka, kb, kp_p⟩ := kp
  obtain ⟨qa, qb, qp_p⟩ := qp
  refine ⟨k, hkpos, hkn, ?_, ?_⟩
  · rw [OMA.S_oeis_a237615_R1_H4_R1_H1.plat_sound hkp_ok.1 k hka hkb]
    exact OMA.S_oeis_a237615_R1_H4_R1_H1.prime_of_isPrimeFast hkp_ok.2
  · rw [OMA.S_oeis_a237615_R1_H4_R1_H1.plat_sound hqp_ok.1 (k * n) hqa hqb]
    exact OMA.S_oeis_a237615_R1_H4_R1_H1.prime_of_isPrimeFast hqp_ok.2
