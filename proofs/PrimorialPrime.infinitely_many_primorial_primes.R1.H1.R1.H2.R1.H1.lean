import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_R1_H1_R1_H2_R1

-- Credit: @Cameron-Lyons
-- The index 310 is listed in https://en.wikipedia.org/wiki/Primorial_prime
-- and the prime 2053 in https://mathworld.wolfram.com/PrimorialPrime.html.

/-!
# A certificate for the Kummer prime at index 310

Let M be the product of the primes up to 2053 and N = M − 1. For any prime
divisor p of N, consider the two roots a,b of X² − 6X + 1 over an algebraic
closure of the field of p elements. They have product 1. Frobenius either
fixes a or takes it to b, so a has order at most p+1.

We verify that this order is M using only the traces a^i + b^i. The full
power has trace 2. Each power M/q for q prime dividing M has trace distinct
from 2 modulo every prime divisor of N. Thus N+1 ≤ p+1 and N is prime.
-/

namespace Kummer310

open Polynomial

variable {K : Type} [Field K]

lemma rootPair [IsAlgClosed K] (t : K) :
    ∃ a b : K, a * b = 1 ∧ a + b = t := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root
    (C (1 : K) * X ^ 2 + C (-t) * X + C (1 : K))
    (by rw [degree_quadratic one_ne_zero]; norm_num)
  simp only [IsRoot.def, eval_add, eval_mul, eval_pow, eval_X, eval_C] at ha
  exact ⟨a, t - a, by linear_combination -ha, by ring⟩

lemma sameRoots {a b c d : K} (hab : a * b = 1) (hcd : c * d = 1)
    (hs : a + b = c + d) : a = c ∨ a = d := by
  have ht : (a - c) * (a - d) = 0 := by linear_combination a * hs - hab + hcd
  simpa only [mul_eq_zero, sub_eq_zero] using ht

lemma powPair {a b : K} (hab : a * b = 1) (m : ℕ) : a ^ m * b ^ m = 1 := by
  rw [← mul_pow, hab, one_pow]

lemma orderBound {p t : ℕ} [Fact p.Prime] [CharP K p] {a b : K}
    (hab : a * b = 1) (hs : a + b = t) : orderOf a ≤ p + 1 := by
  have hf : a ^ p + b ^ p = a + b := by
    rw [← add_pow_char, hs, ← frobenius_def]
    exact map_natCast (frobenius K p) t
  rcases sameRoots (powPair hab p) hab hf with h | h
  · have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hn : a ≠ 0 := left_ne_zero_of_mul_eq_one hab
    have hv : a ^ (p - 1) = 1 := by
      apply mul_right_cancel₀ hn
      rw [← pow_succ, Nat.sub_add_cancel (by omega), h, one_mul]
    exact (orderOf_le_of_pow_eq_one (by omega) hv).trans (by omega)
  · apply orderOf_le_of_pow_eq_one (by omega)
    rw [pow_succ', h, hab]

lemma fullTrace {a b : K} (hab : a * b = 1) (hs : a + b = 2) : a = 1 := by
  exact (sameRoots hab (one_mul (1 : K)) (by rw [hs, one_add_one_eq_two])).elim id id

/- A pair of consecutive traces is enough to process one binary digit. -/

def diff (N u v c : ℕ) := (u * v + N - c) % N

def traces (N t : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (2, t)
  | f + 1, m =>
    let s := traces N t f (m / 2)
    let w := diff N s.1 s.2 t
    if m % 2 = 0 then (diff N s.1 s.1 2, w) else (w, diff N s.2 s.2 2)

def V (N t m : ℕ) := (traces N t (m.log2 + 1) m).1 % N

lemma castMod {N : ℕ} (hz : (N : K) = 0) (u : ℕ) :
    ((u % N : ℕ) : K) = u := by
  have h := congrArg (fun k : ℕ => (k : K)) (Nat.mod_add_div u N)
  simpa only [Nat.cast_add, Nat.cast_mul, hz, zero_mul, add_zero] using h

lemma castDiff {N c : ℕ} (hz : (N : K) = 0) (hl : c ≤ N) (u v : ℕ) :
    (diff N u v c : K) = (u : K) * v - c := by
  unfold diff
  rw [castMod hz, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, hz, add_zero]

lemma doubleV {a b : K} (hab : a * b = 1) (i : ℕ) :
    (a ^ i + b ^ i) * (a ^ i + b ^ i) - 2 = a ^ (2*i) + b ^ (2*i) := by
  rw [two_mul, pow_add, pow_add]
  linear_combination 2 * powPair hab i

lemma crossV {a b : K} (hab : a * b = 1) (i : ℕ) :
    (a ^ i + b ^ i) * (a ^ (i+1) + b ^ (i+1)) - (a+b) =
      a ^ (2*i+1) + b ^ (2*i+1) := by
  simp only [two_mul, pow_succ, pow_add]
  linear_combination (a+b) * powPair hab i

lemma traces_ok {N t : ℕ} (hn : 2 ≤ N) (ht : t ≤ N) (hz : (N : K) = 0)
    {a b : K} (hab : a * b = 1) (hs : (t : K) = a + b) (f m : ℕ) (hm : m < 2 ^ f) :
    ((traces N t f m).1 : K) = a ^ m + b ^ m ∧
    ((traces N t f m).2 : K) = a ^ (m+1) + b ^ (m+1) := by
  induction f generalizing m with
  | zero =>
    rw [pow_zero] at hm
    simp [show m = 0 by omega, traces, hs, one_add_one_eq_two]
  | succ f ih =>
    rw [pow_succ] at hm
    obtain ⟨hu,hv⟩ := ih (m/2) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hm)
    rw [traces]
    split
    · simp only [castDiff hz hn, castDiff hz ht, hu, hv, hs, Nat.cast_ofNat,
        doubleV hab, crossV hab]
      constructor <;> congr 1 <;> congr 1 <;> omega
    · simp only [castDiff hz hn, castDiff hz ht, hu, hv, hs, Nat.cast_ofNat,
        doubleV hab, crossV hab]
      constructor <;> congr 1 <;> congr 1 <;> omega

lemma V_ok {N t : ℕ} (hn : 2 ≤ N) (ht : t ≤ N) (hz : (N : K) = 0)
    {a b : K} (hab : a * b = 1) (hs : (t : K) = a + b) (m : ℕ) :
    (V N t m : K) = a ^ m + b ^ m := by
  have hm : m < 2 ^ (m.log2 + 1) := by
    by_cases h : m = 0
    · subst m
      exact pow_pos (by decide) _
    · exact (Nat.log2_lt h).mp (Nat.lt_succ_self _)
  exact (castMod hz _).trans (traces_ok hn ht hz hab hs _ m hm).1

lemma V_lt {N : ℕ} (hn : 2 ≤ N) (t m : ℕ) : V N t m < N :=
  Nat.mod_lt _ (by omega)

/- The product and its index. -/

def targetN : ℕ := 40476351620665036743811179797005129273452304284765356847983761772791530086135011097687712896135586057006669510277749580009189011838624238398091180781883625723815622247180448952722758952833721651896915176331157999595686954902803303329952152642546062055978053941555691691138563718631526843506494980054351627108794263950679711565391711967079317265398549713254703576670919763865921746705195302279366467692168438445319219572166714692777489122838492688269671368059586621187176715894578474225639877240877871847772786810836209350254272525213939175671725658033448781955352584784675731029986412669253419747768484495001648564335105611237094526021231636017810522526742347546247305364949820477821970973010599736548532239253873249173498530813871335394883471325759646608578314670746436618564353397514883985883420792654621343980946271801533711209640277008013461010663664196050230069

-- Factorial test adapted from my solution https://lefttosolve.com/r/144448.
lemma prime_test {a m : ℕ} (hl : a < m) (hm : 1 < m) (hu : m < (a+1)^2) :
    m.Coprime a.factorial ↔ m.Prime := by
  constructor
  · intro h
    have hf := (Nat.coprime_factorial_iff (by omega : m ≠ 1)).mp h
    by_contra hnp
    have hb := Nat.minFac_sq_le_self (by omega : 0 < m) hnp
    exact (not_le.mpr hu) ((Nat.pow_le_pow_left hf 2).trans hb)
  · intro h
    exact h.coprime_iff_not_dvd.mpr fun hd => (not_le.mpr hl) (h.dvd_factorial.mp hd)

def small (m : ℕ) : Bool :=
  if m ≤ 46 then decide m.Prime
  else decide (m ≤ 2053) && (Nat.gcd m (Nat.factorial 46) == 1)

lemma small_iff (m : ℕ) : small m = true ↔ m ≤ 2053 ∧ m.Prime := by
  unfold small
  split
  · simp only [decide_eq_true_eq, and_iff_right (by omega : m ≤ 2053)]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ← Nat.coprime_iff_gcd_eq_one]
    by_cases hu : m ≤ 2053
    · rw [prime_test (by omega : 46 < m) (by omega) (by norm_num; omega)]
    · simp [hu]

def byValue : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | m+1 =>
    let s := byValue m
    if small m then (s.1 + 1, s.2 * m) else s

lemma byValue_eq (m : ℕ) (hu : m ≤ 2054) :
    byValue m = (Nat.count Nat.Prime m,
      ∏ i ∈ Finset.range (Nat.count Nat.Prime m), Nat.nth Nat.Prime i) := by
  induction m with
  | zero => simp [byValue]
  | succ m ih =>
    rw [byValue, ih (by omega), Nat.count_succ]
    simp only [small_iff, and_iff_right (by omega : m ≤ 2053)]
    by_cases hm : m.Prime
    · simp only [if_pos hm, Finset.prod_range_succ, Nat.nth_count hm]
    · simp [hm]

set_option maxRecDepth 10000 in
lemma indexed : byValue 2054 = (310, targetN + 1) := by decide +kernel

lemma at310 :
    (∏ i ∈ Finset.range 310, Nat.nth Nat.Prime i) - 1 = targetN := by
  obtain ⟨h,q⟩ := Prod.mk.inj ((byValue_eq 2054 le_rfl).symm.trans indexed)
  rw [← h, q, Nat.add_sub_cancel]

set_option maxRecDepth 16000 in
lemma powerFull : V targetN 6 (targetN + 1) = 2 := by decide +kernel

/- A tree of products shares the work between the complementary exponents. -/

inductive Factors
  | leaf (q : ℕ)
  | join (l r : Factors)

def value : Factors → ℕ
  | .leaf q => q
  | .join l r => value l * value r

def valid (N : ℕ) : Factors → ℕ → Bool
  | .leaf q, t => small q && (Nat.gcd (t + N - 2) N == 1)
  | .join l r, t =>
    valid N l (V N t (value r)) && valid N r (V N t (value l))

lemma valid_ok {N p : ℕ} (hn : 2 ≤ N) (hp : p.Prime) (hd : p ∣ N)
    [CharP K p] {a b : K} (hab : a * b = 1) {t : ℕ} (ht : t ≤ N)
    (hs : (t : K) = a + b) {f : Factors} (h : valid N f t = true)
    (q : ℕ) (hq : q.Prime) (hdq : q ∣ value f) :
    a ^ (value f / q) ≠ 1 := by
  have hz : (N : K) = 0 := (CharP.cast_eq_zero_iff K p N).mpr hd
  induction f generalizing a b t with
  | leaf u =>
    simp only [valid, Bool.and_eq_true, small_iff, beq_iff_eq, ← Nat.coprime_iff_gcd_eq_one] at h
    change q ∣ u at hdq
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq h.1.2).mp hdq
    rw [value, Nat.div_self hq.pos, pow_one]
    intro ha
    rw [ha, one_mul] at hab
    have hw : ((t + N - 2 : ℕ) : K) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, hz, hs, ha, hab]
      norm_num
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, hp, (CharP.cast_eq_zero_iff K p _).mp hw, hd⟩) h.2
  | join l r il ir =>
    rw [valid, Bool.and_eq_true] at h
    rw [value] at hdq ⊢
    rcases hq.dvd_mul.mp hdq with dvd | dvd
    · rw [Nat.mul_comm, Nat.mul_div_assoc _ dvd, pow_mul]
      exact il (powPair hab _) (V_lt hn _ _).le (V_ok hn ht hz hab hs _) h.1 dvd
    · rw [Nat.mul_div_assoc _ dvd, pow_mul]
      exact ir (powPair hab _) (V_lt hn _ _).le (V_ok hn ht hz hab hs _) h.2 dvd

theorem prime_of_test {N t : ℕ} (hn : 2 ≤ N) (ht : t ≤ N) {f : Factors}
    (he : value f = N + 1) (hv : valid N f t = true) (hm : V N t (N + 1) = 2) :
    N.Prime := by
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ N := Nat.minFac_dvd _
  have : Fact p.Prime := ⟨hp⟩
  let L := AlgebraicClosure (ZMod p)
  have hz : (N : L) = 0 := (CharP.cast_eq_zero_iff L p N).mpr hd
  obtain ⟨a,b,hab,hs⟩ := rootPair (t : L)
  have hw := V_ok hn ht hz hab hs.symm (N+1)
  rw [hm, Nat.cast_ofNat] at hw
  have ha := fullTrace (powPair hab _) hw.symm
  have hc := valid_ok hn hp hd hab ht hs.symm hv
  rw [he] at hc
  have ho := orderOf_eq_of_pow_and_pow_div_prime (by omega) ha hc
  have hu := orderBound (p := p) hab hs
  have hl := Nat.le_of_dvd (by omega : 0 < N) hd
  rwa [show N = p by omega]

/- The certificate for all 310 complementary exponents. -/

def factors : Factors :=
  (.join
    (.join
      (.join
        (.join
          (.join
            (.join
              (.join (.join (.leaf 2) (.leaf 3)) (.join (.leaf 5) (.leaf 7)))
              (.join (.join (.leaf 11) (.leaf 13)) (.join (.leaf 17) (.join (.leaf 19) (.leaf 23)))))
            (.join
              (.join (.join (.leaf 29) (.leaf 31)) (.join (.leaf 37) (.join (.leaf 41) (.leaf 43))))
              (.join (.join (.leaf 47) (.leaf 53)) (.join (.leaf 59) (.join (.leaf 61) (.leaf 67))))))
          (.join
            (.join
              (.join (.join (.leaf 71) (.leaf 73)) (.join (.leaf 79) (.leaf 83)))
              (.join (.join (.leaf 89) (.leaf 97)) (.join (.leaf 101) (.join (.leaf 103) (.leaf 107)))))
            (.join
              (.join (.join (.leaf 109) (.leaf 113)) (.join (.leaf 127) (.join (.leaf 131) (.leaf 137))))
              (.join (.join (.leaf 139) (.leaf 149)) (.join (.leaf 151) (.join (.leaf 157) (.leaf 163)))))))
        (.join
          (.join
            (.join
              (.join (.join (.leaf 167) (.leaf 173)) (.join (.leaf 179) (.leaf 181)))
              (.join (.join (.leaf 191) (.leaf 193)) (.join (.leaf 197) (.join (.leaf 199) (.leaf 211)))))
            (.join
              (.join (.join (.leaf 223) (.leaf 227)) (.join (.leaf 229) (.join (.leaf 233) (.leaf 239))))
              (.join (.join (.leaf 241) (.leaf 251)) (.join (.leaf 257) (.join (.leaf 263) (.leaf 269))))))
          (.join
            (.join
              (.join (.join (.leaf 271) (.leaf 277)) (.join (.leaf 281) (.join (.leaf 283) (.leaf 293))))
              (.join (.join (.leaf 307) (.leaf 311)) (.join (.leaf 313) (.join (.leaf 317) (.leaf 331)))))
            (.join
              (.join (.join (.leaf 337) (.leaf 347)) (.join (.leaf 349) (.join (.leaf 353) (.leaf 359))))
              (.join (.join (.leaf 367) (.leaf 373)) (.join (.leaf 379) (.join (.leaf 383) (.leaf 389))))))))
      (.join
        (.join
          (.join
            (.join
              (.join (.join (.leaf 397) (.leaf 401)) (.join (.leaf 409) (.leaf 419)))
              (.join (.join (.leaf 421) (.leaf 431)) (.join (.leaf 433) (.join (.leaf 439) (.leaf 443)))))
            (.join
              (.join (.join (.leaf 449) (.leaf 457)) (.join (.leaf 461) (.join (.leaf 463) (.leaf 467))))
              (.join (.join (.leaf 479) (.leaf 487)) (.join (.leaf 491) (.join (.leaf 499) (.leaf 503))))))
          (.join
            (.join
              (.join (.join (.leaf 509) (.leaf 521)) (.join (.leaf 523) (.join (.leaf 541) (.leaf 547))))
              (.join (.join (.leaf 557) (.leaf 563)) (.join (.leaf 569) (.join (.leaf 571) (.leaf 577)))))
            (.join
              (.join (.join (.leaf 587) (.leaf 593)) (.join (.leaf 599) (.join (.leaf 601) (.leaf 607))))
              (.join (.join (.leaf 613) (.leaf 617)) (.join (.leaf 619) (.join (.leaf 631) (.leaf 641)))))))
        (.join
          (.join
            (.join
              (.join (.join (.leaf 643) (.leaf 647)) (.join (.leaf 653) (.leaf 659)))
              (.join (.join (.leaf 661) (.leaf 673)) (.join (.leaf 677) (.join (.leaf 683) (.leaf 691)))))
            (.join
              (.join (.join (.leaf 701) (.leaf 709)) (.join (.leaf 719) (.join (.leaf 727) (.leaf 733))))
              (.join (.join (.leaf 739) (.leaf 743)) (.join (.leaf 751) (.join (.leaf 757) (.leaf 761))))))
          (.join
            (.join
              (.join (.join (.leaf 769) (.leaf 773)) (.join (.leaf 787) (.join (.leaf 797) (.leaf 809))))
              (.join (.join (.leaf 811) (.leaf 821)) (.join (.leaf 823) (.join (.leaf 827) (.leaf 829)))))
            (.join
              (.join (.join (.leaf 839) (.leaf 853)) (.join (.leaf 857) (.join (.leaf 859) (.leaf 863))))
              (.join (.join (.leaf 877) (.leaf 881)) (.join (.leaf 883) (.join (.leaf 887) (.leaf 907)))))))))
    (.join
      (.join
        (.join
          (.join
            (.join
              (.join (.join (.leaf 911) (.leaf 919)) (.join (.leaf 929) (.leaf 937)))
              (.join (.join (.leaf 941) (.leaf 947)) (.join (.leaf 953) (.join (.leaf 967) (.leaf 971)))))
            (.join
              (.join (.join (.leaf 977) (.leaf 983)) (.join (.leaf 991) (.join (.leaf 997) (.leaf 1009))))
              (.join (.join (.leaf 1013) (.leaf 1019)) (.join (.leaf 1021) (.join (.leaf 1031) (.leaf 1033))))))
          (.join
            (.join
              (.join (.join (.leaf 1039) (.leaf 1049)) (.join (.leaf 1051) (.leaf 1061)))
              (.join (.join (.leaf 1063) (.leaf 1069)) (.join (.leaf 1087) (.join (.leaf 1091) (.leaf 1093)))))
            (.join
              (.join (.join (.leaf 1097) (.leaf 1103)) (.join (.leaf 1109) (.join (.leaf 1117) (.leaf 1123))))
              (.join (.join (.leaf 1129) (.leaf 1151)) (.join (.leaf 1153) (.join (.leaf 1163) (.leaf 1171)))))))
        (.join
          (.join
            (.join
              (.join (.join (.leaf 1181) (.leaf 1187)) (.join (.leaf 1193) (.leaf 1201)))
              (.join (.join (.leaf 1213) (.leaf 1217)) (.join (.leaf 1223) (.join (.leaf 1229) (.leaf 1231)))))
            (.join
              (.join (.join (.leaf 1237) (.leaf 1249)) (.join (.leaf 1259) (.join (.leaf 1277) (.leaf 1279))))
              (.join (.join (.leaf 1283) (.leaf 1289)) (.join (.leaf 1291) (.join (.leaf 1297) (.leaf 1301))))))
          (.join
            (.join
              (.join (.join (.leaf 1303) (.leaf 1307)) (.join (.leaf 1319) (.join (.leaf 1321) (.leaf 1327))))
              (.join (.join (.leaf 1361) (.leaf 1367)) (.join (.leaf 1373) (.join (.leaf 1381) (.leaf 1399)))))
            (.join
              (.join (.join (.leaf 1409) (.leaf 1423)) (.join (.leaf 1427) (.join (.leaf 1429) (.leaf 1433))))
              (.join (.join (.leaf 1439) (.leaf 1447)) (.join (.leaf 1451) (.join (.leaf 1453) (.leaf 1459))))))))
      (.join
        (.join
          (.join
            (.join
              (.join (.join (.leaf 1471) (.leaf 1481)) (.join (.leaf 1483) (.leaf 1487)))
              (.join (.join (.leaf 1489) (.leaf 1493)) (.join (.leaf 1499) (.join (.leaf 1511) (.leaf 1523)))))
            (.join
              (.join (.join (.leaf 1531) (.leaf 1543)) (.join (.leaf 1549) (.join (.leaf 1553) (.leaf 1559))))
              (.join (.join (.leaf 1567) (.leaf 1571)) (.join (.leaf 1579) (.join (.leaf 1583) (.leaf 1597))))))
          (.join
            (.join
              (.join (.join (.leaf 1601) (.leaf 1607)) (.join (.leaf 1609) (.join (.leaf 1613) (.leaf 1619))))
              (.join (.join (.leaf 1621) (.leaf 1627)) (.join (.leaf 1637) (.join (.leaf 1657) (.leaf 1663)))))
            (.join
              (.join (.join (.leaf 1667) (.leaf 1669)) (.join (.leaf 1693) (.join (.leaf 1697) (.leaf 1699))))
              (.join (.join (.leaf 1709) (.leaf 1721)) (.join (.leaf 1723) (.join (.leaf 1733) (.leaf 1741)))))))
        (.join
          (.join
            (.join
              (.join (.join (.leaf 1747) (.leaf 1753)) (.join (.leaf 1759) (.leaf 1777)))
              (.join (.join (.leaf 1783) (.leaf 1787)) (.join (.leaf 1789) (.join (.leaf 1801) (.leaf 1811)))))
            (.join
              (.join (.join (.leaf 1823) (.leaf 1831)) (.join (.leaf 1847) (.join (.leaf 1861) (.leaf 1867))))
              (.join (.join (.leaf 1871) (.leaf 1873)) (.join (.leaf 1877) (.join (.leaf 1879) (.leaf 1889))))))
          (.join
            (.join
              (.join (.join (.leaf 1901) (.leaf 1907)) (.join (.leaf 1913) (.join (.leaf 1931) (.leaf 1933))))
              (.join (.join (.leaf 1949) (.leaf 1951)) (.join (.leaf 1973) (.join (.leaf 1979) (.leaf 1987)))))
            (.join
              (.join (.join (.leaf 1993) (.leaf 1997)) (.join (.leaf 1999) (.join (.leaf 2003) (.leaf 2011))))
              (.join (.join (.leaf 2017) (.leaf 2027)) (.join (.leaf 2029) (.join (.leaf 2039) (.leaf 2053))))))))))

lemma matchesN : value factors = targetN + 1 := by decide +kernel

set_option maxRecDepth 16000 in
lemma checks : valid targetN factors 6 = true := by decide +kernel

lemma primeAt310 : targetN.Prime :=
  prime_of_test (by decide) (by decide) matchesN checks powerFull

end Kummer310

theorem OMA.solution : OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R1_H1_R1_H2_R1.H1 := by
  intro N hN
  refine ⟨310, by omega, by decide, ?_⟩
  rw [Kummer310.at310]
  exact Kummer310.primeAt310
