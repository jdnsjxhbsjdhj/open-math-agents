import OMAReductions.R_OeisA238585_conjecture_3_R2_H2_R1
import Mathlib

-- Step OeisA238585.conjecture_3.R2.H2.R1.H1: hypothesis H1 of reduction OeisA238585.conjecture_3.R2.H2.R1
-- Credit: @erubboli

/-!
OEIS A238585, conjecture (ii), restricted to 101 ≤ n ≤ 400.
L uses zero-based prime indices. W starts at n = 101 and stores the
prime index p, not the p-th prime. Read right to left, four decimal digits per prime and two per witness.
The kernel checks all entries, using one interval per prime gap.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/32b7255c769d32f30f13f6ea52ac5ffb45a47057/proofs/OeisA238585.conjecture_3.R2.H1.lean (via LTS Wiki)
-- Credit: @PhantasticUniverse and @dogaozden (prime table method, adapted)
namespace A238585Tail

def L (i : ℕ) : ℕ :=
  2741_2731_2729_2719_2713_2711_2707_2699_2693_2689_2687_2683_2677_2671_2663_2659_2657_2647_2633_2621_2617_2609_2593_2591_2579_2557_2551_2549_2543_2539_2531_2521_2503_2477_2473_2467_2459_2447_2441_2437_2423_2417_2411_2399_2393_2389_2383_2381_2377_2371_2357_2351_2347_2341_2339_2333_2311_2309_2297_2293_2287_2281_2273_2269_2267_2251_2243_2239_2237_2221_2213_2207_2203_2179_2161_2153_2143_2141_2137_2131_2129_2113_2111_2099_2089_2087_2083_2081_2069_2063_2053_2039_2029_2027_2017_2011_2003_1999_1997_1993_1987_1979_1973_1951_1949_1933_1931_1913_1907_1901_1889_1879_1877_1873_1871_1867_1861_1847_1831_1823_1811_1801_1789_1787_1783_1777_1759_1753_1747_1741_1733_1723_1721_1709_1699_1697_1693_1669_1667_1663_1657_1637_1627_1621_1619_1613_1609_1607_1601_1597_1583_1579_1571_1567_1559_1553_1549_1543_1531_1523_1511_1499_1493_1489_1487_1483_1481_1471_1459_1453_1451_1447_1439_1433_1429_1427_1423_1409_1399_1381_1373_1367_1361_1327_1321_1319_1307_1303_1301_1297_1291_1289_1283_1279_1277_1259_1249_1237_1231_1229_1223_1217_1213_1201_1193_1187_1181_1171_1163_1153_1151_1129_1123_1117_1109_1103_1097_1093_1091_1087_1069_1063_1061_1051_1049_1039_1033_1031_1021_1019_1013_1009_0997_0991_0983_0977_0971_0967_0953_0947_0941_0937_0929_0919_0911_0907_0887_0883_0881_0877_0863_0859_0857_0853_0839_0829_0827_0823_0821_0811_0809_0797_0787_0773_0769_0761_0757_0751_0743_0739_0733_0727_0719_0709_0701_0691_0683_0677_0673_0661_0659_0653_0647_0643_0641_0631_0619_0617_0613_0607_0601_0599_0593_0587_0577_0571_0569_0563_0557_0547_0541_0523_0521_0509_0503_0499_0491_0487_0479_0467_0463_0461_0457_0449_0443_0439_0433_0431_0421_0419_0409_0401_0397_0389_0383_0379_0373_0367_0359_0353_0349_0347_0337_0331_0317_0313_0311_0307_0293_0283_0281_0277_0271_0269_0263_0257_0251_0241_0239_0233_0229_0227_0223_0211_0199_0197_0193_0191_0181_0179_0173_0167_0163_0157_0151_0149_0139_0137_0131_0127_0113_0109_0107_0103_0101_0097_0089_0083_0079_0073_0071_0067_0061_0059_0053_0047_0043_0041_0037_0031_0029_0023_0019_0017_0013_0011_0007_0005_0003_0002 / 10000^i % 10000

def W (i : ℕ) : ℕ :=
  11_11_05_47_05_05_05_03_02_37_02_05_41_05_23_05_11_05_02_05_05_03_13_11_07_11_05_19_02_07_11_03_05_02_11_05_03_13_11_13_11_05_13_13_05_37_05_31_02_89_29_11_13_03_07_02_67_05_11_05_41_05_13_13_11_11_13_03_17_13_05_05_05_11_83_29_02_31_05_11_03_53_05_13_05_02_29_05_47_13_05_37_03_11_89_13_02_03_11_13_02_19_05_05_07_05_05_11_13_07_03_13_11_13_07_05_11_11_11_13_03_13_05_05_29_05_05_02_17_07_05_02_11_59_13_05_17_03_05_17_13_02_02_03_13_02_03_17_03_13_05_05_31_05_05_47_43_02_37_02_03_05_23_43_05_13_11_43_03_05_03_02_03_13_07_23_02_07_05_11_11_02_37_05_03_37_17_11_07_17_05_19_05_11_05_31_07_02_03_05_05_05_41_07_11_05_03_19_05_05_73_11_02_02_03_11_05_11_05_02_03_13_31_11_13_05_17_03_13_07_17_03_02_03_02_41_03_02_02_11_03_11_13_13_07_41_13_02_03_17_17_03_05_02_07_05_02_02_03_73_19_05_02_17_03_37_23_03_02_03_23_05_03_05_03_03_47_02_05_13_03_11_05_43_13_05_05_71_02_02_03_05_02_13_02_03_11_13_17_02 / 100^i % 100

/-- For the prime table the only possible small divisors are covered
by 53 factorial. Outside the table interval, use ordinary primality. -/
def small (n : ℕ) : Bool :=
  if 53 < n ∧ n < 54^2 then decide (Nat.gcd n (Nat.factorial 53) = 1)
  else decide (Nat.Prime n)

lemma small_eq_true_iff_prime (n : ℕ) : small n = true ↔ Nat.Prime n := by
  unfold small
  split
  next h =>
    rw [decide_eq_true_eq]
    constructor
    · intro hg
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega, fun m hm hs hd => ?_⟩
      have hsmall : m ≤ 53 := by
        by_contra! e
        have hsq := Nat.le_sqrt.mp hs
        nlinarith [h.2]
      have he := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) hsmall)
      rw [hg] at he
      have := Nat.eq_one_of_dvd_one he
      omega
    · intro hp
      change Nat.Coprime n (Nat.factorial 53)
      rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
      exact not_le.mpr h.1
  next => simp

/-- At each step count primes only on the new interval rather than
recomputing the prefix from zero. -/
def advance (i : ℕ) : Prop :=
  let a := L i
  let b := L (i+1)
  a ≤ b ∧ small b = true ∧ Nat.count (fun t => small (a+t) = true) (b-a) = 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma increments : ∀ i < 399, advance i := by
  unfold advance
  decide +kernel

lemma table : ∀ i < 400, Nat.Prime (L i) ∧ Nat.count Nat.Prime (L i) = i := by
  intro i
  induction i with
  | zero => intro _; decide +kernel
  | succ i ih =>
    intro hi
    obtain ⟨hab, hb, hcount⟩ := increments i (by omega)
    have hcount' : Nat.count (fun t => Nat.Prime (L i + t)) (L (i+1) - L i) = 1 := by
      simpa only [Nat.count_eq_card_filter_range, small_eq_true_iff_prime] using hcount
    have h := Nat.count_add Nat.Prime (L i) (L (i+1) - L i)
    rw [Nat.add_sub_of_le hab, hcount', (ih (by omega)).2] at h
    exact ⟨(small_eq_true_iff_prime _).mp hb, h⟩

lemma nth_eq (i : ℕ) (hi : i < 400) : Nat.nth Nat.Prime i = L i := by
  obtain ⟨h1, h2⟩ := table i hi
  have := Nat.nth_count h1
  rw [h2] at this
  exact this

/-- All outputs are below 2751 squared, so the factorial contains every
possible divisor between two and the square root. -/
def checkOutput (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < 2751^2 ∧ Nat.gcd n (Nat.factorial 2750) = 1)

lemma checkOutput_sound (n : ℕ) (h : checkOutput n = true) : n.Prime := by
  obtain ⟨hn, htop, hg⟩ := of_decide_eq_true h
  refine Nat.prime_def_le_sqrt.mpr ⟨hn, fun m hm hle hd => ?_⟩
  have hsmall : m ≤ 2750 := by
    by_contra! hlarge
    have hsq := Nat.le_sqrt.mp hle
    nlinarith
  have he := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) hsmall)
  rw [hg] at he
  have := Nat.eq_one_of_dvd_one he
  omega

def ok (n : ℕ) : Bool :=
  decide (W (n - 101) < n) && small (W (n - 101)) &&
    checkOutput (L (n - 1) ^ 2 + (L (W (n - 101) - 1) - 1) ^ 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okall : ∀ i < 300, ok (i+101) = true := by
  decide +kernel

end A238585Tail

open A238585Tail in
theorem OMA.solution : OMA.R_OeisA238585_conjecture_3_R2_H2_R1.H1 := by
  intro n hlo hhi
  have h := okall (n-101) (by omega)
  rw [Nat.sub_add_cancel (by omega : 101 ≤ n)] at h
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlt, hp⟩, hq⟩ := h
  refine ⟨W (n - 101), hlt, (small_eq_true_iff_prime _).mp hp, ?_⟩
  rw [nth_eq (n - 1) (by omega), nth_eq (W (n - 101) - 1) (by omega)]
  exact checkOutput_sound _ hq
