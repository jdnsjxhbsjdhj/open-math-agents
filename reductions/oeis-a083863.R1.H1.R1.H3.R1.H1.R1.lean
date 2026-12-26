import OMAReductions.R_oeis_a083863_R1_H1_R1_H3_R1
import Mathlib

-- Reduction oeis-a083863.R1.H1.R1.H3.R1.H1.R1
-- Credit: @MonMothma1ABY

/- Write xₖ for the numerator before cancellation, so b n k = xₖ / 3.
Until a hit, the quotient q = xₖ / 3 (natural division) has no odd prime
in common with xₖ. Each step with q ≥ 3 adds a new prime or makes the
numerator divisible by four for the first time. The latter exception is
real, as 14 goes to 56. Thus a surviving orbit has at least k - 1 distinct
prime divisors at time k. After a hit the set is constant instead.

Split the prime divisors at 2^k. We only need the bound on the lower
part along an unbounded subsequence, and the bound on the upper part
eventually. Both estimates are open. The converse below shows that
termination for an individual start implies both estimates eventually. -/

namespace OMA.R_oeis_a083863_R1_H1_R1_H3_R1_H1_R1

open OMA.S_oeis_a083863

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7294193c813c5977843489bac963c507d616ecb/reductions/oeis-a083863.R1.H1.R1.H3.R1.lean#L68-L100 (via LTS Wiki)
-- Credit: @sbkoth. The next three lemmas inline the numerator map.
private lemma floor_nat_div_three (a : ℕ) :
    Int.floor ((a : ℚ) / 3) = ((a / 3 : ℕ) : ℤ) := by
  have hpos : (0 : ℚ) < 3 := by norm_num
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hpos]
    exact_mod_cast (Nat.div_mul_le_self a 3)
  · rw [div_lt_iff₀ hpos]
    have hlt : a < (a / 3 + 1) * 3 := by
      have := Nat.div_add_mod a 3
      have := Nat.mod_lt a (by decide : 0 < 3)
      omega
    exact_mod_cast hlt

private lemma b_eq_g_div_three (n k : ℕ) :
    b n k = (((fun x : ℕ => x * (x / 3))^[k] n : ℕ) : ℚ) / 3 := by
  induction k with
  | zero => simp [b]
  | succ k ih =>
    rw [b, ih, floor_nat_div_three, Function.iterate_succ_apply', Int.cast_natCast, Nat.cast_mul]
    ring

private lemma reaches_of_zero {n : ℕ} (h : ∃ k : ℕ, (fun x : ℕ => x * (x / 3))^[k] n % 3 = 0) :
    ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, (((fun x : ℕ => x * (x / 3))^[k] n / 3 : ℕ) : ℤ), ?_⟩
  rw [b_eq_g_div_three]
  have hdvd : 3 ∣ (fun x : ℕ => x * (x / 3))^[k] n := Nat.dvd_of_mod_eq_zero hk
  have heq : (fun x : ℕ => x * (x / 3))^[k] n = 3 * ((fun x : ℕ => x * (x / 3))^[k] n / 3) := (Nat.mul_div_cancel' hdvd).symm
  conv_lhs => rw [heq]
  rw [Nat.cast_mul, Int.cast_natCast]
  push_cast
  ring

/-- An odd prime of the quotient cannot already divide the numerator. -/
lemma fresh {x p : ℕ} (hx : x % 3 ≠ 0) (hp : 2 < p) (hd : p ∣ x / 3) :
    ¬ p ∣ x := by
  intro h
  have hr : p ∣ x % 3 := by
    rw [Nat.mod_eq_sub_mul_div]
    exact Nat.dvd_sub h (dvd_mul_of_dvd_right hd 3)
  have := Nat.le_of_dvd (by omega : 0 < x % 3) hr
  omega

/-- Removing a single factor of two suffices when 4 does not divide q. -/
lemma odd_prime_of_quotient {q : ℕ} (hq : 3 ≤ q) (h4 : ¬ 4 ∣ q) :
    ∃ p : ℕ, 2 < p ∧ p.Prime ∧ p ∣ q := by
  obtain ⟨d, hd, ho, hdq⟩ : ∃ d : ℕ, 1 < d ∧ ¬ 2 ∣ d ∧ d ∣ q := by
    by_cases h : 2 ∣ q
    · exact ⟨q / 2, by omega, by omega, 2, (Nat.div_mul_cancel h).symm⟩
    · exact ⟨q, by omega, h, dvd_refl q⟩
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
  have hn : p ≠ 2 := by
    intro he
    exact ho (he ▸ hpd)
  exact ⟨p, lt_of_le_of_ne hp.two_le hn.symm, hp, hpd.trans hdq⟩

/-- The indicator pays for a possible step with unchanged prime support. -/
lemma gain (x : ℕ) (hx : 9 ≤ x) (hs : x % 3 ≠ 0) :
    x.primeFactors.card + (if 4 ∣ x then 1 else 0) <
      (x * (x / 3)).primeFactors.card + (if 4 ∣ x * (x / 3) then 1 else 0) := by
  have hn : x * (x / 3) ≠ 0 := mul_ne_zero (by omega) (by omega)
  have hsub := Nat.primeFactors_mono (dvd_mul_right x (x / 3)) hn
  by_cases h4 : 4 ∣ x / 3
  · have ha : ¬ 4 ∣ x := by omega
    have hb : 4 ∣ x * (x / 3) := dvd_mul_of_dvd_right h4 _
    rw [if_neg ha, if_pos hb]
    have := Finset.card_le_card hsub
    omega
  · obtain ⟨p, hp, hpr, hd⟩ := odd_prime_of_quotient (by omega) h4
    have hnmem : p ∉ x.primeFactors := fun h =>
      fresh hs hp hd (Nat.dvd_of_mem_primeFactors h)
    have hmem := hpr.mem_primeFactors (dvd_mul_of_dvd_right hd x) hn
    have hc := Finset.card_lt_card (show x.primeFactors ⊂ (x * (x / 3)).primeFactors from
      ⟨hsub, fun h => hnmem (h hmem)⟩)
    have hkeep : 4 ∣ x → 4 ∣ x * (x / 3) := fun h => dvd_mul_of_dvd_left h _
    split_ifs <;> omega

/-- Even at a step with no new odd prime, the weighted count grows. -/
lemma linear_growth (n : ℕ) (hn : 6 ≤ n)
    (hs : ∀ j : ℕ, (fun x : ℕ => x * (x / 3))^[j] n % 3 ≠ 0) (k : ℕ) :
    let x := (fun x : ℕ => x * (x / 3))^[k + 1] n
    12 ≤ x ∧ k + 1 ≤ x.primeFactors.card + (if 4 ∣ x then 1 else 0) := by
  induction k with
  | zero =>
    have hx : 12 ≤ n * (n / 3) := Nat.mul_le_mul hn (by omega : 2 ≤ n / 3)
    have hc := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr
      (show 1 < n * (n / 3) by omega))
    exact ⟨hx, le_trans hc (Nat.le_add_right _ _)⟩
  | succ k ih =>
    let x := (fun x : ℕ => x * (x / 3))^[k + 1] n
    obtain ⟨hl, hc⟩ := ih
    change 12 ≤ x at hl
    have hg := gain x (by omega) (hs (k + 1))
    rw [Function.iterate_succ_apply']
    exact ⟨le_trans hl (Nat.le_mul_of_pos_right x (by omega : 0 < x / 3)),
      Nat.succ_le_of_lt (lt_of_le_of_lt hc hg)⟩

/-- On a tail starting at a multiple of 3, the prime support stays fixed. -/
lemma stable_support {x : ℕ} (h : 3 ∣ x) (j : ℕ) :
    3 ∣ (fun x : ℕ => x * (x / 3))^[j] x ∧ ((fun x : ℕ => x * (x / 3))^[j] x).primeFactors = x.primeFactors := by
  induction j with
  | zero => exact ⟨h, rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨dvd_mul_of_dvd_left ih.1 _, Eq.trans ?_ ih.2⟩
    let y := (fun x : ℕ => x * (x / 3))^[j] x
    change (y * (y / 3)).primeFactors = y.primeFactors
    have hy : 3 ∣ y := ih.1
    by_cases h0 : y = 0
    · simp [h0]
    have hq : y / 3 ≠ 0 := by omega
    have hd : y / 3 ∣ y := ⟨3, (Nat.div_mul_cancel hy).symm⟩
    rw [Nat.primeFactors_mul h0 hq, Finset.union_eq_left.mpr (Nat.primeFactors_mono hd h0)]

/-- A hit implies the strict bound eventually even on the entire support. -/
lemma eventual_bound (n : ℕ) (hit : ∃ j : ℕ, ∃ m : ℤ, b n j = (m : ℚ)) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      2 * ((fun x : ℕ => x * (x / 3))^[k] n).primeFactors.card + 1 < k := by
  obtain ⟨j, m, hm⟩ := hit
  rw [b_eq_g_div_three] at hm
  let x := (fun x : ℕ => x * (x / 3))^[j] n
  have he : (x : ℤ) = m * 3 := by
    change (x : ℚ) / 3 = (m : ℚ) at hm
    exact_mod_cast (div_eq_iff (by norm_num : (3 : ℚ) ≠ 0)).mp hm
  have hd : 3 ∣ x := by omega
  refine ⟨j + 2 * x.primeFactors.card + 2, ?_⟩
  intro k hk
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (by omega : j ≤ k)
  rw [Nat.add_comm j i, Function.iterate_add_apply, (stable_support hd i).2]
  omega

/-- At arbitrarily late times at most (k-1)/2 primes in the support are ≤ 2^k. -/
def H1 : Prop :=
  let g := fun x : ℕ => x * (x/3)
  ∀ n : ℕ, 6 ≤ n → n % 531441 ∈ [420961,125716,480010,224131,401278,106033,460327,33862,388156,151960,506254,289741,466888,348790,525937,259123,436270,141025,318172,42610,219757,101659,278806,16366,370660,134464,311611,232879,410026,114781,291928,200803,377950,318901,496048,102388,279535,161437,338584,36778,391072,95827,272974,56461,233608,115510,292657,32404,386698,91453,268600,52087,229234,111136,288283,38965,393259,157063,334210,58648,235795,117697,471991,29524,206671,88573,442867,108256,462550,167305,344452,36085,213232,154183,508477,55768,232915,351013,528160,261346,438493,320395,497542,44833,221980,103882,458176,71077,248224,130126,307273,90760,445054,149809,326956,28066,382360,323311,500458,106798,283945,165847,520141,14944,192091,133042,487336,34627,211774,329872,507019,84928,262075,321124,498271,45562,222709,163660,340807,196465,373612,78367,255514,58684,412978,117733,472027,81310,258457,140359,494653,219091,396238,160042,514336,28822,205969,87871,265018,48505,402799,107554,284701,4765,181912,63814,240961,24448,378742,83497,260644,195034,372181,254083,431230,37570,391864,155668,509962,27364,381658,145462,499756,47047,401341,106096,283243,92974,270121,152023,329170,112657,466951,171706,348853,265747,442894,147649,324796,49234,403528,167332,344479,252625,429772,311674,488821,114844,469138,351040,528187,178312,355459,60214,414508,20848,375142,79897,434191,243922,421069,302971,480118,106141,460435,342337,519484,9913,187060,128011,305158,29596,206743,265792,442939,36157,213304,154255,331402,114889,469183,173938,528232,238090,415237,119992,297139,21577,375871,139675,316822,8455,185602,67504,244651,28138,382432,87187,264334,4081,358375,122179,476473,23764,378058,82813,259960,207472,384619,325570,502717,109057,286204,168106,345253,199534,376681] →
    (∀ j < 36, g^[j] n % 3 ≠ 0) → g^[12] n % 3 = 1 →
    ∀ K : ℕ, ∃ k, K ≤ k ∧
    2 * ((g^[k] n).primeFactors.filter (fun p => p ≤ 2^k)).card + 1 ≤ k

/-- Eventually strictly fewer than (k-1)/2 primes in the support are > 2^k. -/
def H2 : Prop :=
  let g := fun x : ℕ => x * (x/3)
  ∀ n : ℕ, 6 ≤ n → n % 531441 ∈ [420961,125716,480010,224131,401278,106033,460327,33862,388156,151960,506254,289741,466888,348790,525937,259123,436270,141025,318172,42610,219757,101659,278806,16366,370660,134464,311611,232879,410026,114781,291928,200803,377950,318901,496048,102388,279535,161437,338584,36778,391072,95827,272974,56461,233608,115510,292657,32404,386698,91453,268600,52087,229234,111136,288283,38965,393259,157063,334210,58648,235795,117697,471991,29524,206671,88573,442867,108256,462550,167305,344452,36085,213232,154183,508477,55768,232915,351013,528160,261346,438493,320395,497542,44833,221980,103882,458176,71077,248224,130126,307273,90760,445054,149809,326956,28066,382360,323311,500458,106798,283945,165847,520141,14944,192091,133042,487336,34627,211774,329872,507019,84928,262075,321124,498271,45562,222709,163660,340807,196465,373612,78367,255514,58684,412978,117733,472027,81310,258457,140359,494653,219091,396238,160042,514336,28822,205969,87871,265018,48505,402799,107554,284701,4765,181912,63814,240961,24448,378742,83497,260644,195034,372181,254083,431230,37570,391864,155668,509962,27364,381658,145462,499756,47047,401341,106096,283243,92974,270121,152023,329170,112657,466951,171706,348853,265747,442894,147649,324796,49234,403528,167332,344479,252625,429772,311674,488821,114844,469138,351040,528187,178312,355459,60214,414508,20848,375142,79897,434191,243922,421069,302971,480118,106141,460435,342337,519484,9913,187060,128011,305158,29596,206743,265792,442939,36157,213304,154255,331402,114889,469183,173938,528232,238090,415237,119992,297139,21577,375871,139675,316822,8455,185602,67504,244651,28138,382432,87187,264334,4081,358375,122179,476473,23764,378058,82813,259960,207472,384619,325570,502717,109057,286204,168106,345253,199534,376681] →
    (∀ j < 36, g^[j] n % 3 ≠ 0) → g^[12] n % 3 = 1 →
    ∃ K : ℕ, ∀ k, K ≤ k →
    2 * ((g^[k] n).primeFactors.filter (fun p => 2^k < p)).card + 1 < k

theorem main : H1 → H2 → OMA.R_oeis_a083863_R1_H1_R1_H3_R1.H1 := by
  intro small large n hn hc hs ht
  obtain ⟨K, hl⟩ := large n hn hc hs ht
  obtain ⟨k, hk, hu⟩ := small n hn hc hs ht K
  have hv := hl k hk
  by_contra h
  have hsurv : ∀ j : ℕ, (fun x : ℕ => x * (x / 3))^[j] n % 3 ≠ 0 :=
    fun j hj => h (reaches_of_zero ⟨j, hj⟩)
  cases k with
  | zero => omega
  | succ k =>
    let x := (fun x : ℕ => x * (x / 3))^[k + 1] n
    have hg : k + 1 ≤ x.primeFactors.card + (if 4 ∣ x then 1 else 0) :=
      (linear_growth n hn hsurv k).2
    have ha := Finset.card_filter_add_card_filter_not
      (s := x.primeFactors) (p := fun p => p ≤ 2 ^ (k + 1))
    simp only [not_le] at ha
    change 2 * (x.primeFactors.filter (fun p => p ≤ 2 ^ (k + 1))).card + 1 ≤ k + 1 at hu
    change 2 * (x.primeFactors.filter (fun p => 2 ^ (k + 1) < p)).card + 1 < k + 1 at hv
    split_ifs at hg <;> omega

end OMA.R_oeis_a083863_R1_H1_R1_H3_R1_H1_R1

