import OMAReductions.R_mse_1402023_R1_H2_R1
import Mathlib

/-!
# Proof of `mse-1402023.R1.H2.R1.H1`

For every `1 ≤ n ≤ 300`, we show that
`σ 1 ((σ 1 n) ^ σ 0 n) ≠ (2 ^ (σ 0 n + 1) - 1) * σ 1 (n ^ σ 0 n)`
by comparing both sides modulo `1000000007` using a verified multiplicative prime-power evaluator.
Thus `mse-1402023.R1.H2.R1.H1` holds vacuously for all `n ≤ 300`.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private abbrev M : ℕ := 1000000007

private def geomSumMod (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (geomSumMod p k * p + 1) % M

private theorem sum_range_pow_succ (p k : ℕ) :
    ∑ i ∈ Finset.range (k + 2), p ^ i = (∑ i ∈ Finset.range (k + 1), p ^ i) * p + 1 := by
  rw [Finset.sum_range_succ']
  simp only [pow_zero, pow_succ, Finset.sum_mul]

private theorem geomSumMod_eq (p k : ℕ) :
    geomSumMod p k = (∑ i ∈ Finset.range (k + 1), p ^ i) % M := by
  induction k with
  | zero => simp [geomSumMod, M]
  | succ k ih =>
    rw [geomSumMod, sum_range_pow_succ, ih]
    rw [Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]

private def padicSplit : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, n => (0, n)
  | fuel + 1, p, n =>
    if p ≤ 1 then (0, n)
    else if n % p = 0 then
      let r := padicSplit fuel p (n / p)
      (r.1 + 1, r.2)
    else (0, n)

private theorem padicSplit_spec (fuel p n : ℕ) (hp : 2 ≤ p) (hpos : 0 < n) (hle : n ≤ fuel) :
    n = p ^ (padicSplit fuel p n).1 * (padicSplit fuel p n).2 ∧
    0 < (padicSplit fuel p n).2 ∧ ¬ p ∣ (padicSplit fuel p n).2 := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    unfold padicSplit
    have hp1 : ¬ p ≤ 1 := by omega
    simp only [hp1, ↓reduceIte]
    split_ifs with hd
    · have hqpos : 0 < n / p :=
        Nat.div_pos (Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero hd)) (by omega)
      have hqlt : n / p < n := Nat.div_lt_self hpos (by omega)
      have hsub := ih (n / p) hqpos (by omega)
      refine ⟨?_, hsub.2.1, hsub.2.2⟩
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)
      calc n = p * (n / p) := hmul.symm
        _ = p * (p ^ (padicSplit fuel p (n / p)).1 * (padicSplit fuel p (n / p)).2) := by
            rw [← hsub.1]
        _ = p ^ ((padicSplit fuel p (n / p)).1 + 1) * (padicSplit fuel p (n / p)).2 := by
            rw [pow_succ', mul_assoc]
    · refine ⟨by simp, hpos, ?_⟩
      intro h
      exact hd (Nat.mod_eq_zero_of_dvd h)

private def sigmaPowModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | fuel + 1, p, n, d =>
    if n ≤ 1 then 1
    else if p ≤ 1 then 1
    else if n % p = 0 then
      let s := padicSplit n p n
      (geomSumMod p (s.1 * d) * sigmaPowModAux fuel (p + 1) s.2 d) % M
    else
      sigmaPowModAux fuel (p + 1) n d

private theorem sigmaPowModAux_eq (fuel p n d : ℕ) (hp : 2 ≤ p) (hpos : 0 < n)
    (hfuel : n < p + fuel) (hmin : ∀ q : ℕ, q < p → q.Prime → ¬ q ∣ n) :
    sigmaPowModAux fuel p n d = (σ 1 (n ^ d)) % M := by
  induction fuel generalizing p n with
  | zero =>
    have hn1 : n = 1 := by
      by_contra hne
      have hm := Nat.minFac_prime hne
      have hd := Nat.minFac_dvd n
      have hge : p ≤ n.minFac := by
        by_contra hlt
        exact hmin n.minFac (by omega) hm hd
      have hle2 : n.minFac ≤ n := Nat.minFac_le hpos
      omega
    subst hn1
    simp [sigmaPowModAux, M]
  | succ fuel ih =>
    unfold sigmaPowModAux
    by_cases hn1 : n ≤ 1
    · have : n = 1 := by omega
      subst this
      simp [M]
    · have hp1 : ¬ p ≤ 1 := by omega
      simp only [hn1, hp1, ↓reduceIte]
      split_ifs with hd
      · have hpprime : p.Prime := by
          have hm := Nat.minFac_prime (by omega : p ≠ 1)
          have hdm : p.minFac ∣ n := (Nat.minFac_dvd p).trans (Nat.dvd_of_mod_eq_zero hd)
          have hge : p ≤ p.minFac := by
            by_contra hlt
            exact hmin p.minFac (by omega) hm hdm
          have hle : p.minFac ≤ p := Nat.minFac_le (by omega)
          have heq : p.minFac = p := by omega
          exact heq ▸ hm
        have hsp := padicSplit_spec n p n hp hpos (le_refl n)
        set e := (padicSplit n p n).1
        set r := (padicSplit n p n).2
        have hepos : 1 ≤ e := by
          by_contra h0
          have he0 : e = 0 := by omega
          have hnr : n = r := by simpa [he0] using hsp.1
          exact hsp.2.2 (hnr ▸ Nat.dvd_of_mod_eq_zero hd)
        have hrlt : r < n := by
          have hpge2 : 2 ≤ p ^ e := le_trans hp (Nat.le_self_pow (by omega) p)
          nlinarith [hsp.1, hsp.2.1]
        have hminr : ∀ q : ℕ, q < p + 1 → q.Prime → ¬ q ∣ r := by
          intro q hq hqp hqr
          by_cases hqp' : q < p
          · exact hmin q hqp' hqp (hqr.trans ⟨p ^ e, by rw [mul_comm]; exact hsp.1⟩)
          · have : q = p := by omega
            subst this
            exact hsp.2.2 hqr
        have hih := ih (p + 1) r (by omega) hsp.2.1 (by omega) hminr
        have hcop : Nat.Coprime (p ^ (e * d)) (r ^ d) := by
          have hcop1 : Nat.Coprime p r := hpprime.coprime_iff_not_dvd.mpr hsp.2.2
          exact (hcop1.pow_left (e * d)).pow_right d
        have hpow : n ^ d = p ^ (e * d) * r ^ d := by
          rw [hsp.1, mul_pow, ← pow_mul]
        rw [hpow, isMultiplicative_sigma.map_mul_of_coprime hcop]
        rw [sigma_apply_prime_pow hpprime]
        simp only [mul_one, pow_one]
        rw [geomSumMod_eq, hih, Nat.mod_mul_mod, Nat.mul_mod_mod]
      · have hmin' : ∀ q : ℕ, q < p + 1 → q.Prime → ¬ q ∣ n := by
          intro q hq hqp hqn
          by_cases hqp' : q < p
          · exact hmin q hqp' hqp hqn
          · have : q = p := by omega
            subst this
            exact hd (Nat.mod_eq_zero_of_dvd hqn)
        exact ih (p + 1) n (by omega) hpos (by omega) hmin'

private def sigmaPowMod (n d : ℕ) : ℕ := sigmaPowModAux (n + 1) 2 n d

private theorem sigmaPowMod_eq (n d : ℕ) (hpos : 0 < n) :
    sigmaPowMod n d = (σ 1 (n ^ d)) % M := by
  apply sigmaPowModAux_eq (n + 1) 2 n d (by omega) hpos (by omega)
  intro q hq hqp
  exact absurd hqp.two_le (by omega)

private def divCountAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => divCountAux k n + if n % (k + 1) = 0 then 1 else 0

private def divSumAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => divSumAux k n + if n % (k + 1) = 0 then k + 1 else 0

private theorem divCountAux_eq (k n : ℕ) :
    divCountAux k n = ((Finset.Icc 1 k).filter (· ∣ n)).card := by
  induction k with
  | zero => simp [divCountAux]
  | succ k ih =>
    rw [divCountAux, ih, show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext x; simp; omega]
    rw [Finset.filter_insert]
    have hnot : k + 1 ∉ (Finset.Icc 1 k).filter (· ∣ n) := by simp
    by_cases h : (k + 1) ∣ n
    · have hm : n % (k + 1) = 0 := Nat.mod_eq_zero_of_dvd h
      simp [h, hm, Finset.card_insert_of_notMem hnot]
    · have hm : n % (k + 1) ≠ 0 := fun heq => h (Nat.dvd_of_mod_eq_zero heq)
      simp [h, hm]

private theorem divSumAux_eq (k n : ℕ) :
    divSumAux k n = ∑ d ∈ (Finset.Icc 1 k).filter (· ∣ n), d := by
  induction k with
  | zero => simp [divSumAux]
  | succ k ih =>
    rw [divSumAux, ih, show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext x; simp; omega]
    rw [Finset.filter_insert]
    have hnot : k + 1 ∉ (Finset.Icc 1 k).filter (· ∣ n) := by simp
    by_cases h : (k + 1) ∣ n
    · have hm : n % (k + 1) = 0 := Nat.mod_eq_zero_of_dvd h
      simp [h, hm, Finset.sum_insert hnot, add_comm]
    · have hm : n % (k + 1) ≠ 0 := fun heq => h (Nat.dvd_of_mod_eq_zero heq)
      simp [h, hm]

private theorem divisors_eq_filter (n : ℕ) (hpos : 0 < n) :
    n.divisors = (Finset.Icc 1 n).filter (· ∣ n) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hd, _⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd hpos, Nat.le_of_dvd hpos hd⟩, hd⟩
  · rintro ⟨_, hd⟩
    exact ⟨hd, by omega⟩

private theorem divCount_eq (n : ℕ) (hpos : 0 < n) : divCountAux n n = σ 0 n := by
  rw [divCountAux_eq, ← divisors_eq_filter n hpos, ArithmeticFunction.sigma_zero_apply]

private theorem divSum_eq (n : ℕ) (hpos : 0 < n) : divSumAux n n = σ 1 n := by
  rw [divSumAux_eq, ← divisors_eq_filter n hpos, ArithmeticFunction.sigma_one_apply]

private def pow2Mod : ℕ → ℕ
  | 0 => 1
  | k + 1 => (2 * pow2Mod k) % M

private theorem pow2Mod_eq (k : ℕ) : pow2Mod k = (2 ^ k) % M := by
  induction k with
  | zero => simp [pow2Mod, M]
  | succ k ih =>
    rw [pow2Mod, pow_succ', ih, Nat.mul_mod_mod]

private theorem sub1_mod (b : ℕ) : ((b + 1) % M + M - 1) % M = b % M := by
  have hlt : b % M < M := Nat.mod_lt b (by decide)
  rw [Nat.add_mod]
  have h1 : 1 % M = 1 := by decide
  rw [h1]
  by_cases h : b % M + 1 < M
  · rw [Nat.mod_eq_of_lt h]
    have heq : b % M + 1 + M - 1 = b % M + M := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  · have hbm : b % M + 1 = M := by omega
    rw [hbm, Nat.mod_self]
    have heq : 0 + M - 1 = M - 1 := by omega
    rw [heq, Nat.mod_eq_of_lt (by decide : M - 1 < M)]
    omega

private def okMse (n : ℕ) : Bool :=
  let d := divCountAux n n
  let s := divSumAux n n
  let lhs := sigmaPowMod s d
  let c := (pow2Mod (d + 1) + M - 1) % M
  let rhs := (c * sigmaPowMod n d) % M
  lhs != rhs

private def checkRange : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi => lo >= hi
  | d + 1, lo, hi =>
    if lo >= hi then true
    else if lo + 1 = hi then okMse lo
    else
      let mid := (lo + hi) / 2
      checkRange d lo mid && checkRange d mid hi

private theorem checkRange_spec :
    ∀ d lo hi, checkRange d lo hi = true → ∀ n, lo ≤ n → n < hi → okMse n = true := by
  intro d
  induction d with
  | zero =>
    intro lo hi h n hlo hhi
    simp [checkRange] at h
    omega
  | succ d ih =>
    intro lo hi h n hlo hhi
    unfold checkRange at h
    split_ifs at h with h1 h2
    · omega
    · have hn : n = lo := by omega
      subst hn
      exact h
    · simp only [Bool.and_eq_true] at h
      by_cases hlt : n < (lo + hi) / 2
      · exact ih lo ((lo + hi) / 2) h.1 n hlo hlt
      · exact ih ((lo + hi) / 2) hi h.2 n (by omega) hhi

private theorem check_1_76 : checkRange 8 1 76 = true := by decide +kernel
private theorem check_76_151 : checkRange 8 76 151 = true := by decide +kernel
private theorem check_151_226 : checkRange 8 151 226 = true := by decide +kernel
private theorem check_226_301 : checkRange 8 226 301 = true := by decide +kernel

private theorem ok_all (n : ℕ) (hpos : 0 < n) (hle : n ≤ 300) : okMse n = true := by
  by_cases h1 : n < 76
  · exact checkRange_spec 8 1 76 check_1_76 n hpos h1
  · by_cases h2 : n < 151
    · exact checkRange_spec 8 76 151 check_76_151 n (by omega) h2
    · by_cases h3 : n < 226
      · exact checkRange_spec 8 151 226 check_151_226 n (by omega) h3
      · exact checkRange_spec 8 226 301 check_226_301 n (by omega) (by omega)

theorem OMA.solution : OMA.R_mse_1402023_R1_H2_R1.H1 := by
  intro n p hle hpos _hp _hpn _hps heq
  exfalso
  have hok := ok_all n hpos hle
  unfold okMse at hok
  simp only [bne_iff_ne, ne_eq] at hok
  apply hok
  have hd : divCountAux n n = σ 0 n := divCount_eq n hpos
  have hs : divSumAux n n = σ 1 n := divSum_eq n hpos
  have hspos : 0 < σ 1 n := by
    have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
    have hle1 : (1 : ℕ) ≤ ∑ d ∈ n.divisors, d :=
      Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) h1
    rw [ArithmeticFunction.sigma_one_apply]
    omega
  rw [hd, hs, sigmaPowMod_eq (σ 1 n) (σ 0 n) hspos, sigmaPowMod_eq n (σ 0 n) hpos,
    pow2Mod_eq (σ 0 n + 1)]
  have h2pos : 1 ≤ 2 ^ (σ 0 n + 1) := Nat.one_le_pow _ _ (by decide)
  have h2eq : 2 ^ (σ 0 n + 1) = (2 ^ (σ 0 n + 1) - 1) + 1 := by omega
  rw [h2eq, sub1_mod, ← Nat.mul_mod, ← heq]
