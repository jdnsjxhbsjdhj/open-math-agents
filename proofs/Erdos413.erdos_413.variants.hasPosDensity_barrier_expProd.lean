import FormalConjectures.ErdosProblems.«413»
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace OMA.E413
open Finset Filter Finsupp
open scoped Topology Classical

private def bv (d : ℕ) : Prop := d ≠ 0 ∧ ∀ p, d.factorization p ≠ 1

private lemma bv_mul {a b : ℕ} (h : a.Coprime b) (ha : a ≠ 0) (hb : b ≠ 0) : bv (a * b) ↔ bv a ∧ bv b := by
  unfold bv
  rw [and_iff_right ha, and_iff_right hb, and_iff_right (mul_ne_zero ha hb), Nat.factorization_mul_of_coprime h]
  simp only [Finsupp.add_apply]
  have hz (p : ℕ) : a.factorization p = 0 ∨ b.factorization p = 0 := by
    by_contra! hh
    exact Finset.disjoint_left.1 h.disjoint_primeFactors (by simpa [← Nat.support_factorization] using hh.1)
      (by simpa [← Nat.support_factorization] using hh.2)
  refine ⟨fun hh => ⟨fun p hp => (hz p).elim (by omega) fun hzb => hh p (by omega),
    fun p hp => (hz p).elim (fun hza => hh p (by omega)) (by omega)⟩,
    fun ⟨h₁, h₂⟩ p => (hz p).elim (fun hza => by simpa [hza] using h₂ p) fun hzb => by simpa [hzb] using h₁ p⟩

private lemma bv_pp {p k : ℕ} (hp : p.Prime) : bv (p ^ k) ↔ k ≠ 1 := by
  unfold bv; rw [and_iff_right (pow_ne_zero k hp.ne_zero), hp.factorization_pow]
  exact ⟨fun h => by simpa using h p, fun hk q => if h : p = q then h ▸ by simpa using hk else by simp [h]⟩

private lemma expProd_eq (m : ℕ) (hm : m ≠ 0) : Erdos413.expProd m = (m.divisors.filter bv).card := by
  let an : ArithmeticFunction ℕ := ⟨fun d => if bv d then 1 else 0, by simp [bv]⟩
  have han : an.IsMultiplicative := ⟨by simp [an, bv], fun {a b} hab => by
    by_cases ha : a = 0; · simp [ha]
    by_cases hb : b = 0; · simp [hb]
    change (if bv (a * b) then 1 else 0) = (if bv a then 1 else 0) * (if bv b then 1 else 0)
    rw [bv_mul hab ha hb]; by_cases A : bv a <;> by_cases B : bv b <;> simp [A, B]⟩
  let f : ArithmeticFunction ℕ := ArithmeticFunction.zeta * an
  have hf := ArithmeticFunction.isMultiplicative_zeta.mul han
  have hcard : f m = (m.divisors.filter bv).card := by
    rw [ArithmeticFunction.zeta_mul_apply, card_filter]; exact sum_congr rfl fun _ _ => rfl
  rw [← hcard, Nat.multiplicative_factorization f (fun _ _ h => hf.map_mul_of_coprime h) hf.map_one hm, Erdos413.expProd, Finsupp.prod, Finsupp.prod]
  refine prod_congr rfl fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors (by simpa using hp)
  have hk : 0 < m.factorization p := Nat.pos_of_ne_zero (mem_support_iff.1 hp)
  symm; rw [ArithmeticFunction.zeta_mul_apply, Nat.sum_divisors_prime_pow hpr]
  change ∑ i ∈ range (m.factorization p + 1), (if bv (p ^ i) then 1 else 0) = m.factorization p
  simp only [bv_pp hpr]
  generalize m.factorization p = k at hk ⊢
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k; decide
    · rw [sum_range_succ, ih (by omega)]; simp [h]

private noncomputable abbrev bd (d : ℕ) : ℝ := Set.indicator {d | bv d} (fun d : ℕ => 1 / (d : ℝ)) d

private lemma bv_sum : Summable bd ∧ (∑' d, bd d) ≤ 3993 / 2000 := by
  let bx (q n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ q
  have hbx (q n : ℕ) : 0 ≤ bx q n := by positivity
  have hs (q : ℕ) (hq : 1 < q) : Summable (bx q) := by
    simpa [bx, Nat.cast_add] using (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ q) 1).2 (Real.summable_one_div_nat_pow.2 hq)
  have tele {f g : ℕ → ℝ} (hf : Summable f) (hg : ∀ n, 0 ≤ g n) (h : ∀ n, f n ≤ g n - g (n + 1)) : (∑' n, f n) ≤ g 0 := by
    refine le_of_tendsto' hf.hasSum.tendsto_sum_nat fun n => ?_
    have hp (k : ℕ) : (∑ i ∈ range k, f i) ≤ g 0 - g k := by
      induction k with | zero => simp | succ k ih => rw [sum_range_succ]; linarith [h k]
    linarith [hp n, hg n]
  have h2 := hs 2 (by decide); have h3 := hs 3 (by decide)
  have ham : (∑' n, bx 2 n) ≤ 33 / 20 := by
    rw [← h2.sum_add_tsum_nat_add 10]
    have ht := tele ((summable_nat_add_iff 10).2 h2) (g := fun n : ℕ => 1 / ((n : ℝ) + 10)) (fun _ => by positivity) fun n => by
      have hx : 0 < (n : ℝ) + 10 := by positivity
      have : 1 / ((n : ℝ) + 10 + 1) ^ 2 ≤ 1 / ((n : ℝ) + 10) - 1 / ((n : ℝ) + 10 + 1) := calc
        _ ≤ 1 / (((n : ℝ) + 10) * ((n : ℝ) + 10 + 1)) := by gcongr; nlinarith
        _ = _ := by field_simp; ring
      simpa [bx, Nat.cast_add, add_assoc, add_left_comm, add_comm] using this
    have hb : (∑ i ∈ range 10, bx 2 i) + 1 / 10 ≤ (33 / 20 : ℝ) := by norm_num [sum_range_succ, bx]
    simp only [Nat.cast_zero, zero_add] at ht; linarith
  have hax : (∑' n, bx 3 n) ≤ 121 / 100 := by
    rw [← h3.sum_add_tsum_nat_add 4]
    have ht := tele ((summable_nat_add_iff 4).2 h3) (g := fun n : ℕ => (1 / 2) / ((n : ℝ) + 4) ^ 2) (fun _ => by positivity) fun n => by
      have hx : 0 < (n : ℝ) + 4 := by positivity
      have : 1 / ((n : ℝ) + 4 + 1) ^ 3 ≤ (1 / 2) / ((n : ℝ) + 4) ^ 2 - (1 / 2) / ((n : ℝ) + 4 + 1) ^ 2 := by
        rw [show (1 / 2) / ((n : ℝ) + 4) ^ 2 - (1 / 2) / ((n : ℝ) + 4 + 1) ^ 2 = (2 * ((n : ℝ) + 4) + 1) / (2 * ((n : ℝ) + 4) ^ 2 * ((n : ℝ) + 4 + 1) ^ 2) by field_simp; ring]
        exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by nlinarith only [show 0 ≤ ((n : ℝ) + 4 + 1) ^ 2 * (3 * ((n : ℝ) + 4) + 1) by positivity])
      simpa [bx, Nat.cast_add, add_assoc, add_left_comm, add_comm] using this
    have hb : (∑ i ∈ range 4, bx 3 i) + 1 / 32 ≤ (121 / 100 : ℝ) := by norm_num [sum_range_succ, bx]
    norm_num at ht; linarith
  have hrep (d : {d : ℕ // bv d}) : ∃ x : ℕ × ℕ, d.1 = (x.1 + 1) ^ 2 * (x.2 + 1) ^ 3 := by
    have hbj : ∀ n, bv n → ∃ a b, 0 < a ∧ 0 < b ∧ n = a ^ 2 * b ^ 3 := fun n hn => by
      induction n using Nat.recOnPrimeCoprime with
      | zero => exact (hn.1 rfl).elim
      | prime_pow p k hp =>
        have hk := (bv_pp hp).1 hn
        by_cases h : k % 2 = 0
        · exact ⟨p ^ (k / 2), 1, pow_pos hp.pos _, by decide, by rw [one_pow, mul_one, ← pow_mul]; congr 1; omega⟩
        · exact ⟨p ^ ((k - 3) / 2), p, pow_pos hp.pos _, hp.pos, by rw [← pow_mul, ← pow_add]; congr 1; omega⟩
      | coprime a b ha hb hab iha ihb =>
        obtain ⟨ha', hb'⟩ := (bv_mul hab (by omega) (by omega)).1 hn
        obtain ⟨x, y, hx, hy, e⟩ := iha ha'; obtain ⟨u, v, hu, hv, f⟩ := ihb hb'
        exact ⟨x * u, y * v, by positivity, by positivity, by rw [e, f]; ring⟩
    obtain ⟨a, b, ha, hb, h⟩ := hbj d.1 d.2
    exact ⟨(a - 1, b - 1), by simp [Nat.sub_add_cancel (by omega : 1 ≤ a), Nat.sub_add_cancel (by omega : 1 ≤ b), h]⟩
  let e (d : {d : ℕ // bv d}) := (hrep d).choose
  have he (d) := (hrep d).choose_spec
  have hi : Function.Injective e := fun a b hab => Subtype.ext ((he a).trans ((congrArg (fun x : ℕ × ℕ => (x.1 + 1) ^ 2 * (x.2 + 1) ^ 3) hab).trans (he b).symm))
  let t (x : ℕ × ℕ) : ℝ := bx 2 x.1 * bx 3 x.2
  have ht : Summable t := h2.mul_of_nonneg h3 (hbx 2) (hbx 3)
  have heq (d : {d : ℕ // bv d}) : t (e d) = 1 / (d.1 : ℝ) := by
    have : (d.1 : ℝ) = ((e d).1 + 1 : ℝ) ^ 2 * ((e d).2 + 1 : ℝ) ^ 3 := by exact_mod_cast he d
    rw [this]; simp [t, bx, mul_comm]
  have hsub : Summable (fun d : {d : ℕ // bv d} => 1 / (d.1 : ℝ)) := (ht.comp_injective hi).congr heq
  refine ⟨summable_subtype_iff_indicator.1 hsub, ?_⟩
  rw [← _root_.tsum_subtype]
  calc _ ≤ ∑' x, t x := hsub.tsum_le_tsum_of_inj e hi (fun _ _ => mul_nonneg (hbx 2 _) (hbx 3 _)) (fun d => (heq d).ge) ht
    _ = (∑' n, bx 2 n) * (∑' n, bx 3 n) := (h2.tsum_mul_tsum h3 ht).symm
    _ ≤ (33 / 20 : ℝ) * (121 / 100) := mul_le_mul ham hax (tsum_nonneg (hbx 3)) (by norm_num)
    _ = 3993 / 2000 := by norm_num

private noncomputable def bf (T m : ℕ) : ℕ := ((Icc 1 T).filter fun d => bv d ∧ d ∣ m).card
private noncomputable def bw (T : ℕ) : ℝ := ∑' d, bd (d + (T + 1))
private noncomputable def bu (P : ℕ → Prop) (N : ℕ) : ℕ := ((range N).filter P).card
private def bs (f : ℕ → ℕ) (n : ℕ) : Prop := ∃ m ∈ Ico 1 n, n < m + f m
private noncomputable def bg (f : ℕ → ℕ) (n : ℕ) : ℝ := (bu (bs f) n : ℝ) / n

private lemma bd_nn (d : ℕ) : 0 ≤ bd d := by by_cases h : bv d <;> simp [bd, Set.indicator, h]

private lemma dist_bd (T n : ℕ) : dist (bg Erdos413.expProd n) (bg (bf T) n) ≤ bw T := by
  by_cases hn : n = 0
  · simp [hn, bg, bw, tsum_nonneg fun _ => bd_nn _]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  let a := (range n).filter (bs Erdos413.expProd); let b := (range n).filter (bs (bf T))
  have hab : b ⊆ a := fun k hk => by
    obtain ⟨hN, m, hm, hmn⟩ := mem_filter.1 hk
    have hm0 : m ≠ 0 := by have := mem_Ico.1 hm; omega
    have hf : bf T m ≤ Erdos413.expProd m := by
      rw [expProd_eq m hm0]; exact card_le_card fun d hd => by have h := (mem_filter.1 hd).2; exact mem_filter.2 ⟨Nat.mem_divisors.2 ⟨h.2, hm0⟩, h.1⟩
    exact mem_filter.2 ⟨hN, m, hm, by omega⟩
  have h1 : bu (bs (bf T)) n ≤ bu (bs Erdos413.expProd) n := card_le_card hab
  have hsub : a \ b ⊆ (Ico 1 n).biUnion fun m => Ico (m + bf T m) (m + Erdos413.expProd m) := fun k hk => by
    obtain ⟨ha, hb⟩ := mem_sdiff.1 hk; obtain ⟨hN, m, hm, hmn⟩ := mem_filter.1 ha
    have hi := mem_Ico.1 hm; have hN' := mem_range.1 hN
    have hn' : m + bf T m ≤ k := by by_contra! hh; exact hb (mem_filter.2 ⟨hN, m, hm, hh⟩)
    exact mem_biUnion.2 ⟨m, mem_Ico.2 ⟨hi.1, hi.2.trans hN'⟩, mem_Ico.2 ⟨hn', hmn⟩⟩
  have hbt : (∑ m ∈ Ico 1 n, ((Erdos413.expProd m - bf T m : ℕ) : ℝ)) ≤ (n : ℝ) * bw T := by
    have hbq (m : ℕ) (hm : m ∈ Ico 1 n) : Erdos413.expProd m - bf T m = ((Ico (T + 1) n).filter fun d => bv d ∧ d ∣ m).card := by
      have hm' := mem_Ico.1 hm; have hm0 : m ≠ 0 := by omega
      rw [expProd_eq m hm0]
      have hG : ((Icc 1 T).filter fun d => bv d ∧ d ∣ m) ⊆ m.divisors.filter bv := fun d hd =>
        let h := (mem_filter.1 hd).2; mem_filter.2 ⟨Nat.mem_divisors.2 ⟨h.2, hm0⟩, h.1⟩
      change (m.divisors.filter bv).card - ((Icc 1 T).filter fun d => bv d ∧ d ∣ m).card = _
      rw [← card_sdiff_of_subset hG]; apply congrArg Finset.card; ext d
      simp only [Finset.mem_sdiff, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ico, Finset.mem_Icc]
      by_cases hg : bv d <;> by_cases hd : d ∣ m
      · have h1 := Nat.pos_of_ne_zero hg.1; have h2 := Nat.le_of_dvd (by omega) hd; simp only [hg, hd, hm0, and_true, true_and, not_and]; omega
      · simp [hd]
      · simp [hg]
      · simp [hg]
    have hdiv (d : ℕ) (hd : 0 < d) : (((Ico 1 n).filter fun m => d ∣ m).card : ℝ) ≤ n / d := by
      have hc : ((Ico 1 n).filter fun m => d ∣ m).card ≤ n / d := by
        rw [← card_range (n / d)]
        refine card_le_card_of_injOn (fun m => m / d - 1) (fun m hm => ?_) (fun x hx y hy he => ?_)
        · obtain ⟨hr, hdvd⟩ := mem_filter.1 hm; obtain ⟨h₁, h₂⟩ := mem_Ico.1 hr
          have hq := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd; have hq' := Nat.div_le_div_right (c := d) h₂.le
          exact mem_range.2 (by dsimp only; omega)
        · obtain ⟨hx', hdx⟩ := mem_filter.1 hx; obtain ⟨hy', hdy⟩ := mem_filter.1 hy
          have := Nat.div_pos (Nat.le_of_dvd (by have := (mem_Ico.1 hx').1; omega) hdx) hd
          have := Nat.div_pos (Nat.le_of_dvd (by have := (mem_Ico.1 hy').1; omega) hdy) hd
          have hf : x / d = y / d := by change x / d - 1 = y / d - 1 at he; omega
          rw [← Nat.div_mul_cancel hdx, hf, Nat.div_mul_cancel hdy]
      exact (show _ ≤ ((n / d : ℕ) : ℝ) by exact_mod_cast hc).trans ((le_div_iff₀ (by exact_mod_cast hd)).2 (by exact_mod_cast Nat.div_mul_le_self n d))
    have hbm : (∑ d ∈ Ico (T + 1) n, bd d) ≤ bw T := by
      have hbij : (∑ d ∈ Ico (T + 1) n, bd d) = ∑ d ∈ range (n - (T + 1)), bd (d + (T + 1)) :=
        (sum_bij (fun d _ => d + (T + 1)) (fun d hd => mem_Ico.2 ⟨by omega, by have := mem_range.1 hd; omega⟩)
          (fun _ _ _ _ h => by omega) (fun d hd => ⟨d - (T + 1), mem_range.2 (by have := mem_Ico.1 hd; omega), by have := mem_Ico.1 hd; omega⟩) (by simp)).symm
      rw [hbij]; exact ((summable_nat_add_iff (T + 1)).2 bv_sum.1).sum_le_tsum _ fun _ _ => bd_nn _
    calc _ = ∑ m ∈ Ico 1 n, ∑ d ∈ Ico (T + 1) n, (if bv d ∧ d ∣ m then (1 : ℝ) else 0) :=
          sum_congr rfl fun m hm => by rw [hbq m hm, card_filter, Nat.cast_sum]; exact sum_congr rfl fun _ _ => by split_ifs <;> simp
      _ = ∑ d ∈ Ico (T + 1) n, (if bv d then (((Ico 1 n).filter fun m => d ∣ m).card : ℝ) else 0) := by
          rw [Finset.sum_comm]; refine sum_congr rfl fun d _ => ?_
          by_cases hg : bv d
          · simp only [hg, true_and, if_true, card_filter, Nat.cast_sum]; exact sum_congr rfl fun _ _ => by split_ifs <;> simp
          · simp [hg]
      _ ≤ ∑ d ∈ Ico (T + 1) n, (n : ℝ) * bd d := sum_le_sum fun d _ => by
          by_cases h : bv d
          · simpa [h, bd, Set.indicator, div_eq_mul_inv] using hdiv d (Nat.pos_of_ne_zero h.1)
          · simp [h, bd, Set.indicator]
      _ = (n : ℝ) * ∑ d ∈ Ico (T + 1) n, bd d := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hbm (by positivity)
  have h2 : ((bu (bs Erdos413.expProd) n - bu (bs (bf T)) n : ℕ) : ℝ) ≤ (n : ℝ) * bw T := by
    change ((a.card - b.card : ℕ) : ℝ) ≤ _; rw [← card_sdiff_of_subset hab]
    exact (show _ ≤ ∑ m ∈ Ico 1 n, ((Ico (m + bf T m) (m + Erdos413.expProd m)).card : ℝ) by exact_mod_cast (card_le_card hsub).trans card_biUnion_le).trans
      (by simp only [Nat.card_Ico, Nat.add_sub_add_left]; exact hbt)
  rw [Nat.cast_sub h1] at h2; unfold bg
  rw [Real.dist_eq, ← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.2 (by exact_mod_cast h1)) hn'.le)]
  exact (div_le_iff₀ hn').2 (by simpa [mul_comm] using h2)

private lemma per_lim (T : ℕ) : ∃ c : ℝ, Tendsto (bg (bf T)) atTop (𝓝 c) := by
  let P := bs (bf T); let B := T + 1; let q := T.factorial; let Q (n) := P (n + B)
  have hq : 0 < q := Nat.factorial_pos T
  have hpf : Function.Periodic (bf T) q := fun n => by
    unfold bf; congr 1; refine filter_congr fun d hd => and_congr_right fun _ => (Nat.dvd_add_iff_left ?_).symm
    exact Nat.dvd_factorial (by have := (mem_Icc.1 hd).1; omega) (mem_Icc.1 hd).2
  have hper : Function.Periodic Q q := fun i => by
    dsimp [Q, P]; rw [show i + q + B = i + B + q by omega]; apply propext
    refine ⟨fun ⟨m, hm, hbad⟩ => ?_, fun ⟨m, hm, hbad⟩ => ?_⟩
    · have hm' := mem_Ico.1 hm; have hmf : bf T m ≤ T := (card_filter_le ..).trans (by simp)
      refine ⟨m - q, mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
      have hh := hpf (m - q); rw [show m - q + q = m by omega] at hh; omega
    · have hm' := mem_Ico.1 hm; have hh := hpf m; exact ⟨m + q, mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
  have hbo (R : ℕ → Prop) (N : ℕ) : bu R N ≤ N := (card_filter_le ..).trans_eq (card_range _)
  have hbh (R : ℕ → Prop) (a b : ℕ) : bu R (a + b) = bu R a + bu (fun n => R (n + a)) b := by
    simp only [bu, card_filter]; rw [sum_range_add]; congr 1; exact sum_congr rfl fun _ _ => by rw [Nat.add_comm]
  have hbi (k : ℕ) : bu Q (k * q) = k * bu Q q := by
    induction k with
    | zero => simp [bu]
    | succ k ih => rw [Nat.succ_mul, add_comm (k * q), hbh, show (fun n => Q (n + q)) = Q from funext hper, ih, Nat.succ_mul, add_comm]
  let c : ℝ := (bu Q q : ℝ) / q
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hc₀ : 0 ≤ c := by positivity
  have hc₁ : c ≤ 1 := (div_le_one hqR).2 (by exact_mod_cast hbo Q q)
  refine ⟨c, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨L, hL⟩ := eventually_atTop.1 ((tendsto_const_div_atTop_nhds_zero_nat ((B : ℝ) + q)).eventually (gt_mem_nhds hε))
  refine ⟨max L (B + 1), fun n hn => ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let k := (n - B) / q; let r := (n - B) % q
  have hr : r < q := Nat.mod_lt _ hq
  have hk : k * q + r = n - B := by simpa [k, r, mul_comm] using Nat.div_add_mod (n - B) q
  have hspl : B + (k * q + r) = n := by omega
  have hcnt : bu P n = bu P B + k * bu Q q + bu Q r := by
    rw [← hspl, hbh P B, show (fun n => P (n + B)) = Q from rfl, hbh Q (k * q) r, hbi,
      show (fun n => Q (n + k * q)) = Q from funext (hper.nat_mul k), add_assoc]
  have hsplR : (B : ℝ) + (k * q + r : ℝ) = n := by exact_mod_cast hspl
  have hcntR : (bu P n : ℝ) = bu P B + (k : ℝ) * bu Q q + bu Q r := by exact_mod_cast hcnt
  have herr : (bu P n : ℝ) - c * n = (bu P B : ℝ) + bu Q r - (c * B + c * r) := by
    rw [hcntR, show (bu Q q : ℝ) = c * q by dsimp [c]; field_simp, ← hsplR]; ring
  have hBcnt : (bu P B : ℝ) ≤ B := by exact_mod_cast hbo P B
  have hRcnt : (bu Q r : ℝ) ≤ r := by exact_mod_cast hbo Q r
  have hr' : (r : ℝ) ≤ q := by exact_mod_cast hr.le
  have hcb : c * B ≤ B := by simpa using mul_le_mul_of_nonneg_right hc₁ (Nat.cast_nonneg B)
  have hcr : c * r ≤ r := by simpa using mul_le_mul_of_nonneg_right hc₁ (Nat.cast_nonneg r)
  have habs : |(bu P n : ℝ) - c * n| ≤ B + q := by
    rw [herr, abs_le]; constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (bu P B), Nat.cast_nonneg (α := ℝ) (bu Q r),
      mul_nonneg hc₀ (Nat.cast_nonneg (α := ℝ) B), mul_nonneg hc₀ (Nat.cast_nonneg (α := ℝ) r)]
  change dist ((bu P n : ℝ) / n) c < ε
  rw [Real.dist_eq, show (bu P n : ℝ) / n - c = ((bu P n : ℝ) - c * n) / n by field_simp, abs_div, abs_of_pos hnR]
  exact (div_le_div_of_nonneg_right habs hnR.le).trans_lt (hL n (by omega))

theorem main : type_of% @Erdos413.erdos_413.variants.hasPosDensity_barrier_expProd := by
  have hbe : Tendsto bw atTop (𝓝 0) := by
    have h0 := tendsto_const_nhds (x := ∑' d, bd d) |>.sub ((bv_sum.1.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))
    rw [sub_self] at h0; exact h0.congr fun T => by have := bv_sum.1.sum_add_tsum_nat_add (T + 1); dsimp [bw]; linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, Tendsto (bg Erdos413.expProd) atTop (𝓝 c) := cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff.2 fun ε hε => by
    have h4 : 0 < ε / 4 := by linarith
    obtain ⟨T, hT⟩ := (hbe.eventually (gt_mem_nhds h4)).exists
    obtain ⟨c, hc⟩ := per_lim T
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hc (ε / 4) h4
    refine ⟨N, fun m hm n hn => ?_⟩
    have h₁ : dist (bg Erdos413.expProd m) (bg (bf T) m) < ε / 4 := (dist_bd T m).trans_lt hT
    have h₂ : dist (bg (bf T) n) (bg Erdos413.expProd n) < ε / 4 := by rw [dist_comm]; exact (dist_bd T n).trans_lt hT
    have h₃ := hN m hm; have h₄ : dist c (bg (bf T) n) < ε / 4 := by rw [dist_comm]; exact hN n hn
    linarith [dist_triangle (bg Erdos413.expProd m) (bg (bf T) m) (bg Erdos413.expProd n),
      dist_triangle (bg (bf T) m) c (bg Erdos413.expProd n), dist_triangle c (bg (bf T) n) (bg Erdos413.expProd n)]
  have haq (n : ℕ) : bg Erdos413.expProd n ≤ 1993 / 2000 := by
    have htail : bw 1 ≤ 1993 / 2000 := by
      have he : (∑ d ∈ range 2, bd d) = 1 := by norm_num [sum_range_succ, bd, bv, Set.indicator]
      have h := bv_sum.1.sum_add_tsum_nat_add 2; change (∑ d ∈ range 2, bd d) + bw 1 = _ at h; rw [he] at h; linarith [bv_sum.2]
    have hbf1 (m) : bf 1 m = 1 := by unfold bf; rw [Icc_self, filter_true_of_mem fun d hd => by obtain rfl := mem_singleton.1 hd; exact ⟨by simp [bv], one_dvd m⟩]; simp
    have hzero : bg (bf 1) n = 0 := by
      have hh (x) : ¬ bs (bf 1) x := fun ⟨m, hm, hxm⟩ => by rw [hbf1] at hxm; have := (mem_Ico.1 hm).2; omega
      simp [bg, bu, hh]
    have h := (dist_bd 1 n).trans htail; rw [hzero, Real.dist_eq, sub_zero] at h; exact (le_abs_self _).trans h
  have hcb : c ≤ 1993 / 2000 := le_of_tendsto' hc haq
  refine ⟨1 - c, by linarith, (tendsto_const_nhds.sub hc).congr' (eventually_atTop.2 ⟨1, fun N hN => ?_⟩)⟩
  have haa (n : ℕ) : Erdos413.IsBarrier (fun m => (Erdos413.expProd m : ℝ)) n ↔ ¬ bs Erdos413.expProd n := by
    refine ⟨fun h ⟨m, hm, hlt⟩ => ?_, fun h m hmn => ?_⟩
    · have ha := h m (mem_Ico.1 hm).2; change (m : ℝ) + (Erdos413.expProd m : ℝ) ≤ n at ha
      exact (not_lt_of_ge (by exact_mod_cast ha : m + Erdos413.expProd m ≤ n)) hlt
    · change (m : ℝ) + (Erdos413.expProd m : ℝ) ≤ n
      by_cases hm : m = 0
      · subst m; rw [show Erdos413.expProd 0 = 1 by simp [Erdos413.expProd]]; exact_mod_cast (show 0 + 1 ≤ n by omega)
      · exact_mod_cast le_of_not_gt fun hlt => h ⟨m, mem_Ico.2 ⟨by omega, hmn⟩, hlt⟩
  let b := (range N).filter fun n => ¬ bs Erdos413.expProd n
  have hB : (b : Set ℕ) = {n | Erdos413.IsBarrier (fun m => (Erdos413.expProd m : ℝ)) n} ∩ Set.Iio N := by ext n; simp [b, haa, and_comm]
  have hb : b.card = N - bu (bs Erdos413.expProd) N := by
    have := card_filter_add_card_filter_not (s := range N) (p := bs Erdos413.expProd); rw [card_range] at this; unfold bu; dsimp [b]; omega
  symm; change {n | Erdos413.IsBarrier (fun m => (Erdos413.expProd m : ℝ)) n}.partialDensity Set.univ N = _
  rw [Set.partialDensity, Set.inter_univ, Set.univ_inter, ← hB, Set.ncard_coe_finset, Nat.ncard_Iio, hb,
    Nat.cast_sub (show bu (bs Erdos413.expProd) N ≤ N from (card_filter_le ..).trans_eq (card_range _)), sub_div, div_self (by exact_mod_cast (show N ≠ 0 by omega))]; rfl

end OMA.E413

theorem OMA.solution : type_of% @Erdos413.erdos_413.variants.hasPosDensity_barrier_expProd := OMA.E413.main
