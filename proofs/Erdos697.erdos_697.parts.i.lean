import FormalConjectures.ErdosProblems.«697»

-- Problem: Erdos697.erdos_697.parts.i (known)
-- Credit: @apullin
-- R. R. Hall, On some conjectures of Erdős in Astérisque. I (1992), 313–319.

open Filter Set Real
open scoped Topology

namespace Hall697

open scoped Classical

-- Count the periodic event independently so that the proof of existence is explicit.
noncomputable def hit (S : Set ℕ) (n : ℕ) : ℝ := if n ∈ S then 1 else 0

lemma hit_sum (S : Set ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range n, hit S i = ((S ∩ Iio n).ncard : ℝ) := by
  have he : S ∩ Iio n = ↑((Finset.range n).filter fun i => i ∈ S) := by
    ext i
    simp [and_comm]
  rw [he, Set.ncard_coe_finset]
  exact Finset.sum_boole (fun i => i ∈ S) _

lemma hit_bounds (S : Set ℕ) (n : ℕ) :
    0 ≤ ∑ i ∈ Finset.range n, hit S i ∧ ∑ i ∈ Finset.range n, hit S i ≤ (n : ℝ) := by
  rw [hit_sum]
  refine ⟨by positivity, Nat.cast_le.mpr ?_⟩
  exact (Set.ncard_le_ncard inter_subset_right (finite_Iio n)).trans (Nat.ncard_Iio n).le

lemma periodic_density (S : Set ℕ) {p : ℕ} (hp : 0 < p)
    (h : ∀ n, p + n ∈ S ↔ n ∈ S) :
    S.HasDensity ((∑ i ∈ Finset.range p, hit S (i + 1)) / (p : ℝ)) := by
  let A (n : ℕ) := ∑ i ∈ Finset.range n, hit S i
  have shift : ∀ n, hit S (p + n) = hit S n := fun n => by simp [hit, h]
  have he : ∑ i ∈ Finset.range p, hit S (i + 1) = A p := by
    have e := (Finset.sum_range_succ' (hit S) p).symm.trans (Finset.sum_range_succ (hit S) p)
    exact add_right_cancel (e.trans (by simp [A, show hit S p = hit S 0 by simpa using shift 0]))
  rw [he]
  let c := A p / (p : ℝ)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hc : 0 ≤ c := div_nonneg (hit_bounds S p).1 hp'.le
  have hc' : c ≤ 1 := (div_le_one hp').mpr (hit_bounds S p).2
  have err (n : ℕ) : |A n - n * c| ≤ (p : ℝ) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < p
      · have hh : 0 ≤ A n ∧ A n ≤ (n : ℝ) := hit_bounds S n
        have hnp : (n : ℝ) < p := by exact_mod_cast hn
        rw [abs_le]
        constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) n]
      · have e : n = p + (n - p) := by omega
        have step : A n = A p + A (n-p) := by
          unfold A
          conv_lhs => rw [e, Finset.sum_range_add]
          simp_rw [shift]
        have pc : (p : ℝ) * c = A p := mul_div_cancel₀ _ hp'.ne'
        rw [step, show A p + A (n-p) - (n : ℝ) * c =
          A (n-p) - ((n : ℝ) - p) * c by linarith]
        simpa [Nat.cast_sub (by omega : p ≤ n)] using ih (n-p) (by omega)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _
    (tendsto_const_div_atTop_nhds_zero_nat (p : ℝ))
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [partialDensity, inter_univ, univ_inter, Nat.ncard_Iio, ← hit_sum, Real.dist_eq]
  change |A n / (n : ℝ) - c| ≤ _
  rw [div_sub' (by positivity : (n : ℝ) ≠ 0), abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  exact div_le_div_of_nonneg_right (err n) (by positivity)

def covered (m : ℕ) (α : ℝ) : Set ℕ :=
  {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n}

lemma period (m : ℕ) (α : ℝ) (n : ℕ) :
    (⌊exp ((m : ℝ) ^ α)⌋₊).factorial + n ∈ covered m α ↔ n ∈ covered m α := by
  have aux {d : ℕ} (hd : (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α))) :
      d ∣ (⌊exp ((m : ℝ) ^ α)⌋₊).factorial :=
    Nat.dvd_factorial (by exact_mod_cast (zero_lt_one.trans hd.1)) (Nat.le_floor hd.2.le)
  constructor
  · rintro ⟨d, hm, hd, h⟩
    exact ⟨d, hm, hd, (Nat.dvd_add_iff_right (aux hd)).mpr h⟩
  · rintro ⟨d, hm, hd, h⟩
    exact ⟨d, hm, hd, (Nat.dvd_add_iff_right (aux hd)).mp h⟩

theorem density_exists (m : ℕ) (α : ℝ) : ∃ c, (covered m α).HasDensity c :=
  ⟨_, periodic_density _ (Nat.factorial_pos _) (period m α)⟩

noncomputable def density (m : ℕ) (α : ℝ) : ℝ := (density_exists m α).choose

lemma union_bound {S : Set ℕ} {p : ℕ} (hp : 0 < p)
    (h : ∀ n, p + n ∈ S ↔ n ∈ S) {c : ℝ} (hc : S.HasDensity c)
    (I : Finset ℕ) (d : ℕ → ℕ) (cover : ∀ n ∈ S, ∃ k ∈ I, d k ∣ n) :
    c ≤ ∑ k ∈ I, (d k : ℝ)⁻¹ := by
  have eq := tendsto_nhds_unique hc (periodic_density S hp h)
  rw [eq, div_le_iff₀ (by positivity : (0 : ℝ) < p), Finset.sum_mul]
  calc
    _ ≤ ∑ i ∈ Finset.range p, ∑ k ∈ I, if d k ∣ i + 1 then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold hit
      split_ifs with hi
      · obtain ⟨k,hk,hd⟩ := cover _ hi
        simpa [hd] using (Finset.single_le_sum
          (f := fun j => if d j ∣ i + 1 then (1 : ℝ) else 0)
          (fun j _ => by split <;> norm_num) hk)
      · exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Finset.sum_boole, Nat.card_multiples, mul_comm, ← div_eq_mul_inv]
      exact Nat.cast_div_le

lemma index_cover {m : ℕ} (hm : 0 < m) (α : ℝ) (n : ℕ) (hn : n ∈ covered m α) :
    ∃ k ∈ Finset.Icc 1 ⌊exp ((m : ℝ) ^ α)⌋₊, m * k + 1 ∣ n := by
  obtain ⟨d,he,hd,h⟩ := hn
  have hd' : 1 < d := by exact_mod_cast hd.1
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hd'.le).mp he.symm
  have hk0 : 1 ≤ k := by
    by_contra! hk0
    have : k = 0 := by omega
    simp [this] at hk
    omega
  have hkd : k ≤ d := by
    have := Nat.le_mul_of_pos_left k hm
    omega
  exact ⟨k, Finset.mem_Icc.mpr ⟨hk0, hkd.trans (Nat.le_floor hd.2.le)⟩, by rwa [← hk, Nat.sub_add_cancel hd'.le]⟩

theorem density_lt (m : ℕ) (α : ℝ) (hm : 0 < m) :
    density m α < ((m : ℝ) ^ α + 1) / m := by
  let x := exp ((m : ℝ) ^ α)
  have hx : 1 ≤ x := Real.one_le_exp_iff.mpr (by positivity)
  let I := Finset.Icc 1 ⌊x⌋₊
  have hI : I.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by simpa using hx)⟩⟩
  calc
    density m α ≤ ∑ k ∈ I, (↑(m * k + 1) : ℝ)⁻¹ :=
      union_bound (Nat.factorial_pos _) (period m α) (density_exists m α).choose_spec
        I (fun k => m * k + 1) (index_cover hm α)
    _ < ∑ k ∈ I, (k : ℝ)⁻¹ / m := by
      apply Finset.sum_lt_sum_of_nonempty hI
      intro k hk
      have hk' : 0 < k := (Finset.mem_Icc.mp hk).1
      push_cast
      rw [div_eq_mul_inv, ← mul_inv, mul_comm (k : ℝ)]
      exact (inv_strictAnti₀ (by positivity) (by linarith))
    _ = (harmonic ⌊x⌋₊ : ℝ) / m := by
      rw [← Finset.sum_div, harmonic_eq_sum_Icc]
      push_cast
      rfl
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      simpa [x, add_comm] using harmonic_floor_le_one_add_log x hx

theorem limit_lt_one {α : ℝ} (hα : α < 1) :
    Tendsto (density · α) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hα)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht : Tendsto (fun m : ℕ => ((m : ℝ) ^ α + 1) / m) atTop (𝓝 0) := by
    have ht' := h.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at ht'
    refine ht'.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    simp only [Function.comp_apply, neg_sub, Real.rpow_sub_one (by positivity : (m : ℝ) ≠ 0), add_div]
  exact squeeze_zero' (Eventually.of_forall fun m => (density_exists m α).choose_spec.nonneg)
    ((eventually_gt_atTop 0).mono fun m hm => (density_lt m α hm).le) ht

noncomputable def avg (P : ℕ) (f : ℕ → ℝ) := (∑ n ∈ Finset.range P, f n) / P

lemma avg_repeat {P : ℕ} (f : ℕ → ℝ) (h : ∀ n, f (P+n) = f n) (k : ℕ) (hk : 0 < k) :
    avg (k*P) f = avg P f := by
  have aux (l : ℕ) : ∑ n ∈ Finset.range (l*P), f n = (l : ℝ) * ∑ n ∈ Finset.range P, f n := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.succ_mul, Nat.add_comm, Finset.sum_range_add, Nat.cast_succ, add_mul, one_mul]
      simp_rw [h, ih, add_comm]
  unfold avg
  rw [aux, Nat.cast_mul, mul_div_mul_left _ _ (by positivity : (k : ℝ) ≠ 0)]

lemma avg_remove {p P : ℕ} (hp : 0 < p) (hd : p ∣ P)
    (f : ℕ → ℝ) (h : ∀ n, f (P + n) = f n) (hP : 0 < P) :
    avg (P*P) (fun n => if p ∣ n then f (n/p) else 0) = avg P f / p := by
  obtain ⟨k,hk⟩ := hd
  have hk0 : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hP : 0 < p*k)
  have he : P*P = p*(k*P) := by rw [← mul_assoc, ← hk]
  have hs : (∑ n ∈ Finset.range (P*P), if p ∣ n then f (n/p) else 0) =
      ∑ i ∈ Finset.range (k*P), f i := by
    rw [← Finset.sum_filter]
    apply Finset.sum_bij' (fun n _ => n / p) (fun i _ => p*i)
    · intro n hn
      rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hp, mul_comm, ← he]
      exact Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_range, he]
      exact ⟨Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hi) hp, dvd_mul_right _ _⟩
    · exact fun n hn => Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
    · exact fun i _ => Nat.mul_div_cancel_left _ hp
    · exact fun _ _ => rfl
  rw [← avg_repeat f h k hk0]
  unfold avg
  rw [hs, he, Nat.cast_mul, mul_comm (p : ℝ), div_mul_eq_div_div]

def factors (n : ℕ) := ∑ p ∈ n.primeFactors, n.factorization p

lemma factors_mono {d n : ℕ} (hd : d ∣ n) (hn : n ≠ 0) : factors d ≤ factors n := by
  have h := (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hn hd) hn).mpr hd
  exact (Finset.sum_le_sum (s := d.primeFactors) fun i _ => h i).trans
    (Finset.sum_le_sum_of_subset (Nat.primeFactors_mono hd hn))

lemma tau_le {n : ℕ} (hn : n ≠ 0) : n.divisors.card ≤ 2 ^ factors n := by
  rw [Nat.card_divisors hn, factors, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.lt_two_pow_self)

lemma smooth_bound {d Y : ℕ} (hd : d ≠ 0) (hy : ∀ p ∈ d.primeFactors, p ≤ Y) :
    d ≤ Y ^ factors d := by
  unfold factors
  rw [← Finset.prod_pow_eq_pow_sum]
  exact (Nat.prod_primeFactors_pow_factorization hd).trans_le
    (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p h => Nat.pow_le_pow_left (hy p h) _)

-- Remove a large prime p from a witness. On the good set there are at most
-- 2^T choices of the remaining divisor; each forces one residue class for p.
def choices (P T k : ℕ) : Finset ℕ :=
  if factors (k.gcd P) ≤ T then (k.gcd P).divisors else ∅

lemma choices_card {P : ℕ} (hP : 0 < P) (T k : ℕ) : (choices P T k).card ≤ 2 ^ T := by
  unfold choices
  split_ifs with h
  · exact (tau_le (Nat.gcd_pos_of_pos_right k hP).ne').trans (Nat.pow_le_pow_right (by decide) h)
  · simp

noncomputable def cost (m P T p k : ℕ) : ℝ :=
  ∑ a ∈ choices P T k, if p * a ≡ 1 [MOD m] then (1 : ℝ) else 0

lemma cost_nonneg (m P T p k : ℕ) : 0 ≤ cost m P T p k :=
  Finset.sum_nonneg fun _ _ => by split <;> norm_num

lemma cost_period (m P T p k : ℕ) : cost m P T p (P+k) = cost m P T p k := by
  simp [cost, choices, Nat.add_comm P k, Nat.gcd_add_self_left]

noncomputable def charge (m P T : ℕ) (Q : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ Q, if p ∣ n then cost m P T p (n/p) else 0

lemma charge_nonneg (m P T : ℕ) (Q : Finset ℕ) (n : ℕ) : 0 ≤ charge m P T Q n := by
  exact Finset.sum_nonneg fun _ _ => by split <;> [apply cost_nonneg; exact le_rfl]

lemma avg_sum (P : ℕ) (Q : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    avg P (fun n => ∑ p ∈ Q, f p n) = ∑ p ∈ Q, avg P (f p) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]

lemma avg_le {P : ℕ} (hP : 0 < P) {f : ℕ → ℝ} {b : ℝ} (h : ∀ n, f n ≤ b) :
    avg P f ≤ b := by
  rw [avg, div_le_iff₀ (by positivity : (0 : ℝ) < P)]
  simpa [mul_comm] using Finset.sum_le_sum (s := Finset.range P) (fun n _ => h n)

lemma charge_bound {m P T : ℕ} (hP : 0 < P) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p ∣ P)
    {B : ℝ} (hB : 0 ≤ B)
    (hres : ∀ a : ℕ, (∑ p ∈ Q, if p * a ≡ 1 [MOD m] then (p : ℝ)⁻¹ else 0) ≤ B) :
    avg (P*P) (charge m P T Q) ≤ 2 ^ T * B := by
  unfold charge
  rw [avg_sum]
  have h (p : ℕ) (hp : p ∈ Q) :
      avg (P*P) (fun n => if p ∣ n then cost m P T p (n/p) else 0) =
        avg P (fun n => cost m P T p n / p) := by
    rw [avg_remove (Nat.pos_of_dvd_of_pos (hQ p hp) hP) (hQ p hp) _ (cost_period m P T p) hP]
    unfold avg
    rw [← Finset.sum_div, div_right_comm]
  rw [Finset.sum_congr rfl h, ← avg_sum P Q (fun p n => cost m P T p n / p)]
  apply avg_le hP
  intro n
  unfold cost
  simp_rw [Finset.sum_div]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _a ∈ choices P T n, B := by
      refine Finset.sum_le_sum fun a _ => ?_
      simpa [ite_div] using hres a
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast choices_card hP T n) hB

lemma charge_ge_one {m P T n d p : ℕ} (hP : 0 < P) (Q : Finset ℕ)
    (hn : factors (n.gcd P) ≤ T) (hd : d ∣ n) (hdP : d ∣ P)
    (he : d ≡ 1 [MOD m]) (hp : p ∈ Q) (hpd : p ∣ d) :
    1 ≤ charge m P T Q n := by
  have hpn := hpd.trans hd
  have hf := (factors_mono (Nat.gcd_dvd_gcd_of_dvd_left P (Nat.div_dvd_of_dvd hpn))
    (Nat.gcd_pos_of_pos_right n hP).ne').trans hn
  have ha : d/p ∈ choices P T (n/p) := by
    rw [choices, if_pos hf, Nat.mem_divisors]
    exact ⟨Nat.dvd_gcd (Nat.dvd_div_of_mul_dvd (by rwa [Nat.mul_div_cancel' hpd]))
      ((Nat.div_dvd_of_dvd hpd).trans hdP), (Nat.gcd_pos_of_pos_right _ hP).ne'⟩
  unfold charge
  refine le_trans ?_ (Finset.single_le_sum (f := fun q =>
    if q ∣ n then cost m P T q (n/q) else 0)
    (fun _ _ => by split <;> [apply cost_nonneg; exact le_rfl]) hp)
  rw [if_pos hpn, cost]
  refine le_trans ?_ (Finset.single_le_sum (f := fun a =>
    if p * a ≡ 1 [MOD m] then (1 : ℝ) else 0) (fun _ _ => by split <;> norm_num) ha)
  rw [Nat.mul_div_cancel' hpd, if_pos he]

lemma avg_density {S : Set ℕ} {P : ℕ} (hP : 0 < P) (h : ∀ n, P+n ∈ S ↔ n ∈ S) :
    S.HasDensity (avg P (hit S)) := by
  have he := (Finset.sum_range_succ' (hit S) P).symm.trans (Finset.sum_range_succ (hit S) P)
  have h0 : hit S P = hit S 0 := by simp [hit, show P ∈ S ↔ 0 ∈ S by simpa using h 0]
  rw [h0] at he
  rw [avg, ← add_right_cancel he]
  exact periodic_density S hP h

def short (m P R : ℕ) := {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ 1 < d ∧ d ≤ R ∧ d ∣ P ∧ d ∣ n}

lemma short_bound {m P R : ℕ} (hm : 0 < m) (hP : 0 < P) (hR : 0 < R) :
    avg P (hit (short m P R)) ≤ (1 + log (R : ℝ)) / m := by
  have per (n : ℕ) : P+n ∈ short m P R ↔ n ∈ short m P R := by
    constructor
    · rintro ⟨d,he,hd,hl,hp,h⟩
      exact ⟨d,he,hd,hl,hp,(Nat.dvd_add_iff_right hp).mpr h⟩
    · rintro ⟨d,he,hd,hl,hp,h⟩
      exact ⟨d,he,hd,hl,hp,(Nat.dvd_add_iff_right hp).mp h⟩
  let I := Finset.Icc 1 R
  have hc (n : ℕ) (hn : n ∈ short m P R) : ∃ k ∈ I, m*k+1 ∣ n := by
    obtain ⟨d,he,hd,hl,_,h⟩ := hn
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hd.le).mp he.symm
    have hk0 : 1 ≤ k := by
      by_contra! hk0
      rw [show k = 0 by omega, mul_zero] at hk
      omega
    have := Nat.le_mul_of_pos_left k hm
    exact ⟨k, Finset.mem_Icc.mpr ⟨hk0, by omega⟩, by rwa [← hk, Nat.sub_add_cancel hd.le]⟩
  refine (union_bound hP per (avg_density hP per) I (fun k => m*k+1) hc).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right (harmonic_le_one_add_log R) (Nat.cast_nonneg m))
  rw [harmonic_eq_sum_Icc]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' : 0 < k := (Finset.mem_Icc.mp hk).1
  rw [div_eq_mul_inv, ← mul_inv, mul_comm (k : ℝ)]
  exact (inv_strictAnti₀ (by positivity) (by linarith)).le

lemma avg_mono {P : ℕ} {f g : ℕ → ℝ} (h : ∀ n, f n ≤ g n) : avg P f ≤ avg P g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ => h n) (Nat.cast_nonneg P)

lemma avg_add (P : ℕ) (f g : ℕ → ℝ) :
    avg P (fun n => f n + g n) = avg P f + avg P g := by
  simp [avg, Finset.sum_add_distrib, add_div]

def tailSet (P T : ℕ) : Set ℕ := {n | T < factors (n.gcd P)}

-- Split into short divisors, an exceptional set with many factors, and a large prime.
theorem hall_bound {m Y T : ℕ} {α B : ℝ} (hm : 0 < m) (hY : 0 < Y)
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p ∣ ⌊exp ((m : ℝ)^α)⌋₊.factorial)
    (hbig : ∀ p : ℕ, p.Prime → Y < p → p ≤ ⌊exp ((m : ℝ)^α)⌋₊ → p ∈ Q)
    (hB : 0 ≤ B)
    (hres : ∀ a : ℕ, (∑ p ∈ Q, if p * a ≡ 1 [MOD m] then (p : ℝ)⁻¹ else 0) ≤ B) :
    density m α ≤ (1 + log ((Y^T : ℕ) : ℝ)) / m +
      avg (⌊exp ((m : ℝ)^α)⌋₊.factorial) (hit (tailSet ⌊exp ((m : ℝ)^α)⌋₊.factorial T)) +
      2 ^ T * B := by
  let P := ⌊exp ((m : ℝ)^α)⌋₊.factorial
  have hP : 0 < P := Nat.factorial_pos _
  have per : ∀ n, P+n ∈ covered m α ↔ n ∈ covered m α := period m α
  have hden : density m α = avg (P*P) (hit (covered m α)) := by
    rw [avg_repeat _ (P := P) _ P hP]
    · exact tendsto_nhds_unique (density_exists m α).choose_spec (avg_density hP per)
    · intro n
      simp [hit, per]
  let s := hit (short m (P*P) (Y^T))
  let t := hit (tailSet P T)
  have hs : avg (P*P) s ≤ (1 + log ((Y^T : ℕ) : ℝ)) / m :=
    short_bound hm (by positivity) (by positivity)
  have ht : avg (P*P) t = avg P t := by
    apply avg_repeat _ _ _ hP
    intro n
    simp [t, hit, tailSet, Nat.add_comm P n, Nat.gcd_add_self_left]
  rw [hden]
  refine le_trans (b := avg (P*P) (fun n => s n + t n + charge m P T Q n)) ?_ ?_
  · apply avg_mono
    intro n
    have hs0 : 0 ≤ s n := by unfold s hit; split <;> norm_num
    have ht0 : 0 ≤ t n := by unfold t hit; split <;> norm_num
    have hc0 := charge_nonneg m P T Q n
    unfold hit
    split_ifs with hn
    · obtain ⟨d,he,hd,hdn⟩ := hn
      have h1 : 1 < d := by exact_mod_cast hd.1
      have h2 := Nat.le_floor hd.2.le
      have hdp : d ∣ P := Nat.dvd_factorial (by omega) h2
      by_cases hn' : T < factors (n.gcd P)
      · have : t n = 1 := if_pos hn'
        linarith
      have hfd := (factors_mono (Nat.dvd_gcd hdn hdp)
        (Nat.gcd_pos_of_pos_right n hP).ne').trans (le_of_not_gt hn')
      by_cases hy : ∀ p ∈ d.primeFactors, p ≤ Y
      · have hsmall := (smooth_bound (by omega : d ≠ 0) hy).trans (Nat.pow_le_pow_right hY hfd)
        have hsn : n ∈ short m (P*P) (Y^T) :=
          ⟨d,he,h1,hsmall,dvd_mul_of_dvd_left hdp _,hdn⟩
        have : s n = 1 := if_pos hsn
        linarith
      push Not at hy
      obtain ⟨p,hp,hyp⟩ := hy
      obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
      have hpq := hbig p hpr hyp ((Nat.le_of_dvd (by omega) hpd).trans h2)
      have := charge_ge_one hP Q (le_of_not_gt hn') hdn hdp he hpq hpd
      linarith
    · linarith
  · rw [avg_add, avg_add, ht]
    exact add_le_add (add_le_add hs le_rfl) (charge_bound hP Q hQ hB hres)

lemma avg_const {P : ℕ} (hP : 0 < P) (b : ℝ) : avg P (fun _ => b) = b := by
  simp [avg, mul_div_cancel_left₀ _ (by positivity : (P : ℝ) ≠ 0)]

lemma avg_sub (P : ℕ) (f g : ℕ → ℝ) :
    avg P (fun n => f n - g n) = avg P f - avg P g := by
  simp [avg, Finset.sum_sub_distrib, sub_div]

lemma avg_scale (P : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    avg P (fun n => c * f n) = c * avg P f := by
  rw [avg, ← Finset.mul_sum, avg, mul_div_assoc]

noncomputable def ind (p n : ℕ) : ℝ := if p ∣ n then 1 else 0

lemma avg_ind {P p : ℕ} (hP : 0 < P) (hp : p ∣ P) : avg P (ind p) = (p : ℝ)⁻¹ := by
  have h := avg_remove (Nat.pos_of_dvd_of_pos hp hP) hp (fun _ => 1) (fun _ => rfl) hP
  change avg (P*P) (ind p) = _ at h
  rw [avg_repeat _ _ P hP, avg_const hP, one_div] at h
  · exact h
  · intro n
    simp [ind, ← Nat.dvd_add_iff_right hp]

noncomputable def fluct (p n : ℕ) := ind p n - (p : ℝ)⁻¹

lemma avg_pair {P p q : ℕ} (hP : 0 < P) (hp : p ∈ P.primeFactors) (hq : q ∈ P.primeFactors) :
    avg P (fun n => fluct p n * fluct q n) ≤ if p = q then (p : ℝ)⁻¹ else 0 := by
  have pp := Nat.dvd_of_mem_primeFactors hp
  have qq := Nat.dvd_of_mem_primeFactors hq
  have he : (fun n => fluct p n * fluct q n) =
      fun n => ind p n * ind q n - (q : ℝ)⁻¹ * ind p n -
        (p : ℝ)⁻¹ * ind q n + (p : ℝ)⁻¹ * (q : ℝ)⁻¹ := by
    ext n
    unfold fluct
    ring
  rw [he, avg_add, avg_sub, avg_sub, avg_scale, avg_scale, avg_const hP,
    avg_ind hP pp, avg_ind hP qq]
  split_ifs with heq
  · subst q
    have e : (fun n => ind p n * ind p n) = ind p := by
      ext n
      simp [ind]
    rw [e, avg_ind hP pp]
    nlinarith [sq_nonneg (p : ℝ)⁻¹]
  · have hc := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr heq
    have e : (fun n => ind p n * ind q n) = ind (p*q) := by
      ext n
      have hh : p*q ∣ n ↔ p ∣ n ∧ q ∣ n :=
        ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
         fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      by_cases h : p ∣ n <;> simp [ind, hh, h]
    rw [e, avg_ind hP (hc.mul_dvd_of_dvd_of_dvd pp qq), Nat.cast_mul, mul_inv]
    exact le_of_eq (by ring)

noncomputable def distinct (P n : ℕ) := ∑ p ∈ P.primeFactors, ind p n
noncomputable def mass (P : ℕ) := ∑ p ∈ P.primeFactors, (p : ℝ)⁻¹

-- Distinct primes have uncorrelated divisibility indicators on the full period.
lemma variance {P : ℕ} (hP : 0 < P) :
    avg P (fun n => (distinct P n - mass P)^2) ≤ mass P := by
  have he (n : ℕ) : (distinct P n - mass P)^2 =
      ∑ p ∈ P.primeFactors, ∑ q ∈ P.primeFactors, fluct p n * fluct q n := by
    unfold distinct mass fluct
    rw [← Finset.sum_sub_distrib, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  simp_rw [he]
  rw [avg_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [avg_sum]
  simpa [hp] using Finset.sum_le_sum (s := P.primeFactors) (fun q hq => avg_pair hP hp hq)

lemma val_sum {P p : ℕ} (hP : 0 < P) (hp : p ∈ P.primeFactors) (n : ℕ) :
    ((n.gcd P).factorization p : ℝ) =
      ∑ i ∈ Finset.range (P.factorization p), ind (p^(i+1)) n := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have hne := (Nat.gcd_pos_of_pos_right n hP).ne'
  have hle := (Nat.factorization_le_iff_dvd hne hP.ne').mpr (Nat.gcd_dvd_right n P) p
  have e : ((Finset.range (P.factorization p)).filter fun i => p^(i+1) ∣ n) =
      Finset.range ((n.gcd P).factorization p) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi,hd⟩
      exact (pp.pow_dvd_iff_le_factorization hne).mp
        (Nat.dvd_gcd hd ((pp.pow_dvd_iff_le_factorization hP.ne').mpr hi))
    · intro hi
      exact ⟨hi.trans_le hle, ((pp.pow_dvd_iff_le_factorization hne).mpr hi).trans
        (Nat.gcd_dvd_left n P)⟩
  unfold ind
  rw [Finset.sum_boole, e, Finset.card_range]

lemma val_mean {P p : ℕ} (hP : 0 < P) (hp : p ∈ P.primeFactors) :
    avg P (fun n => ((n.gcd P).factorization p : ℝ)) ≤ ((p : ℝ)-1)⁻¹ := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast pp.one_lt
  simp_rw [val_sum hP hp]
  rw [avg_sum]
  have h (i : ℕ) (hi : i ∈ Finset.range (P.factorization p)) :
      avg P (ind (p^(i+1))) = ((p : ℝ)^(i+1))⁻¹ := by
    simpa using avg_ind hP ((pp.pow_dvd_iff_le_factorization hP.ne').mpr
      (show i+1 ≤ P.factorization p from Finset.mem_range.mp hi))
  rw [Finset.sum_congr rfl h]
  have tel (i : ℕ) : ((p : ℝ)^(i+1))⁻¹ * (p-1) =
      -((p : ℝ)^(i+1))⁻¹ - -((p : ℝ)^i)⁻¹ := by
    have hp0 : (0 : ℝ) < p := by linarith
    rw [pow_succ]
    field_simp
    ring
  rw [← one_div, le_div_iff₀ (by linarith : 0 < (p : ℝ) - 1), Finset.sum_mul]
  simp_rw [tel]
  rw [Finset.sum_range_sub (fun i => -((p : ℝ)^i)⁻¹)]
  simp

lemma sum_extra_le (P : ℕ) :
    ∑ p ∈ P.primeFactors, (((p : ℝ)-1)⁻¹ - (p : ℝ)⁻¹) ≤ 1 := by
  have hsub : P.primeFactors ⊆ Finset.Icc 2 (P+2) := by
    intro p hp
    have h := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2)
      (Nat.dvd_of_mem_primeFactors hp)
    exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).two_le, by omega⟩
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_) ?_
  · intro p hp _
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp hp).1
    exact sub_nonneg.mpr ((inv_le_inv₀ (by linarith) (by linarith)).mpr (by linarith))
  · have e := Finset.sum_Icc_sub (m := 2) (n := P+2) (by omega)
      (fun i => -((i : ℝ)-1)⁻¹)
    push_cast at e
    simp only [add_sub_cancel_right, neg_sub_neg] at e
    rw [e]
    norm_num
    positivity

noncomputable def extra (P n : ℕ) := (factors (n.gcd P) : ℝ) - distinct P n

lemma factors_eq {P : ℕ} (hP : 0 < P) (n : ℕ) :
    (factors (n.gcd P) : ℝ) = ∑ p ∈ P.primeFactors, ((n.gcd P).factorization p : ℝ) := by
  unfold factors
  rw [Nat.cast_sum]
  apply Finset.sum_subset (Nat.primeFactors_mono (Nat.gcd_dvd_right n P) hP.ne')
  intro p hp hn
  have hnd : ¬ p ∣ n.gcd P := fun hd => hn (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp,hd,(Nat.gcd_pos_of_pos_right n hP).ne'⟩)
  simp [Nat.factorization_eq_zero_of_not_dvd hnd]

lemma extra_nonneg {P : ℕ} (hP : 0 < P) (n : ℕ) : 0 ≤ extra P n := by
  rw [extra, factors_eq hP, sub_nonneg, distinct]
  apply Finset.sum_le_sum
  intro p hp
  unfold ind
  split_ifs with hn
  · have h := ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization
      (k := 1) (Nat.gcd_pos_of_pos_right n hP).ne').mp
      (by rw [pow_one]; exact Nat.dvd_gcd hn (Nat.dvd_of_mem_primeFactors hp))
    exact_mod_cast h
  · positivity

lemma extra_mean {P : ℕ} (hP : 0 < P) : avg P (extra P) ≤ 1 := by
  unfold extra distinct
  simp_rw [factors_eq hP, ← Finset.sum_sub_distrib]
  rw [avg_sum]
  refine le_trans ?_ (sum_extra_le P)
  apply Finset.sum_le_sum
  intro p hp
  rw [avg_sub, avg_ind hP (Nat.dvd_of_mem_primeFactors hp)]
  exact sub_le_sub (val_mean hP hp) le_rfl

-- Use the second moment for distinct primes and the first moment for repetitions.
lemma tail_bound {P T : ℕ} (hP : 0 < P) {u : ℝ} (hu : 0 < u) (hT : mass P + 2*u ≤ T) :
    avg P (hit (tailSet P T)) ≤ (u^2)⁻¹ * mass P + u⁻¹ := by
  have aux (n : ℕ) : hit (tailSet P T) n ≤
      (u^2)⁻¹ * (distinct P n - mass P)^2 + u⁻¹ * extra P n := by
    have hn := extra_nonneg hP n
    have h1 : 0 ≤ (u^2)⁻¹ * (distinct P n - mass P)^2 := by positivity
    have h2 : 0 ≤ u⁻¹ * extra P n := by positivity
    unfold hit
    split_ifs with h
    · change T < factors (n.gcd P) at h
      have hf : (T : ℝ) < factors (n.gcd P) := by exact_mod_cast h
      by_cases he : u ≤ extra P n
      · have hh := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hu.le)
        rw [inv_mul_cancel₀ hu.ne'] at hh
        linarith
      · unfold extra at he
        have hh : u ≤ distinct P n - mass P := by linarith
        have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hh 2)
          (inv_nonneg.mpr (sq_nonneg u))
        rw [inv_mul_cancel₀ (by positivity : u^2 ≠ 0)] at hsq
        linarith
    · exact add_nonneg h1 h2
  refine (avg_mono aux).trans ?_
  rw [avg_add, avg_scale, avg_scale]
  exact add_le_add (mul_le_mul_of_nonneg_left (variance hP) (by positivity))
    (by simpa using mul_le_mul_of_nonneg_left (extra_mean hP) (inv_nonneg.mpr hu.le))

lemma prime_sum {s : ℝ} (hs : 1 < s) (P : ℕ) :
    ∑ p ∈ P.primeFactors, (p : ℝ) ^ (-s) ≤ log (∑' n : ℕ, 1 / (n : ℝ) ^ s) := by
  let f : ℕ →*₀ ℝ :=
    { toFun := fun n => (n : ℝ)^(-s)
      map_zero' := by simp [Real.zero_rpow (by linarith : -s ≠ 0)]
      map_one' := by simp
      map_mul' := fun a b => by rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)] }
  have hsum : Summable (fun n => ‖f n‖) := by
    change Summable (fun n : ℕ => ‖(n : ℝ)^(-s)‖)
    simp_rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact Real.summable_nat_rpow.mpr (by linarith)
  have ht := EulerProduct.eulerProduct_completely_multiplicative_hasProd hsum
  have hpos (p : Nat.Primes) : 0 < 1 - f p := by
    apply sub_pos.mpr
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.property.one_lt) (by linarith)
  have h1 (p : Nat.Primes) : 1 ≤ (1 - f p)⁻¹ := by
    rw [one_le_inv₀ (hpos p)]
    exact sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let S := P.primeFactors.subtype Nat.Prime
  have hb : ∏ p ∈ S, (1 - f (p : ℕ))⁻¹ ≤ ∑' n, f n := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop S] with t h
    exact Finset.prod_le_prod_of_subset_of_one_le h (fun p _ => zero_le_one.trans (h1 p))
      (fun p _ _ => h1 p)
  have he : (fun n : ℕ => 1 / (n : ℝ)^s) = f := by
    ext n
    exact (one_div _).trans (Real.rpow_neg (Nat.cast_nonneg n) s).symm
  rw [he, ← Finset.sum_subtype_of_mem (fun p : ℕ => (p : ℝ)^(-s))
    (p := Nat.Prime) (fun _ h => Nat.prime_of_mem_primeFactors h)]
  refine le_trans ?_ (Real.log_le_log (Finset.prod_pos fun p _ => inv_pos.mpr (hpos p)) hb)
  erw [Real.log_prod (fun p _ => (inv_pos.mpr (hpos p)).ne')]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Real.log_inv]
  change f (p : ℕ) ≤ _
  linarith [Real.log_le_sub_one_of_pos (hpos p)]

lemma mass_compare {x t : ℝ} (ht : 0 < t) :
    (1 - x*t) * mass ⌊exp x⌋₊.factorial ≤
    log (∑' n : ℕ, 1 / (n : ℝ) ^ (1+t)) := by
  refine le_trans ?_ (prime_sum (s := 1+t) (by linarith) ⌊exp x⌋₊.factorial)
  unfold mass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have pp := Nat.prime_of_mem_primeFactors hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast pp.pos
  have hx : log p ≤ x := (Real.log_le_iff_le_exp hp0).mpr
    (le_trans (Nat.cast_le.mpr (pp.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp)))
      (Nat.floor_le (exp_pos _).le))
  rw [show -(1+t) = -t + (-1) by ring, Real.rpow_add hp0, Real.rpow_neg_one]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Real.rpow_def_of_pos hp0]
  exact le_trans (by nlinarith : 1 - x*t ≤ log p * -t + 1) (Real.add_one_le_exp _)

-- Evaluate the Euler product just to the right of 1 to retain the leading constant.
lemma mass_eventually {α c : ℝ} (hα : 0 < α) (hc : α < c) :
    ∀ᶠ m : ℕ in atTop, mass ⌊exp ((m : ℝ)^α)⌋₊.factorial ≤ c * log m := by
  obtain ⟨b,hb,hbc⟩ := exists_between hc
  have hb0 := hα.trans hb
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have ht := (tendsto_rpow_neg_atTop hb0).comp hn
  have hs : Tendsto (fun m : ℕ => 1 + (m : ℝ)^(-b)) atTop (𝓝[>] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.const_add 1, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact lt_add_of_pos_right 1 (by positivity : 0 < (m : ℝ)^(-b))
  have hz := (tendsto_sub_mul_tsum_nat_rpow.comp hs).eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))
  have hlog := Real.tendsto_log_atTop.comp hn
  have hsmall := (tendsto_rpow_neg_atTop (sub_pos.mpr hb)).comp hn
  have hbound : ∀ᶠ m : ℕ in atTop,
      log 2 / log m + b < (1 - (m : ℝ)^(-(b-α))) * c := by
    apply Tendsto.eventually_lt
      ((hlog.const_div_atTop (log 2)).add_const b)
      ((hsmall.const_sub 1).mul_const c)
    simpa using hbc
  filter_upwards [hz, hbound, eventually_gt_atTop 1] with m hm he hm1
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm1
  have hm0 : (0 : ℝ) < m := by linarith
  have ht0 : (0 : ℝ) < (m : ℝ)^(-b) := by positivity
  simp only [Function.comp_apply, add_sub_cancel_left] at hm
  let Z := ∑' n : ℕ, 1 / (n : ℝ) ^ (1+(m : ℝ)^(-b))
  have hZ : Z ≤ 2 / (m : ℝ)^(-b) := (le_div_iff₀' ht0).mpr hm.le
  have hZ0 : 0 < Z := by
    apply (Real.summable_one_div_nat_rpow.mpr (lt_add_of_pos_right 1 ht0)).tsum_pos
      (fun i => by positivity) 1
    simp
  have hl := (mass_compare (x := (m : ℝ)^α) ht0).trans (Real.log_le_log hZ0 hZ)
  rw [Real.log_div (by norm_num) ht0.ne', Real.log_rpow hm0, ← Real.rpow_add hm0,
    show α + -b = -(b-α) by ring] at hl
  have hlm := Real.log_pos hm'
  have hpos : 0 < 1 - (m : ℝ)^(-(b-α)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hm' (by linarith))
  apply le_of_mul_le_mul_left _ hpos
  have he' := (div_lt_iff₀ hlm).mp (lt_sub_iff_add_lt.mpr he)
  exact hl.trans (by linarith)

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

-- Sieve a progression by a weighted sum of Ramanujan sums.
def prog (N m b : ℕ) := (Finset.range N).filter fun n => n ≡ b [MOD m]

lemma count_mod {r : ℕ} (hr : 0 < r) (b N : ℕ) :
    |(∑ n ∈ Finset.range N, if n ≡ b [MOD r] then (1:ℝ) else 0) - N / (r:ℝ)| ≤ 1 := by
  let f : ℕ → ℝ := fun n => if n ≡ b [MOD r] then 1 else 0
  have block (k t : ℕ) (ht : t ≤ r) :
      (∑ n ∈ Finset.range t, f (r*k+n)) = if b%r < t then 1 else 0 := by
    have he (n : ℕ) (hn : n ∈ Finset.range t) : f (r*k+n) = if n = b%r then 1 else 0 := by
      have hnr := (Finset.mem_range.mp hn).trans_le ht
      simp [f, Nat.ModEq, Nat.add_mod, Nat.mod_eq_of_lt hnr]
    rw [Finset.sum_congr rfl he, Finset.sum_ite_eq']
    simp
  have full (k : ℕ) : (∑ n ∈ Finset.range (r*k), f n) = k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, block k r le_rfl,
        if_pos (Nat.mod_lt b hr), Nat.cast_succ]
  have hn : (N:ℝ) = r * (↑(N/r : ℕ) : ℝ) + ↑(N%r) := by exact_mod_cast (Nat.div_add_mod N r).symm
  have hr' : (0:ℝ) < r := by positivity
  have hd : (N:ℝ) / r = ↑(N/r : ℕ) + ↑(N%r) / (r:ℝ) := by
    rw [hn, add_div, mul_div_cancel_left₀ _ hr'.ne']
  have hu : (↑(N%r):ℝ) / r < 1 := (div_lt_one hr').mpr (by exact_mod_cast Nat.mod_lt N hr)
  have hl : (0:ℝ) ≤ ↑(N%r) / r := by positivity
  change |(∑ n ∈ Finset.range N, f n) - _| ≤ _
  rw [hd, ← Nat.div_add_mod N r, Finset.sum_range_add, full, block _ _ (Nat.mod_lt N hr).le,
    Nat.div_add_mod, abs_le]
  split <;> constructor <;> linarith

lemma count_pair {m k l : ℕ} (hm : 0 < m) (hk : 0 < k) (hl : 0 < l)
    (hkm : m.Coprime k) (hlm : m.Coprime l) (N b : ℕ) :
    |(∑ n ∈ prog N m b, if k ∣ n ∧ l ∣ n then (1:ℝ) else 0) -
      N / ((m:ℝ) * ↑(k.lcm l))| ≤ 1 := by
  have h := (hkm.mul_right hlm).of_dvd_right (Nat.lcm_dvd_mul k l)
  obtain ⟨c,hc,hc'⟩ := Nat.chineseRemainder h b 0
  have he (n : ℕ) : n ≡ c [MOD m * k.lcm l] ↔ n ≡ b [MOD m] ∧ (k ∣ n ∧ l ∣ n) := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul h, ← Nat.lcm_dvd_iff, ← Nat.modEq_zero_iff_dvd]
    exact and_congr ⟨fun hn => hn.trans hc, fun hn => hn.trans hc.symm⟩
      ⟨fun hn => hn.trans hc', fun hn => hn.trans hc'.symm⟩
  simpa only [prog, Finset.sum_filter, ← ite_and, he, Nat.cast_mul] using
    count_mod (Nat.mul_pos hm (Nat.lcm_pos hk hl)) c N

-- For squarefree d the weight is μ(d) times the usual Ramanujan sum coefficient.
-- Möbius inversion of the totient identity diagonalizes the main term.
noncomputable def mob (d k : ℕ) : ℝ := (μ d : ℝ) * μ (d/k)
lemma diag {d : ℕ} (hd : 0 < d) (l : ℕ) :
    (∑ k ∈ d.divisors, mob d k * (k.gcd l : ℝ)) = (μ d:ℝ) * (if d ∣ l then ↑d.totient else 0) := by
  have aux (n : ℕ) (hn : 0 < n) :
      (∑ i ∈ n.divisors, if i ∣ l then (i.totient:ℝ) else 0) = ↑(n.gcd l) := by
    have he : n.divisors.filter (fun i => i ∣ l) = (n.gcd l).divisors := by
      ext i
      simp [Nat.mem_divisors, hn.ne', (Nat.gcd_pos_of_pos_left l hn).ne', Nat.dvd_gcd_iff]
    rw [← Finset.sum_filter, he, ← Nat.cast_sum, Nat.sum_totient]
  have h := (sum_eq_iff_sum_mul_moebius_eq (f := fun i => if i ∣ l then (i.totient:ℝ) else 0)
    (g := fun i => (i.gcd l:ℝ))).mp aux d hd
  rw [Nat.sum_divisorsAntidiagonal' (fun x y => (μ x : ℝ) * (y.gcd l:ℝ))] at h
  rw [← h, Finset.mul_sum]
  simp [mob, mul_assoc]

lemma orth {d e : ℕ} (hd : 0 < d) (he : 0 < e) (hs : Squarefree d) :
    (∑ k ∈ d.divisors, ∑ l ∈ e.divisors, mob d k * mob e l * (k.gcd l:ℝ)) =
      if d = e then (d.totient:ℝ) else 0 := by
  by_cases h : d ∣ e
  · have aux (k : ℕ) : (∑ l ∈ e.divisors, mob d k * mob e l * (k.gcd l:ℝ)) =
        mob d k * ((μ e : ℝ) * (if e ∣ k then (e.totient:ℝ) else 0)) := by
      rw [← diag he, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [Nat.gcd_comm l, mul_assoc]
    simp_rw [aux]
    by_cases h' : e ∣ d
    · obtain rfl := Nat.dvd_antisymm h h'
      rw [Finset.sum_eq_single_of_mem d (Nat.mem_divisors.mpr ⟨dvd_rfl,hd.ne'⟩)]
      · have hμ : (μ d:ℝ)^2 = 1 := by exact_mod_cast (moebius_sq.trans (if_pos hs))
        simp [mob,Nat.div_self hd, ← mul_assoc, ← sq, hμ]
      intro k hk hk'
      rw [if_neg (fun he => hk' (Nat.dvd_antisymm (Nat.dvd_of_mem_divisors hk) he)), mul_zero, mul_zero]
    · rw [if_neg (by rintro rfl; exact h' dvd_rfl)]
      exact Finset.sum_eq_zero fun k hk => by
        rw [if_neg (fun hkd => h' (hkd.trans (Nat.dvd_of_mem_divisors hk))), mul_zero, mul_zero]
  · rw [Finset.sum_comm, if_neg (by rintro rfl; exact h dvd_rfl)]
    refine Finset.sum_eq_zero fun l hl => ?_
    simp_rw [mul_right_comm (mob d _) (mob e l), ← Finset.sum_mul, diag hd,
      if_neg (fun hdl : d ∣ l => h (hdl.trans (Nat.dvd_of_mem_divisors hl))), mul_zero, zero_mul]

lemma sum_err {S T : Finset ℕ} {A B : ℕ → ℕ → ℝ} {z : ℕ} {E : ℝ}
    (hs : S.card ≤ z) (ht : T.card ≤ z) (he : 0 ≤ E)
    (h : ∀ i ∈ S, ∀ j ∈ T, A i j ≤ B i j + E) :
    (∑ i ∈ S, ∑ j ∈ T, A i j) ≤ (∑ i ∈ S, ∑ j ∈ T, B i j) + z^2 * E := by
  refine (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => h i hi j hj).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [sq, mul_assoc]
  gcongr

noncomputable def row (d k n : ℕ) := if k ∣ n then mob d k * k else 0
noncomputable def ram (d n : ℕ) := ∑ k ∈ d.divisors, row d k n

lemma mob_abs (d k : ℕ) : |mob d k| ≤ 1 := by
  unfold mob
  rw [abs_mul]
  exact mul_le_one₀ (by exact_mod_cast (abs_moebius_le_one (n := d))) (abs_nonneg _)
    (by exact_mod_cast (abs_moebius_le_one (n := d/k)))

lemma row_bound {m d e k l z : ℕ} (hm : 0 < m) (hd : m.Coprime d) (he : m.Coprime e)
    (hk : k ∈ d.divisors) (hl : l ∈ e.divisors) (hdz : d ≤ z) (hez : e ≤ z) (N b : ℕ) :
    (∑ n ∈ prog N m b, row d k n * row e l n) ≤
      N / (m:ℝ) * (mob d k * mob e l * ↑(k.gcd l)) + z^2 := by
  have hk' := Nat.pos_of_mem_divisors hk
  have hl' := Nat.pos_of_mem_divisors hl
  have h := count_pair hm hk' hl' (hd.of_dvd_right (Nat.dvd_of_mem_divisors hk))
    (he.of_dvd_right (Nat.dvd_of_mem_divisors hl)) N b
  let c := mob d k * (k:ℝ) * (mob e l * (l:ℝ))
  have hcz : |c| ≤ (z:ℝ)^2 := by
    simp only [c, abs_mul, Nat.abs_cast]
    have hkz := (Nat.divisor_le hk).trans hdz
    have hlz := (Nat.divisor_le hl).trans hez
    simpa [sq] using mul_le_mul (mul_le_mul (mob_abs d k) (Nat.cast_le.mpr hkz)
      (by positivity) zero_le_one) (mul_le_mul (mob_abs e l) (Nat.cast_le.mpr hlz)
      (by positivity) zero_le_one) (by positivity) (by positivity)
  have h1 : (∑ n ∈ prog N m b, row d k n * row e l n) =
      c * ∑ n ∈ prog N m b, if k ∣ n ∧ l ∣ n then (1:ℝ) else 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by unfold row; split_ifs <;> simp_all only [c, mul_one,
      zero_mul, mul_zero, and_self, not_true_eq_false, and_false, false_and] <;> tauto
  have h2 : c * (N / ((m:ℝ) * ↑(k.lcm l))) =
      N / (m:ℝ) * (mob d k * mob e l * ↑(k.gcd l)) := by
    have hkl : (k:ℝ) * l = ↑(k.gcd l) * (k.lcm l:ℝ) := by exact_mod_cast (Nat.gcd_mul_lcm k l).symm
    have hlc : (0:ℝ) < ↑(k.lcm l) := by exact_mod_cast Nat.lcm_pos hk' hl'
    unfold c
    field_simp
    linear_combination (mob d k * mob e l * (N:ℝ)) * hkl
  rw [h1, ← h2, add_comm, ← sub_le_iff_le_add, ← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_mul hcz h (abs_nonneg _) (by positivity)).trans (by simp)

lemma ram_bound {m d e z : ℕ} (hm : 0 < m) (hd : m.Coprime d) (he : m.Coprime e)
    (hs : Squarefree d) (hd0 : 0 < d) (he0 : 0 < e) (hdz : d ≤ z) (hez : e ≤ z) (N b : ℕ) :
    (∑ n ∈ prog N m b, ram d n * ram e n) ≤
      N / (m:ℝ) * (if d = e then (d.totient:ℝ) else 0) + (z:ℝ)^4 := by
  rw [← orth hd0 he0 hs, show (z:ℝ)^4 = (z:ℝ)^2 * (z:ℝ)^2 by ring]
  simp_rw [ram, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [show ∀ k, (∑ n ∈ prog N m b, ∑ l ∈ e.divisors, row d k n * row e l n) =
      ∑ l ∈ e.divisors, ∑ n ∈ prog N m b, row d k n * row e l n from fun k => Finset.sum_comm]
  exact sum_err ((Nat.card_divisors_le_self d).trans hdz) ((Nat.card_divisors_le_self e).trans hez)
    (by positivity) fun _ hk _ hl => row_bound hm hd he hk hl hdz hez N b

def sift (m z : ℕ) := (Finset.Icc 1 z).filter fun d => m.Coprime d ∧ Squarefree d
noncomputable def gain (m z : ℕ) := ∑ d ∈ sift m z, (d:ℝ)⁻¹
noncomputable def C : ℝ := ∑' n : ℕ, ((n:ℝ)^2)⁻¹

lemma C_nonneg : 0 ≤ C := tsum_nonneg fun _ => by positivity

lemma gain_one (m : ℕ) {z : ℕ} (hz : 1 ≤ z) : 1 ≤ gain m z := by
  have h : 1 ∈ sift m z := by simp [sift,hz]
  simpa [gain] using Finset.single_le_sum (f := fun d : ℕ => (d:ℝ)⁻¹)
    (fun _ _ => by positivity) h

lemma harm_eq (n : ℕ) : (harmonic n:ℝ) = ∑ i ∈ Finset.Icc 1 n, (i:ℝ)⁻¹ := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  rfl

-- Write n = b² g d, with g the gcd of m and the squarefree part of n.
lemma gain_log {m : ℕ} (hm : 0 < m) (z : ℕ) :
    Real.log z ≤ C * ((1 + Real.log m) * gain m z) := by
  let S := Finset.Icc 1 z ×ˢ (Finset.Icc 1 m ×ˢ sift m z)
  let f : ℕ × ℕ × ℕ → ℕ := fun x => x.1^2 * (x.2.1 * x.2.2)
  have hs : Finset.Icc 1 z ⊆ S.image f := by
    intro n hn
    obtain ⟨hn,hz⟩ := Finset.mem_Icc.mp hn
    obtain ⟨a,b,ha,hb,rfl,hsq⟩ := Nat.sq_mul_squarefree_of_pos hn
    let g := m.gcd a
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hm
    have hd : g ∣ a := Nat.gcd_dvd_right m a
    have he : g * (a/g) = a := Nat.mul_div_cancel' hd
    have hsq' : Squarefree (g * (a/g)) := he.symm ▸ hsq
    have hc : m.Coprime (a/g) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have ht : m.gcd (a/g) ∣ g := Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        ((Nat.gcd_dvd_right _ _).trans (Nat.div_dvd_of_dvd hd))
      exact ((Nat.coprime_of_squarefree_mul hsq').of_dvd_left ht).eq_one_of_dvd
        (Nat.gcd_dvd_right _ _)
    have haz := (Nat.le_of_dvd hn (dvd_mul_left a (b^2))).trans hz
    have hbz := (Nat.le_of_dvd hn (dvd_mul_of_dvd_left (dvd_pow_self b (by decide : 2 ≠ 0)) a)).trans hz
    refine Finset.mem_image.mpr ⟨(b,g,a/g), ?_, by simp [f,he]⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hb,hbz⟩,Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hg,Nat.le_of_dvd hm (Nat.gcd_dvd_left m a)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha hd) hg,
          (Nat.div_le_self a g).trans haz⟩,hc,hsq'.of_mul_right⟩⟩⟩
  calc
    Real.log z ≤ (harmonic z:ℝ) := by simpa using log_le_harmonic_floor z (Nat.cast_nonneg _)
    _ ≤ ∑ n ∈ S.image f, (n:ℝ)⁻¹ := by
      rw [harm_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity
    _ ≤ ∑ x ∈ S, (↑(f x):ℝ)⁻¹ := Finset.sum_image_le_of_nonneg fun _ _ => by positivity
    _ = (∑ i ∈ Finset.Icc 1 z, ((i:ℝ)^2)⁻¹) * ((harmonic m:ℝ) * gain m z) := by
      simp only [S,f,Finset.sum_product,Nat.cast_mul,Nat.cast_pow,mul_inv, harm_eq,gain,
        Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
    _ ≤ _ := by
      have hc := C_nonneg
      have h0 : 0 ≤ gain m z := by unfold gain; positivity
      have h1 : 0 ≤ (harmonic m:ℝ) := by rw [harm_eq]; positivity
      gcongr
      · exact (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).sum_le_tsum _ fun _ _ => by positivity
      · exact harmonic_le_one_add_log m

lemma sift_mem {m z d : ℕ} (hd : d ∈ sift m z) :
    (1 ≤ d ∧ d ≤ z) ∧ m.Coprime d ∧ Squarefree d := by
  simpa [sift] using hd

lemma ram_prime {d p : ℕ} (hs : Squarefree d) (hp : p.Prime) (hd : d < p) :
    ram d p = 1 := by
  have hμ : (μ d:ℝ)^2 = 1 := by exact_mod_cast (moebius_sq.trans (if_pos hs))
  unfold ram
  rw [Finset.sum_eq_single_of_mem 1 (Nat.one_mem_divisors.mpr hs.ne_zero)]
  · simp [row,mob,← sq,hμ]
  intro k hk hk1
  have hkp : ¬ k ∣ p := fun h =>
    (Nat.divisor_le hk).trans_lt hd |>.ne ((hp.eq_one_or_self_of_dvd _ h).resolve_left hk1)
  exact if_neg hkp

noncomputable def wave (m z n : ℕ) := ∑ d ∈ sift m z, ram d n / d

-- The diagonal costs at most gain times the progression length. Bound all
-- incomplete-period errors absolutely, allowing a total error of z^6.
lemma wave_bound {m z : ℕ} (hm : 0 < m) (N b : ℕ) :
    (∑ n ∈ prog N m b, (wave m z n)^2) ≤ (N:ℝ) / m * gain m z + (z:ℝ)^6 := by
  let B := fun d e : ℕ => if d = e then (N:ℝ) / m * (d:ℝ)⁻¹ else 0
  have hB : (∑ d ∈ sift m z, ∑ e ∈ sift m z, B d e) = (N:ℝ) / m * gain m z := by
    rw [gain, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d hd => by simp [B,hd]
  have hc : (sift m z).card ≤ z :=
    (Finset.card_filter_le _ _).trans (by simp)
  rw [← hB, show (z:ℝ)^6 = (z:ℝ)^2 * (z:ℝ)^4 by ring]
  simp_rw [wave, sq (∑ _ ∈ _, _), Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  simp_rw [show ∀ d, (∑ n ∈ prog N m b, ∑ e ∈ sift m z, ram d n / d * (ram e n / e)) =
      ∑ e ∈ sift m z, ∑ n ∈ prog N m b, ram d n / d * (ram e n / e) from fun d => Finset.sum_comm]
  apply sum_err hc hc (by positivity)
  intro d hd e he
  obtain ⟨⟨hd,hdz⟩,hdm,hs⟩ := sift_mem hd
  obtain ⟨⟨he,hez⟩,hem,_⟩ := sift_mem he
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have he' : (1:ℝ) ≤ e := by exact_mod_cast he
  have hde := one_le_mul_of_one_le_of_one_le hd' he'
  simp_rw [div_mul_div_comm, ← Finset.sum_div]
  refine (div_le_div_of_nonneg_right (ram_bound hm hdm hem hs hd he hdz hez N b)
    (zero_le_one.trans hde)).trans ?_
  rw [add_div]
  refine add_le_add ?_ (div_le_self (by positivity) hde)
  unfold B
  split
  · subst e
    have hd0 : (0:ℝ) < d := by linarith
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_iff₀ (by positivity), ← mul_assoc, inv_mul_cancel₀ hd0.ne', one_mul]
    exact_mod_cast Nat.totient_le d
  · simp

lemma sieve_card {m z N b : ℕ} (hm : 0 < m) (hz : 1 ≤ z) (hN : m*z^6 ≤ N)
    (A : Finset ℕ) (hA : ∀ p ∈ A, p ∈ prog N m b ∧ p.Prime ∧ z < p) :
    (A.card:ℝ) * gain m z ≤ 2 * (N / (m:ℝ)) := by
  have hg := gain_one m hz
  have h1 : (z:ℝ)^6 ≤ N / (m:ℝ) := by
    rw [le_div_iff₀' (by positivity)]
    exact_mod_cast hN
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hg)
  calc
    _ = ∑ n ∈ A, (wave m z n)^2 := by
      have hw (n : ℕ) (hn : n ∈ A) : wave m z n = gain m z := by
        obtain ⟨_,hp,hz⟩ := hA n hn
        exact Finset.sum_congr rfl fun d hd => by
          rw [ram_prime (sift_mem hd).2.2 hp ((sift_mem hd).1.2.trans_lt hz),one_div]
      rw [Finset.sum_congr rfl (fun n hn => congrArg (fun x : ℝ => x^2) (hw n hn))]
      simp [sq,mul_assoc]
    _ ≤ ∑ n ∈ prog N m b, (wave m z n)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (hA p hp).1) fun _ _ _ => sq_nonneg _
    _ ≤ _ := (wave_bound hm N b).trans (by nlinarith [mul_le_mul_of_nonneg_left hg (show (0:ℝ) ≤ N/m by positivity)])

-- On the block from 256^k up to 256^(k+1), take sieve cutoff z = 2^k.
lemma block_pow (k : ℕ) : (256:ℕ)^k = (2^k)^8 := by
  rw [← pow_mul, mul_comm, pow_mul]
  rfl

lemma block_sum {m k b : ℕ} (hm : 0 < m) (hk : 0 < k)
    (A : Finset ℕ) (hA : ∀ p ∈ A, p ≡ b [MOD m] ∧ p.Prime ∧ (2*m)^8 < p ∧ Nat.log 256 p = k) :
    (∑ p ∈ A, (p:ℝ)⁻¹) ≤ 1024 * C * (1 + Real.log m) / m * (k:ℝ)⁻¹ := by
  have hc := C_nonneg
  have hlog := Real.log_natCast_nonneg m
  rcases A.eq_empty_or_nonempty with h|⟨p,hp⟩
  · rw [h,Finset.sum_empty]; positivity
  let z := 2^k
  let N := 256 * z^8
  have hz : 1 ≤ z := Nat.one_le_pow _ _ (by decide)
  have bounds (q : ℕ) (hq : q ∈ A) : z^8 ≤ q ∧ q < N := by
    obtain ⟨_,hq,_,he⟩ := hA q hq
    have h1 := Nat.pow_log_le_self 256 hq.ne_zero
    have h2 := Nat.lt_pow_succ_log_self (by decide : 1 < 256) q
    rw [he,block_pow] at h1
    rw [he,pow_succ',block_pow] at h2
    exact ⟨h1,h2⟩
  have hmz : m < z := by
    have h : (2*m)^8 < (2*z)^8 := by
      rw [mul_pow 2 z]
      exact (hA p hp).2.2.1.trans (bounds p hp).2
    have := (Nat.pow_lt_pow_iff_left (by decide : 8 ≠ 0)).mp h
    omega
  have hN : m*z^6 ≤ N := calc
    _ ≤ z*z^6 := by gcongr
    _ = z^7 := by ring
    _ ≤ z^8 := Nat.pow_le_pow_right hz (by decide)
    _ ≤ N := Nat.le_mul_of_pos_left _ (by decide)
  have hcard := sieve_card (b := b) hm hz hN A fun q hq =>
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (bounds q hq).2,(hA q hq).1⟩,
      (hA q hq).2.1, (show z < z^8 by simpa using Nat.pow_lt_pow_right (show 1 < z by omega) (by decide : 1 < 8)).trans_le (bounds q hq).1⟩
  have hgain : (k:ℝ) ≤ 2 * (C * ((1 + Real.log m) * gain m z)) := by
    have h := gain_log hm z
    unfold z at h
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at h
    nlinarith [Real.log_two_gt_d9]
  have hz0 : (0:ℝ) < z := by exact_mod_cast hz
  have hm0 : (0:ℝ) < m := by positivity
  have hk0 : (0:ℝ) < k := by positivity
  calc
    _ ≤ ∑ _p ∈ A, ((z:ℝ)^8)⁻¹ := by
      apply Finset.sum_le_sum
      intro q hq
      exact (inv_le_inv₀ (by exact_mod_cast (hA q hq).2.1.pos) (by positivity)).mpr
        (by exact_mod_cast (bounds q hq).1)
    _ = (A.card:ℝ) / (z:ℝ)^8 := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hk0, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc
        _ ≤ A.card * (2 * (C * ((1 + Real.log m) * gain m z))) := by gcongr
        _ = 2 * C * (1 + Real.log m) * (A.card * gain m z) := by ring
        _ ≤ 2 * C * (1 + Real.log m) * (2 * (N / (m:ℝ))) := by gcongr
        _ = _ := by unfold N; push_cast; ring

noncomputable def budget (m : ℕ) : ℝ :=
  1024 * C * (1 + Real.log m) / m * (1 + 2 * Real.log m)

lemma budget_nonneg (m : ℕ) : 0 ≤ budget m := by
  have := Real.log_natCast_nonneg m
  have := C_nonneg
  unfold budget
  positivity

-- Sum the reciprocal bound over blocks; the block index is at most m².
lemma residue {m : ℕ} (hm : 0 < m) {α : ℝ} (ha : α ≤ 2)
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime ∧ (2*m)^8 < p ∧ p ≤ ⌊exp ((m:ℝ)^α)⌋₊)
    (a : ℕ) : (∑ p ∈ Q, if p * a ≡ 1 [MOD m] then (p:ℝ)⁻¹ else 0) ≤ budget m := by
  rw [← Finset.sum_filter]
  let S := Q.filter fun p => p * a ≡ 1 [MOD m]
  change (∑ p ∈ S, (p:ℝ)⁻¹) ≤ _
  rcases S.eq_empty_or_nonempty with h|⟨b,hb⟩
  · rw [h,Finset.sum_empty]; exact budget_nonneg _
  have hb' := (Finset.mem_filter.mp hb).2
  have hcop : m.Coprime a :=
    (Nat.coprime_of_mul_modEq_one b (by rwa [mul_comm])).symm
  have hf (p : ℕ) (hp : p ∈ S) : Nat.log 256 p ∈ Finset.Icc 1 (m^2) := by
    obtain ⟨hp,hp1,hp2⟩ := hQ p (Finset.mem_filter.mp hp).1
    refine Finset.mem_Icc.mpr ⟨Nat.log_pos (by decide) ((Nat.pow_le_pow_left
      (by omega : 2 ≤ 2*m) 8).trans hp1.le),?_⟩
    have hpow : ((2:ℝ)^(Nat.log 256 p))^8 ≤ exp ((m:ℝ)^α) := by
      apply le_trans _ ((Nat.le_floor_iff (by positivity)).mp hp2)
      exact_mod_cast (block_pow _ ▸ Nat.pow_log_le_self 256 hp.ne_zero : (2^Nat.log 256 p)^8 ≤ p)
    have h := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow,Real.log_pow,Real.log_exp,Nat.cast_ofNat] at h
    have ha' := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm : (1:ℝ) ≤ m) ha
    rw [Real.rpow_two] at ha'
    have hl : (0:ℝ) ≤ Nat.log 256 p := by positivity
    have h' : (Nat.log 256 p:ℝ) ≤ (m:ℝ)^2 := by nlinarith [Real.log_two_gt_d9]
    exact_mod_cast h'
  rw [← Finset.sum_fiberwise_of_maps_to hf]
  calc
    _ ≤ ∑ k ∈ Finset.Icc 1 (m^2), 1024 * C * (1 + Real.log m) / m * (k:ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro k hk
      apply block_sum (b := b) hm (Finset.mem_Icc.mp hk).1
      intro p hp
      obtain ⟨hp,hpk⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp,hpa⟩ := Finset.mem_filter.mp hp
      exact ⟨Nat.ModEq.cancel_right_of_coprime hcop (hpa.trans hb'.symm),
        (hQ p hp).1,(hQ p hp).2.1,hpk⟩
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← harm_eq, budget]
      have hc := C_nonneg
      have hl := Real.log_natCast_nonneg m
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hh := harmonic_le_one_add_log (m^2)
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hh
      exact hh

lemma logpow_limit {s : ℝ} (hs : 0 < s) (k : ℕ) :
    Tendsto (fun m : ℕ => (Real.log m)^k / (m:ℝ)^s) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (k:ℝ) hs).tendsto_div_nhds_zero
  simpa [Function.comp_def] using h.comp (tendsto_natCast_atTop_atTop (R := ℝ))

lemma poly_limit {s : ℝ} (hs : 0 < s) (a b c : ℝ) :
    Tendsto (fun m : ℕ => (a + b * Real.log m + c * (Real.log m)^2) / (m:ℝ)^s)
      atTop (𝓝 0) := by
  have h := (((logpow_limit hs 0).const_mul a).add ((logpow_limit hs 1).const_mul b)).add
    ((logpow_limit hs 2).const_mul c)
  simpa [add_mul, div_eq_mul_inv, mul_assoc] using h

lemma short_limit (c : ℝ) :
    Tendsto (fun m : ℕ => (1 + (c * Real.log m + 1) * (8 * (Real.log 2 + Real.log m))) / m)
      atTop (𝓝 0) := by
  apply (poly_limit (s := 1) zero_lt_one (1+8*Real.log 2) (8*c*Real.log 2+8) (8*c)).congr
  intro m
  rw [Real.rpow_one]
  ring

lemma tail_limit (d u : ℝ) (hu : 0 < u) :
    Tendsto (fun m : ℕ => ((u * Real.log m)^2)⁻¹ * (d * Real.log m) + (u * Real.log m)⁻¹)
      atTop (𝓝 0) := by
  have h := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
  have h' := h.const_mul (d/u^2 + u⁻¹)
  rw [mul_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with m hm
  have hl := Real.log_pos (show (1:ℝ) < m by exact_mod_cast hm)
  simp only [Pi.inv_apply, Function.comp_apply]
  field_simp <;> ring

lemma big_limit {c : ℝ} (hc : c < 1 / Real.log 2) :
    Tendsto (fun m : ℕ => (2 * (m:ℝ)^(c * Real.log 2)) * budget m) atTop (𝓝 0) := by
  have hs := sub_pos.mpr ((lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp hc)
  refine (poly_limit hs (2048*C) (6144*C) (4096*C)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0:ℝ) < m := by positivity
  rw [Real.rpow_sub hm',Real.rpow_one,budget,div_div_eq_mul_div]
  ring

-- Choose α < d < c < 1/log 2. The typical factor count is below d log m,
-- while 2^T for T = ceil(c log m) still grows strictly slower than m.
lemma limit_density {α : ℝ} (hα : α < 1 / Real.log 2) :
    Tendsto (density · α) atTop (𝓝 0) := by
  by_cases ha : α < 1
  · exact limit_lt_one ha
  have ha0 : 0 < α := by linarith
  have ha2 : α ≤ 2 := by
    have hl : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact hα.le.trans ((div_le_iff₀ hl).mpr (by linarith [Real.log_two_gt_d9]))
  obtain ⟨c,hac,hc⟩ := exists_between hα
  obtain ⟨d,had,hd⟩ := exists_between hac
  let u := (c-d)/2
  have hu : 0 < u := by unfold u; linarith
  have h := ((short_limit c).add (tail_limit d u hu)).add (big_limit hc)
  rw [add_zero, add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun m => (density_exists m α).choose_spec.nonneg) ?_ h
  filter_upwards [mass_eventually ha0 had, eventually_gt_atTop 1] with m hmass hm
  have hm0 : 0 < m := by omega
  have hm' : (0:ℝ) < m := by positivity
  have hl := Real.log_pos (show (1:ℝ) < m by exact_mod_cast hm)
  let T := ⌈c * Real.log m⌉₊
  let Y := (2*m)^8
  let X := ⌊exp ((m:ℝ)^α)⌋₊
  let Q := (Finset.Icc (Y+1) X).filter Nat.Prime
  have hQ (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ Y < p ∧ p ≤ X := by
    simpa [Q, Nat.succ_le_iff, and_comm, and_left_comm, and_assoc] using hp
  have hdiv (p : ℕ) (hp : p ∈ Q) : p ∣ X.factorial :=
    Nat.dvd_factorial (hQ p hp).1.pos (hQ p hp).2.2
  have hbig (p : ℕ) (hp : p.Prime) (hy : Y < p) (hx : p ≤ X) : p ∈ Q :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hy,hx⟩,hp⟩
  have hT : mass X.factorial + 2 * (u * Real.log m) ≤ T := by
    apply le_trans _ (Nat.le_ceil _)
    unfold u
    change mass X.factorial ≤ _ at hmass
    linarith
  have hc0 := ha0.trans hac
  have hceil : (T:ℝ) ≤ c * Real.log m + 1 :=
    (Nat.ceil_lt_add_one (mul_pos hc0 hl).le).le
  refine (hall_bound (T := T) hm0 (show 0 < Y by unfold Y; positivity) Q hdiv hbig
    (budget_nonneg m) (residue hm0 ha2 Q hQ)).trans ?_
  refine add_le_add (add_le_add ?_ ?_) ?_
  · apply div_le_div_of_nonneg_right _ hm'.le
    unfold Y
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow, Nat.cast_mul,
      Real.log_mul (by norm_num) hm'.ne', Nat.cast_ofNat, Nat.cast_ofNat]
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    gcongr
  · refine (tail_bound (Nat.factorial_pos X) (mul_pos hu hl) hT).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left hmass (by positivity)) le_rfl
  · apply mul_le_mul_of_nonneg_right _ (budget_nonneg m)
    calc
      (2:ℝ)^T = exp (T * Real.log 2) := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
      _ ≤ exp ((c * Real.log m + 1) * Real.log 2) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hceil (Real.log_pos (by norm_num)).le)
      _ = _ := by
        rw [Real.rpow_def_of_pos hm',show (c * Real.log m + 1) * Real.log 2 =
          Real.log 2 + Real.log m * (c * Real.log 2) by ring, Real.exp_add, Real.exp_log (by norm_num)]

end Hall697

-- The upstream δ chooses from a proof of density existence left unfinished upstream.
-- Record the same statement in OMA with the proved existence theorem instead.
-- The two choices are definitionally equal by proof irrelevance. We check this
-- against the original, fully qualified statement in the proof below.
namespace OMA.Erdos697

theorem erdos_697.parts.i {α : ℝ} (hα : α < 1 / Real.log 2) :
    Tendsto (Hall697.density · α) atTop (𝓝 0) :=
  Hall697.limit_density hα

end OMA.Erdos697

theorem OMA.solution : type_of% @Erdos697.erdos_697.parts.i := by
  change type_of% @_root_.Erdos697.erdos_697.parts.i
  exact @Hall697.limit_density
