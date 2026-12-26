import OMAReductions.R_Erdos428_erdos_428_R2

-- Credit: @longvvy

/-! A finite Selberg sieve for an arbitrary translated interval.
We use unnormalized weights with dual coefficients μ(r)/r. The loss from
this choice is bounded by summing the reciprocals of the squares. -/

open Finset
open scoped ArithmeticFunction.Moebius

namespace IntervalSieve428

private lemma chebyshev_bound (x : ℕ) (hx : 100 ≤ x) :
    (x : ℝ) ≤ 2 * (Nat.primeCounting x : ℝ) * Real.log x := by
  have hx' : (100 : ℝ) ≤ x := by exact_mod_cast hx
  have h := Real.log_le_sub_one_of_pos (show 0 < ((x : ℝ) + 1) / 2 ^ 4 by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at h
  norm_num at h
  have h₂ : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hπ := (Chebyshev.psi_ge x).trans (Chebyshev.psi_le_primeCounting_mul_log x)
  linarith [mul_le_mul_of_nonneg_left h₂ (show (0 : ℝ) ≤ x - 4 by linarith)]

private noncomputable def mass (z : ℕ) : ℝ :=
  ∑ r ∈ Icc 1 z, (μ r : ℝ) ^ 2 / r

private lemma one_le_mass {z : ℕ} (hz : 1 ≤ z) : 1 ≤ mass z := by
  unfold mass
  have h := single_le_sum (f := fun r : ℕ => (μ r : ℝ) ^ 2 / r)
    (s := Icc 1 z) (fun _ _ => by positivity) (left_mem_Icc.mpr hz)
  simpa using h

private lemma mass_eq (z : ℕ) :
    mass z = ∑ r ∈ Icc 1 z with Squarefree r, (r : ℝ)⁻¹ := by
  rw [mass, sum_filter]
  refine sum_congr rfl fun r _ => ?_
  by_cases h : Squarefree r
  · have hsq : (μ r : ℝ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree h
    rw [hsq, one_div, if_pos h]
  · simp [h]

private lemma mass_lower (z : ℕ) : Real.log ↑(z + 1) ≤ 2 * mass z := by
  let D := (Icc 1 z).filter Squarefree
  let B := Ioo 0 (z+1)
  let f := fun p : ℕ × ℕ => p.1 ^ 2 * p.2
  have cover : Icc 1 z ⊆ (B ×ˢ D).image f := by
    intro n hn
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
    obtain ⟨a,b,ha,hb,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hn₁
    have hab : b ^ 2 * a ≤ z := he.trans_le hn₂
    have ha' := (Nat.le_mul_of_pos_left a (pow_pos hb 2)).trans hab
    have hb' := (Nat.le_mul_of_pos_right (b ^ 2) ha).trans hab
    refine mem_image.mpr ⟨(b,a), mem_product.mpr ⟨mem_Ioo.mpr ⟨hb, ?_⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨ha, ha'⟩, hs⟩⟩, he⟩
    exact Nat.lt_succ_of_le ((Nat.le_self_pow (by decide : 2 ≠ 0) b).trans hb')
  have hb : (∑ b ∈ B, ((b : ℝ) ^ 2)⁻¹) ≤ 2 := by
    simpa [B] using (sum_Ioo_inv_sq_le (α := ℝ) 0 (z+1))
  calc
    _ ≤ (harmonic z : ℝ) := log_add_one_le_harmonic z
    _ = ∑ n ∈ Icc 1 z, (n : ℝ)⁻¹ := by simp [harmonic_eq_sum_Icc]
    _ ≤ ∑ n ∈ (B ×ˢ D).image f, (n : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg cover (fun _ _ _ => by positivity)
    _ ≤ ∑ p ∈ B ×ˢ D, (f p : ℝ)⁻¹ := sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ = (∑ b ∈ B, ((b : ℝ) ^ 2)⁻¹) * mass z := by
      rw [sum_product, mass_eq, sum_mul]
      simp only [f, D, Nat.cast_mul, Nat.cast_pow, mul_inv, mul_sum]
    _ ≤ 2 * mass z := mul_le_mul_of_nonneg_right hb (by unfold mass; positivity)

private lemma mu_sum (q : ℕ) :
    (∑ k ∈ q.divisors, (μ k : ℝ)) = if q = 1 then 1 else 0 := by
  have h : (∑ k ∈ q.divisors, μ k) = if q = 1 then 1 else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  exact_mod_cast h

private lemma cancel {l r z : ℕ} (hl : l ∈ Icc 1 z) (hr : r ∈ Icc 1 z) :
    (∑ d ∈ Icc 1 z with l ∣ d, if d ∣ r then (μ (r / d) : ℝ) else 0) =
      if r = l then 1 else 0 := by
  have hlp : 0 < l := (mem_Icc.mp hl).1
  have hrp : 0 < r := (mem_Icc.mp hr).1
  by_cases h : l ∣ r
  · obtain ⟨q, rfl⟩ := h
    have hq : q ≠ 0 := right_ne_zero_of_mul (Nat.ne_of_gt hrp)
    have he : ((Icc 1 z).filter fun d => l ∣ d).filter (fun d => d ∣ l*q) =
        q.divisors.image (fun k => l*k) := by
      ext d
      constructor
      · intro hd
        obtain ⟨h₁, h₂⟩ := mem_filter.mp hd
        obtain ⟨k, rfl⟩ := (mem_filter.mp h₁).2
        exact mem_image.mpr ⟨k, Nat.mem_divisors.mpr
          ⟨Nat.dvd_of_mul_dvd_mul_left hlp h₂, hq⟩, rfl⟩
      · intro hd
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hd
        have hdiv := mul_dvd_mul_left l (Nat.dvd_of_mem_divisors hk)
        have hle := (Nat.le_of_dvd hrp hdiv).trans (mem_Icc.mp hr).2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
          ⟨Nat.mul_pos hlp (Nat.pos_of_mem_divisors hk), hle⟩, dvd_mul_right _ _⟩, hdiv⟩
    rw [← sum_filter, he, sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hlp h)]
    simp only [Nat.mul_div_mul_left _ _ hlp]
    rw [Nat.sum_div_divisors q (fun k => (μ k : ℝ)), mu_sum]
    simp [Nat.mul_eq_left hlp.ne']
  · rw [if_neg (show r ≠ l from fun he => h (he ▸ dvd_refl l))]
    exact sum_eq_zero fun d hd => if_neg fun hd' => h ((mem_filter.mp hd).2.trans hd')

/-- The coefficient of d in the sieve is d times this quantity. -/
private noncomputable def coeff (z d : ℕ) : ℝ :=
  ∑ r ∈ Icc 1 z, if d ∣ r then (μ (r / d) : ℝ) * ((μ r : ℝ) / r) else 0

private lemma coeff_one (z : ℕ) : coeff z 1 = mass z := by
  simp [coeff, mass, sq, ← mul_div_assoc]

private lemma invert {z l : ℕ} (hl : l ∈ Icc 1 z) :
    (∑ d ∈ Icc 1 z with l ∣ d, coeff z d) = (μ l : ℝ) / l := by
  unfold coeff
  rw [sum_comm]
  calc
    _ = ∑ r ∈ Icc 1 z, (if r = l then (1 : ℝ) else 0) * ((μ r : ℝ) / r) := by
      refine sum_congr rfl fun r hr => ?_
      rw [← cancel hl hr, sum_mul]
      simp only [ite_mul, zero_mul]
    _ = _ := by simp [ite_mul, hl]

private lemma mu_abs (r : ℕ) : |(μ r : ℝ)| ≤ 1 := by
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := r))

private lemma coeff_bound (z d : ℕ) : |(d : ℝ) * coeff z d| ≤ z := by
  rw [coeff, mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _r ∈ Icc 1 z, (1 : ℝ) := by
      refine sum_le_sum fun r hr => ?_
      split_ifs with h
      · have hrp : 0 < r := (mem_Icc.mp hr).1
        have hr' : (0 : ℝ) < r := by exact_mod_cast hrp
        rw [abs_mul, abs_mul, abs_div, Nat.abs_cast, Nat.abs_cast]
        calc
          _ ≤ (r : ℝ) * (1 * (1 / r)) := by
            gcongr
            · exact Nat.le_of_dvd hrp h
            · exact mu_abs _
            · exact mu_abs _
          _ = 1 := by field_simp
      · simp
    _ = z := by simp

/-- The cutoff error for multiples is the difference of two remainders. -/
private lemma multiples (y x L : ℕ) (hL : 0 < L) :
    |(((Ioc y (y+x)).filter (fun m => L ∣ m)).card : ℝ) - x / (L : ℝ)| ≤ 1 := by
  let c := ((Ioc y (y+x)).filter (fun m => L ∣ m)).card
  have hc : y / L + c = (y+x) / L := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div, ← Nat.Ioc_filter_dvd_card_eq_div (y+x),
      ← Ioc_union_Ioc_eq_Ioc (Nat.zero_le y) (Nat.le_add_right y x), filter_union,
      card_union_of_disjoint]
    exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (Ioc_disjoint_Ioc_of_le le_rfl)
  have he : L * c + (y+x) % L = x + y % L := by
    have h := Nat.mod_add_div (y+x) L
    rw [← hc, mul_add] at h
    have hy := Nat.mod_add_div y L
    omega
  have he' : (L : ℝ) * c + ((y+x) % L : ℕ) = (x : ℝ) + (y % L : ℕ) := by
    exact_mod_cast he
  have h₁ : (((y+x) % L : ℕ) : ℝ) < L := by exact_mod_cast Nat.mod_lt (y+x) hL
  have h₂ : ((y % L : ℕ) : ℝ) < L := by exact_mod_cast Nat.mod_lt y hL
  have hp : (0 : ℝ) < L := by exact_mod_cast hL
  change |(c : ℝ) - x / (L : ℝ)| ≤ 1
  rw [← mul_le_mul_iff_right₀ hp, ← abs_of_pos hp, ← abs_mul, abs_of_pos hp, mul_sub,
    mul_div_cancel₀ _ hp.ne', mul_one, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (y % L),
    Nat.cast_nonneg (α := ℝ) ((y+x) % L)]

private noncomputable def weight (z d : ℕ) : ℝ := (d : ℝ) * coeff z d

private lemma pair_bound (y x z d e : ℕ) (hd : 0 < d) (he : 0 < e) :
    (∑ m ∈ Ioc y (y+x), if d ∣ m ∧ e ∣ m then weight z d * weight z e else 0) ≤
      x * ((d.gcd e : ℝ) * coeff z d * coeff z e) + (z : ℝ)^2 := by
  let L := d.lcm e
  have hL : 0 < L := Nat.lcm_pos hd he
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hg : (d.gcd e : ℝ) * L = (d : ℝ) * e := by exact_mod_cast Nat.gcd_mul_lcm d e
  let c := ((Ioc y (y+x)).filter (fun m => L ∣ m)).card
  have herr : |(c : ℝ) - x / (L : ℝ)| ≤ 1 := multiples y x L hL
  have hb : |weight z d| ≤ z := coeff_bound z d
  have hc : |weight z e| ≤ z := coeff_bound z e
  have herr' : ((c : ℝ) - x / (L : ℝ)) * (weight z d * weight z e) ≤ (z : ℝ)^2 := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul, sq]
    exact (mul_le_mul herr (mul_le_mul hb hc (abs_nonneg _) (by positivity))
      (by positivity) zero_le_one).trans (one_mul _).le
  have hmain : ((x : ℝ) / L) * (weight z d * weight z e) =
      x * ((d.gcd e : ℝ) * coeff z d * coeff z e) := by
    unfold weight
    field_simp
    linear_combination - (x : ℝ) * coeff z d * coeff z e * hg
  simp only [← Nat.lcm_dvd_iff, ← sum_filter, sum_const, nsmul_eq_mul]
  rw [sub_mul, hmain] at herr'
  exact (sub_le_iff_le_add'.mp herr')

private noncomputable def score (z m : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 z, if d ∣ m then weight z d else 0

private lemma expand (z m : ℕ) :
    score z m ^ 2 = ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z,
      if d ∣ m ∧ e ∣ m then weight z d * weight z e else 0 := by
  rw [score, sq, sum_mul]
  simp_rw [mul_sum]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  by_cases hd : d ∣ m <;> simp [hd]

private lemma score_prime {z p : ℕ} (hz : 1 ≤ z) (hp : p.Prime) (h : z < p) :
    score z p = mass z := by
  unfold score
  rw [sum_eq_single_of_mem 1 (left_mem_Icc.mpr hz)]
  · simp [weight, coeff_one]
  · intro d hd hne
    exact if_neg (fun hdv => h.not_ge
      (((Nat.dvd_prime hp).mp hdv).resolve_left hne ▸ (mem_Icc.mp hd).2 : p ≤ z))

private lemma gcd_sum {z d e : ℕ} (hd : d ∈ Icc 1 z) (he : e ∈ Icc 1 z) :
    (d.gcd e : ℝ) = ∑ l ∈ Icc 1 z with l ∣ d ∧ l ∣ e, (l.totient : ℝ) := by
  have hp : 0 < d.gcd e := Nat.gcd_pos_of_pos_left e (mem_Icc.mp hd).1
  have hb := (Nat.le_of_dvd (show 0 < e from (mem_Icc.mp he).1)
    (Nat.gcd_dvd_right d e)).trans (mem_Icc.mp he).2
  have h : (Icc 1 z).filter (fun l => l ∣ d ∧ l ∣ e) = (d.gcd e).divisors := by
    ext l
    rw [mem_filter, ← Nat.dvd_gcd_iff, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2, hp.ne'⟩, fun h => ⟨mem_Icc.mpr
      ⟨Nat.pos_of_dvd_of_pos h.1 hp, (Nat.le_of_dvd hp h.1).trans hb⟩, h.1⟩⟩
  rw [h, ← Nat.cast_sum, Nat.sum_totient]

private lemma diagonal (z : ℕ) :
    (∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, (d.gcd e : ℝ) * coeff z d * coeff z e) ≤
      mass z := by
  calc
    _ = ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, ∑ l ∈ Icc 1 z,
        if l ∣ d ∧ l ∣ e then (l.totient : ℝ) * coeff z d * coeff z e else 0 := by
      refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
      rw [gcd_sum hd he, sum_mul, sum_mul, sum_filter]
    _ = ∑ l ∈ Icc 1 z, ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z,
        if l ∣ d ∧ l ∣ e then (l.totient : ℝ) * coeff z d * coeff z e else 0 := by
      rw [eq_comm, sum_comm, sum_congr rfl fun _ _ => sum_comm]
    _ = ∑ l ∈ Icc 1 z, (l.totient : ℝ) *
        (∑ d ∈ Icc 1 z with l ∣ d, coeff z d)^2 := by
      simp_rw [sq, sum_mul, mul_sum, sum_filter, ite_sum_zero, ← ite_and, mul_assoc]
    _ ≤ mass z := by
      refine sum_le_sum fun l hl => ?_
      rw [invert hl]
      have hp : (0 : ℝ) < l := by exact_mod_cast (show 0 < l from (mem_Icc.mp hl).1)
      calc
        _ ≤ (l : ℝ) * ((μ l : ℝ) / l)^2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le l) (sq_nonneg _)
        _ = _ := by field_simp

private lemma second_moment (y x z : ℕ) :
    (∑ m ∈ Ioc y (y+x), score z m ^ 2) ≤ x * mass z + (z : ℝ)^4 := by
  calc
    _ = ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, ∑ m ∈ Ioc y (y+x),
        if d ∣ m ∧ e ∣ m then weight z d * weight z e else 0 := by
      simp_rw [expand]
      rw [sum_comm, sum_congr rfl fun _ _ => sum_comm]
    _ ≤ ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z,
        (x * ((d.gcd e : ℝ) * coeff z d * coeff z e) + (z : ℝ)^2) :=
      sum_le_sum fun d hd => sum_le_sum fun e he =>
        pair_bound y x z d e (mem_Icc.mp hd).1 (mem_Icc.mp he).1
    _ = x * (∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, (d.gcd e : ℝ) * coeff z d * coeff z e) +
        (z : ℝ)^4 := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.card_Icc,
        Nat.add_sub_cancel]
      ring
    _ ≤ _ := by gcongr; exact diagonal z

private def large (y x z : ℕ) : Finset ℕ :=
  (Ioc y (y+x)).filter fun p => p.Prime ∧ z < p

private lemma sift (y x z : ℕ) (hz : 1 ≤ z) (hzx : z ^ 4 ≤ x) :
    ((large y x z).card : ℝ) * mass z ≤ 2 * x := by
  have hm := one_le_mass hz
  have hm' : 0 < mass z := by linarith
  apply le_of_mul_le_mul_right _ hm'
  calc
    _ = ∑ _p ∈ large y x z, mass z ^ 2 := by rw [sum_const, nsmul_eq_mul]; ring
    _ = ∑ p ∈ large y x z, score z p ^ 2 := by
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨_, h₁, h₂⟩ := mem_filter.mp hp
      rw [score_prime hz h₁ h₂]
    _ ≤ ∑ m ∈ Ioc y (y+x), score z m ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    _ ≤ x * mass z + (z : ℝ)^4 := second_moment y x z
    _ ≤ 2 * x * mass z := by
      have h : (z : ℝ)^4 ≤ x := by exact_mod_cast hzx
      linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) x)]

private lemma count_large (x y z : ℕ) (hx : 100 ≤ x) (hz : 1 ≤ z)
    (hzx : z ^ 4 ≤ x) (hxt : x < (z+1)^4) :
    (large y x z).card ≤ 32 * x.primeCounting := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hl : Real.log x ≤ 8 * mass z := by
    have ht : (x : ℝ) ≤ ((↑(z+1) : ℝ))^4 := by exact_mod_cast hxt.le
    have h := Real.log_le_log hx' ht
    rw [Real.log_pow] at h
    norm_num at h
    have hm := mass_lower z
    push_cast at hm
    linarith
  have hm : 0 < mass z := lt_of_lt_of_le zero_lt_one (one_le_mass hz)
  have bound : ((large y x z).card : ℝ) ≤ 32 * (x.primeCounting : ℝ) := by
    apply le_of_mul_le_mul_right _ hm
    have hp := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) x.primeCounting)
    linarith only [sift y x z hz hzx, chebyshev_bound x hx, hp]
  exact_mod_cast bound

private lemma count_all (x n z : ℕ) (hn : x ≤ n) (hz : z ≤ x) :
    ((Icc 1 x).filter fun a => (n-a).Prime).card ≤
      x.primeCounting + (large (n-1-x) x z).card := by
  let A := (Icc 1 x).filter fun a => (n-a).Prime
  let f := fun a : ℕ => n-a
  have hi : Set.InjOn f (A : Set ℕ) := by
    intro a ha b hb he
    have ha' := (mem_Icc.mp (mem_filter.mp ha).1).2
    have hb' := (mem_Icc.mp (mem_filter.mp hb).1).2
    unfold f at he
    omega
  have hs : A.image f ⊆ x.primesLE ∪ large (n-1-x) x z := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    obtain ⟨ha', hpa⟩ := mem_filter.mp ha
    obtain ⟨ha₁, ha₂⟩ := mem_Icc.mp ha'
    change n-a ∈ _
    by_cases h : n-a ≤ z
    · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨h.trans hz, hpa⟩)
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem_Ioc.mpr (by omega), hpa, lt_of_not_ge h⟩)
  calc
    A.card = (A.image f).card := (card_image_of_injOn hi).symm
    _ ≤ _ := (card_le_card hs).trans ((card_union_le _ _).trans (by
      rw [Nat.primesLE_card_eq_primeCounting]))

end IntervalSieve428

open IntervalSieve428

theorem OMA.solution : OMA.R_Erdos428_erdos_428_R2.H2 := by
  refine ⟨33, 100, by decide, ?_⟩
  intro x hx n hn
  let z := x.sqrt.sqrt
  have hz : 1 ≤ z := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (by omega))
  have hz' : z ≤ x := (Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _)
  have hzx : z^4 ≤ x := by
    rw [show 4 = 2 * 2 from rfl, pow_mul]
    exact Nat.le_sqrt'.mp (Nat.sqrt_le' _)
  have hxt : x < (z+1)^4 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul]
    exact Nat.sqrt_lt'.mp (Nat.lt_succ_sqrt' _)
  have h₁ := count_all x n z hn hz'
  have h₂ := count_large x (n-1-x) z hx hz hzx hxt
  omega
