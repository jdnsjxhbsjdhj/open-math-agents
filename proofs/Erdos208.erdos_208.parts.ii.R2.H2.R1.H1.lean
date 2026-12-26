import OMAReductions.R_Erdos208_erdos_208_parts_ii_R2_H2_R1

/-! Uniform finite square sieve with a summable tail. -/
open Finset Filter
open scoped Classical Topology
namespace WindowSieve

def kept (s : Finset ℕ) (x y : ℕ) :=
  (Ioc x y).filter fun n => ∀ p ∈ s, ¬ p * p ∣ n

noncomputable def D (s : Finset ℕ) := ∏ p ∈ s, (1 - 1 / (p : ℝ)^2)

lemma factor (p : ℕ) (hp : p.Prime) : 0 < 1 - 1 / (p : ℝ)^2 := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith))

lemma density (s : Finset ℕ) :
    1 ≤ D (s.filter Nat.Prime) * (Real.pi ^ 2 / 6) := by
  let f : ℕ →* ℝ := {
    toFun := fun n => 1 / (n : ℝ)^2
    map_one' := by norm_num
    map_mul' := by intro a b; simp [mul_pow, mul_comm] }
  have hf : HasSum f (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have hd : 0 < D (s.filter Nat.Prime) :=
    prod_pos fun p hp => factor p (mem_filter.mp hp).2
  have h := EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers hf.summable s
  rw [prod_inv_distrib] at h
  have b := Summable.tsum_subtype_le f (Nat.factoredNumbers s)
    (fun n => show 0 ≤ 1 / (n : ℝ)^2 by positivity) hf.summable
  rw [hf.tsum_eq, ← h] at b
  rw [mul_comm, ← div_le_iff₀ hd, one_div]
  exact b

lemma multiples (s : Finset ℕ) (p x y : ℕ) (hp : p.Prime) (hn : p ∉ s)
    (hs : ∀ q ∈ s, Nat.Prime q) :
    #(kept s (x / (p*p)) (y / (p*p))) =
      #((kept s x y).filter fun n => p*p ∣ n) := by
  have h := Nat.mul_pos hp.pos hp.pos
  have eq (n : ℕ) : n ∈ kept s (x / (p*p)) (y / (p*p)) ↔
      n * (p*p) ∈ kept s x y := by
    simp only [kept, mem_filter, mem_Ioc, Nat.div_lt_iff_lt_mul h, Nat.le_div_iff_mul_le h]
    refine and_congr_right fun _ => forall_congr' fun q => forall_congr' fun hq => ?_
    have c := (Nat.coprime_primes (hs q hq) hp).mpr (by rintro rfl; contradiction)
    have cc := (c.mul_left c)
    exact not_congr ⟨fun d => dvd_mul_of_dvd_left d _, (cc.mul_right cc).dvd_of_dvd_mul_right⟩
  apply card_bij (fun n _ => n * (p*p))
  · exact fun n hn' => mem_filter.mpr ⟨(eq n).mp hn', dvd_mul_left _ _⟩
  · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_right h he
  · intro n hn'
    obtain ⟨a, k, rfl⟩ := mem_filter.mp hn'
    rw [mul_comm] at a
    exact ⟨k, (eq k).mpr a, mul_comm .. ⟩

lemma rounding (x d : ℕ) (hd : 0 < d) :
    (↑(x/d) : ℝ) ≤ x / (d : ℝ) ∧ x / (d : ℝ) < ↑(x/d) + 1 := by
  have h : (0 : ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ h, div_lt_iff₀ h, add_mul, one_mul]
  constructor
  · exact_mod_cast Nat.div_mul_le_self x d
  · exact_mod_cast Nat.lt_div_mul_add (a := x) hd

lemma discrepancy (s : Finset ℕ) (hs : ∀ q ∈ s, Nat.Prime q) :
    ∃ C : ℝ, ∀ x y : ℕ, x ≤ y →
      |(#(kept s x y) : ℝ) - D s * (y - (x : ℝ))| ≤ C := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun x y h => ?_⟩
    simp [kept, D, Nat.card_Ioc, Nat.cast_sub h]
  | @insert p s hn ih =>
    have hp := hs p (mem_insert_self ..)
    have ht : ∀ q ∈ s, Nat.Prime q := fun q h => hs q (mem_insert_of_mem h)
    obtain ⟨C, hc⟩ := ih ht
    refine ⟨2*C + D s, fun x y h => ?_⟩
    have split : #(kept s (x/(p*p)) (y/(p*p))) + #(kept (insert p s) x y) =
        #(kept s x y) := by
      rw [multiples s p x y hp hn ht]
      have e : kept (insert p s) x y = (kept s x y).filter (fun n => ¬ p*p ∣ n) := by
        ext n
        simp [kept, and_assoc, and_comm, and_left_comm]
      rw [e, card_filter_add_card_filter_not]
    have a := abs_le.mp (hc x y h)
    have b := abs_le.mp (hc (x/(p*p)) (y/(p*p)) (Nat.div_le_div_right h))
    have d : 0 < D s := prod_pos fun q hq => factor q (ht q hq)
    have r (n : ℕ) := rounding n _ (Nat.mul_pos hp.pos hp.pos)
    simp only [Nat.cast_mul, ← sq (p : ℝ), div_eq_mul_inv] at r
    have u := mul_le_mul_of_nonneg_left (r x).1 d.le
    have v := mul_le_mul_of_nonneg_left (r y).1 d.le
    have w := mul_lt_mul_of_pos_left (r x).2 d
    have z := mul_lt_mul_of_pos_left (r y).2 d
    have e : D (insert p s) = (1 - 1 / (p : ℝ)^2) * D s := prod_insert hn
    have sp := congrArg Nat.cast (α := ℕ) (β := ℝ) split
    rw [Nat.cast_add] at sp
    rw [e, one_div, abs_le]
    constructor <;> linarith

def hits (x h p : ℕ) := (Ioc x (x+h)).filter fun n => p*p ∣ n

lemma hit_bound (x h p : ℕ) (hp : p.Prime) (ph : p*p ≤ h) :
    (#(hits x h p) : ℝ) ≤ 2 * h * (1 / (p : ℝ)^2) := by
  have e := multiples ∅ p x (x+h) hp (by simp) (by simp)
  simp only [kept, notMem_empty, false_implies, implies_true, filter_true, Nat.card_Ioc] at e
  unfold hits
  rw [← e, Nat.cast_sub (Nat.div_le_div_right (Nat.le_add_right x h))]
  have d := Nat.mul_pos hp.pos hp.pos
  have a := (rounding x _ d).2
  have b := (rounding (x+h) _ d).1
  have c : (1 : ℝ) ≤ h / ((p*p : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast ph
  rw [Nat.cast_add, add_div] at b
  simp only [Nat.cast_mul, ← sq (p : ℝ), div_eq_mul_inv] at a b c ⊢
  linarith

lemma growth : Tendsto (fun x : ℕ => Real.log x / Real.log (Real.log x)) atTop atTop := by
  have t := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have u : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
    exact div_pos (Real.log_pos hy) (by linarith)
  simpa [Function.comp_def] using (tendsto_inv_nhdsGT_zero.comp u).comp t

noncomputable def survivors (x h : ℕ) := (Icc 1 h).filter fun a =>
  ∀ p : ℕ, p.Prime → p*p ≤ h → ¬ p*p ∣ x+a

lemma estimate (ε : ℝ) (he : 0 < ε) :
    ∃ d C : ℝ, 1 ≤ d * (Real.pi ^ 2 / 6) ∧ ∀ x h : ℕ,
      d * h - C - 2 * h * ε ≤ (#(survivors x h) : ℝ) := by
  obtain ⟨s, hs⟩ := summable_iff_vanishing.mp hasSum_zeta_two.summable
    (Set.Iio ε) (gt_mem_nhds he)
  let S := s.filter Nat.Prime
  obtain ⟨C, hc⟩ := discrepancy S (fun _ h => (mem_filter.mp h).2)
  refine ⟨D S, C, density s, fun x h => ?_⟩
  let T := (range (h+1)).filter fun p => p.Prime ∧ p*p ≤ h ∧ p ∉ s
  have tail : ∑ p ∈ T, 1 / (p : ℝ)^2 ≤ ε :=
    le_of_lt (hs T (disjoint_left.mpr fun _ hp => (mem_filter.mp hp).2.2.2))
  have ub : (#(T.biUnion (hits x h)) : ℝ) ≤ 2 * h * ε := by
    calc
      _ ≤ ((∑ p ∈ T, #(hits x h p) : ℕ) : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ p ∈ T, 2 * h * (1 / (p : ℝ)^2) := by
        rw [Nat.cast_sum]
        exact sum_le_sum fun p hp => hit_bound x h p (mem_filter.mp hp).2.1
          (mem_filter.mp hp).2.2.1
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left tail (by positivity)
  have sub : kept S x (x+h) ⊆ ((survivors x h).image (x + ·)) ∪ T.biUnion (hits x h) := by
    intro n hn
    obtain ⟨mem, good⟩ := mem_filter.mp hn
    obtain ⟨lo, hi⟩ := mem_Ioc.mp mem
    apply mem_union.mpr
    by_cases k : n ∈ T.biUnion (hits x h)
    · exact Or.inr k
    left
    refine mem_image.mpr ⟨n-x, mem_filter.mpr ⟨mem_Icc.mpr (by omega), ?_⟩, by omega⟩
    intro p hp ph bad
    rw [Nat.add_sub_of_le lo.le] at bad
    by_cases ps : p ∈ s
    · exact good p (mem_filter.mpr ⟨ps, hp⟩) bad
    have pl := Nat.le_mul_of_pos_right p hp.pos
    exact k (mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), hp, ph, ps⟩,
      mem_filter.mpr ⟨mem, bad⟩⟩)
  have b : #(kept S x (x+h)) ≤ #(survivors x h) + #(T.biUnion (hits x h)) :=
    (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right card_image_le _))
  have a := (abs_le.mp (hc x (x+h) (by omega))).1
  rw [Nat.cast_add, add_sub_cancel_left] at a
  have br := Nat.cast_le (α := ℝ) |>.mpr b
  rw [Nat.cast_add] at br
  linarith
end WindowSieve

open WindowSieve

theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_ii_R2_H2_R1.H1 := by
  intro j
  let a := 1 + 1 / ((j : ℝ) + 1)
  let b := 1 + 1 / (2 * ((j : ℝ) + 1))
  let A := a * (Real.pi ^ 2 / 6)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hA : 0 < A := by unfold A; positivity
  have gap : b < a := by
    unfold a b
    exact add_lt_add_right (one_div_lt_one_div_of_lt (by positivity) (by linarith)) _
  let ε := (a-b) / (4*A)
  have he : 0 < ε := div_pos (sub_pos.mpr gap) (by positivity)
  obtain ⟨d, C, hd, bound⟩ := estimate ε he
  let r := d - 2*ε
  have slope : b < r*A := by
    have h : a ≤ d*A := by unfold A; nlinarith [mul_le_mul_of_nonneg_left hd ha.le]
    have e : ε * (4*A) = a-b := div_mul_cancel₀ _ (by positivity)
    unfold r
    linarith
  have hr : 0 < r := pos_of_mul_pos_left (hb.trans slope) hA.le
  apply eventually_atTop.1
  filter_upwards [growth.eventually (eventually_gt_atTop ((C+r)/(r*A-b)))] with x hx
  let t := Real.log x / Real.log (Real.log x)
  have ht : C+r < t*(r*A-b) := (div_lt_iff₀ (sub_pos.mpr slope)).mp hx
  change b * Real.log x / Real.log (Real.log x) <
    (↑(survivors x ⌊A * Real.log x / Real.log (Real.log x)⌋₊).card : ℝ)
  rw [mul_div_assoc, mul_div_assoc]
  apply lt_of_lt_of_le _ (bound x ⌊A*t⌋₊)
  have f := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (A*t)) hr
  change b*t < _
  unfold r at ht f
  linarith
