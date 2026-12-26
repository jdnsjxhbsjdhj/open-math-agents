import OMAReductions.R_Erdos208_erdos_208_parts_ii_R1_H2_R1

/-! A uniform finite sieve for prime squares in a translated interval. -/
open Real Filter Finset Topology

namespace SmallSieve

noncomputable def sift (x n d : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (Ioc x (x+n)).filter fun y => d ∣ y ∧ ∀ p ∈ P, ¬ p*p ∣ y

lemma quotient (x d : ℕ) (hd : 0 < d) :
    (↑(x/d) : ℝ) ≤ (x : ℝ) / d ∧ (x : ℝ) / d < ↑(x/d) + 1 := by
  have h : (0 : ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ h, div_lt_iff₀ h]
  constructor
  · exact_mod_cast Nat.div_mul_le_self x d
  · exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (x/d))

lemma base (x n d : ℕ) (hd : 0 < d) :
    |((sift x n d ∅).card : ℝ) - n / (d : ℝ)| ≤ 1 := by
  have eq : sift x n d ∅ = (Ioc (x/d) ((x+n)/d)).image (fun m => m*d) := by
    ext y
    simp only [sift, mem_filter, mem_Ioc, notMem_empty, false_implies, implies_true,
      and_true, mem_image, Nat.div_lt_iff_lt_mul hd, Nat.le_div_iff_mul_le hd]
    constructor
    · rintro ⟨h, m, rfl⟩
      exact ⟨m, by simpa [mul_comm] using h, mul_comm _ _⟩
    · rintro ⟨m, h, rfl⟩
      exact ⟨h, dvd_mul_left _ _⟩
  rw [eq, card_image_of_injective _ (mul_left_injective₀ hd.ne'), Nat.card_Ioc,
    Nat.cast_sub (Nat.div_le_div_right (Nat.le_add_right x n))]
  have a := quotient x d hd
  have b := quotient (x+n) d hd
  rw [Nat.cast_add, add_div] at b
  rw [abs_le]
  constructor <;> linarith

noncomputable def density (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - 1 / (p : ℝ)^2)

lemma estimate (x n : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (d : ℕ) (hd : 0 < d) (hc : ∀ p ∈ P, d.Coprime p) :
    |((sift x n d P).card : ℝ) - n / (d : ℝ) * density P| ≤ 2 ^ P.card := by
  induction P using Finset.induction_on generalizing d with
  | empty => simpa [density] using base x n d hd
  | @insert p P h ih =>
    have pp := hp p (mem_insert_self _ _)
    have cp := hc p (mem_insert_self _ _)
    have pr : ∀ q ∈ P, Nat.Prime q := fun q hq => hp q (mem_insert_of_mem hq)
    have c : ∀ q ∈ P, d.Coprime q := fun q hq => hc q (mem_insert_of_mem hq)
    have a := ih pr d hd c
    have b := ih pr (d*(p*p)) (by have := pp.pos; positivity) (by
      intro q hq
      have pq := (Nat.coprime_primes pp (pr q hq)).mpr (by rintro rfl; contradiction)
      exact (c q hq).mul_left (pq.mul_left pq))
    have split := card_filter_add_card_filter_not (s := sift x n d P) (fun y => p*p ∣ y)
    have e : (sift x n d P).filter (fun y => p*p ∣ y) = sift x n (d*(p*p)) P := by
      ext y
      simp only [sift, mem_filter]
      exact ⟨fun ⟨⟨i,u,v⟩,w⟩ => ⟨i, (cp.mul_right cp).mul_dvd_of_dvd_of_dvd u w,v⟩,
        fun ⟨i,u,v⟩ => ⟨⟨i,dvd_trans (dvd_mul_right _ _) u,v⟩,dvd_trans (dvd_mul_left _ _) u⟩⟩
    have f : (sift x n d P).filter (fun y => ¬p*p ∣ y) = sift x n d (insert p P) := by
      ext y
      simp [sift, and_assoc, and_left_comm, and_comm]
    rw [e, f] at split
    have eq := congrArg (Nat.cast : ℕ → ℝ) split
    rw [Nat.cast_add] at eq
    rw [density, prod_insert h, card_insert_of_notMem h, pow_succ (2:ℝ) P.card]
    rw [abs_le] at a b ⊢
    unfold density at a b
    simp only [Nat.cast_mul, div_eq_mul_inv, mul_inv, sq] at a b ⊢
    constructor <;> linarith [a.1,a.2,b.1,b.2]

noncomputable def rate (m : ℕ) : ℝ :=
  density m.primesBelow - (π^2/6 - ∑ p ∈ range m, 1 / (p : ℝ)^2)

lemma limit : Tendsto rate atTop (𝓝 ((π^2/6)⁻¹)) := by
  let f : ℕ →*₀ ℝ :=
    { toFun := fun n => 1 / (n : ℝ)^2
      map_zero' := by simp
      map_one' := by simp
      map_mul' := by intros; simp [mul_pow, one_div, mul_comm] }
  have hf : HasSum (fun n => f n) (π^2/6) := hasSum_zeta_two
  have h := EulerProduct.eulerProduct_completely_multiplicative (f := f) hf.summable.norm
  rw [hf.tsum_eq] at h
  have a := h.inv₀ (by positivity)
  have b := (tendsto_const_nhds (x := π^2/6)).sub hasSum_zeta_two.tendsto_sum_nat
  unfold rate
  simpa [density, f, Finset.prod_inv_distrib] using a.sub b

lemma sieve (x n m : ℕ) (hm : 0 < m) :
    ∃ S : Finset ℕ, n * rate m - 2 ^ m.primesBelow.card - (n.sqrt + 1 : ℝ) ≤ (S.card : ℝ) ∧
      ∀ y ∈ S, y ∈ Ioc x (x+n) ∧ ∀ p : ℕ, p.Prime → p*p ≤ n → ¬p*p ∣ y := by
  let A := sift x n 1 m.primesBelow
  let Q := range (n.sqrt+1) \ range m
  let B := Q.biUnion fun p => sift x n (p*p) ∅
  refine ⟨A \ B, ?_, ?_⟩
  · have a := (abs_le.mp (estimate x n m.primesBelow
      (fun p hp => (Nat.mem_primesBelow.mp hp).2) 1 (by decide)
      (fun _ _ => Nat.coprime_one_left _))).1
    simp only [Nat.cast_one, div_one] at a
    have t : ∑ p ∈ Q, 1 / (p : ℝ)^2 ≤ π^2/6 - ∑ p ∈ range m, 1 / (p : ℝ)^2 := by
      rw [le_sub_iff_add_le, ← sum_union (show Disjoint Q (range m) from sdiff_disjoint)]
      exact (hasSum_zeta_two.summable.sum_le_tsum _ (fun i _ => by positivity)).trans_eq hasSum_zeta_two.tsum_eq
    have b : (B.card : ℝ) ≤ n * (π^2/6 - ∑ p ∈ range m, 1 / (p : ℝ)^2) + (n.sqrt + 1 : ℝ) := by
      calc
        _ ≤ ∑ p ∈ Q, ((sift x n (p*p) ∅).card : ℝ) := by
          exact_mod_cast (card_biUnion_le (s := Q) (t := fun p => sift x n (p*p) ∅))
        _ ≤ ∑ p ∈ Q, ((n : ℝ) * (1 / (p : ℝ)^2) + 1) := by
          apply sum_le_sum
          intro p hp
          have pos : 0 < p := hm.trans_le (le_of_not_gt (fun h => (mem_sdiff.mp hp).2 (mem_range.mpr h)))
          have u := (abs_le.mp (base x n (p*p) (by positivity))).2
          rw [Nat.cast_mul] at u
          rw [sq, ← mul_div_assoc, mul_one]
          linarith
        _ ≤ _ := by
          rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
          refine add_le_add (mul_le_mul_of_nonneg_left t (by positivity)) ?_
          have v : Q.card ≤ n.sqrt+1 := (card_le_card sdiff_subset).trans_eq (card_range _)
          exact_mod_cast v
    have c : (A.card : ℝ) ≤ ((A \ B).card : ℝ) + B.card := by
      exact_mod_cast (show A.card ≤ (A \ B).card + B.card by
        have := card_le_card (show A ⊆ (A \ B) ∪ B by grind)
        exact this.trans (card_union_le _ _))
    unfold rate
    change -(2:ℝ)^m.primesBelow.card ≤ (A.card : ℝ) - _ at a
    linarith
  · intro y hy
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hy
    obtain ⟨i,_,h⟩ := mem_filter.mp ha
    refine ⟨i, fun p pp le dvd => ?_⟩
    by_cases lt : p < m
    · exact h p (Nat.mem_primesBelow.mpr ⟨lt,pp⟩) dvd
    apply hb
    exact mem_biUnion.mpr ⟨p, mem_sdiff.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_sqrt.mpr le)), fun u => lt (mem_range.mp u)⟩, mem_filter.mpr ⟨i,dvd,by simp⟩⟩

lemma growth : Tendsto (fun x : ℕ => log (x : ℝ) / log (log (x : ℝ))) atTop atTop := by
  have h : Tendsto (fun y : ℝ => log y / y) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨isLittleO_log_id_atTop.tendsto_div_nhds_zero, ?_⟩
    filter_upwards [eventually_gt_atTop (1:ℝ)] with y hy
    exact div_pos (log_pos hy) (by linarith)
  simpa [Function.comp_def] using (tendsto_inv_nhdsGT_zero.comp h).comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

lemma absorb (A B r C : ℝ) (ha : 0 < A) (hr : 0 < r) (h : B < A*r) :
    ∀ᶠ t : ℝ in atTop, B*t < (⌊A*t⌋₊ : ℝ)*r - C - ((Nat.sqrt ⌊A*t⌋₊ : ℝ)+1) := by
  let D := A / (A*r-B)
  have hd : 0 < D := div_pos ha (sub_pos.mpr h)
  have de : D*(A*r-B) = A := div_mul_cancel₀ _ (sub_pos.mpr h).ne'
  filter_upwards [eventually_gt_atTop ((D^2 + 2*D*(r+C+1))/A), eventually_ge_atTop (0:ℝ)]
    with t ht ht0
  rw [div_lt_iff₀ ha] at ht
  let n := ⌊A*t⌋₊
  have lo : A*t < (n : ℝ)+1 := Nat.lt_floor_add_one _
  have hi : (n : ℝ) ≤ A*t := Nat.floor_le (mul_nonneg ha.le ht0)
  have sqr : (n.sqrt : ℝ)*(n.sqrt : ℝ) ≤ n := by exact_mod_cast Nat.sqrt_le n
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*D by positivity)
  change 2*D*(B*t) < 2*D*((n : ℝ)*r-C-((n.sqrt : ℝ)+1))
  linarith only [mul_lt_mul_of_pos_left lo (mul_pos hd hr), congrArg (fun z : ℝ => z*t) de,
    ht, hi, sqr, sq_nonneg ((n.sqrt : ℝ)-D)]

end SmallSieve

open SmallSieve

theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_ii_R1_H2_R1.H1 := by
  intro k hk
  have kp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let A := (1 + 1 / (k : ℝ)) * (π^2/6)
  let B := 1 + 1 / (2 * (k : ℝ))
  have ha : 0 < A := by unfold A; positivity
  have gap : B / A < (π^2/6)⁻¹ := by
    rw [div_lt_iff₀ ha, mul_comm]
    unfold A B
    rw [mul_assoc, mul_inv_cancel₀ (by positivity : π^2/6 ≠ 0), mul_one]
    exact add_lt_add_right (one_div_lt_one_div_of_lt kp (by linarith)) _
  obtain ⟨m, h, hm⟩ := ((SmallSieve.limit.eventually (lt_mem_nhds gap)).and
    (eventually_gt_atTop 0)).exists
  have h' : B / A < rate m := h
  have hr : 0 < rate m := lt_trans (by unfold B; positivity) h'
  have g : B < A * rate m := by rw [mul_comm]; exact (div_lt_iff₀ ha).mp h'
  obtain ⟨N, hN⟩ := eventually_atTop.1 (growth.eventually
    (absorb A B (rate m) (2 ^ m.primesBelow.card) ha hr g))
  refine ⟨N, fun x hx => ?_⟩
  obtain ⟨S, lo, good⟩ := sieve x ⌊A * (log (x : ℝ) / log (log (x : ℝ)))⌋₊ m hm
  exact ⟨S, (hN x hx).trans_le lo, good⟩
