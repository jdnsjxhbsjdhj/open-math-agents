import OMAReductions.R_Erdos1053_erdos_1053_variants_guy_R1_H3_R3

/-! Limits of bounded products of odd square prime-power abundancy indices. -/

open Filter Topology ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace IndexGap

private def Good (u : Ultrafilter ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ a b : ℕ, Odd a ∧ 0 < b ∧ Tendsto f u (𝓝 ((a : ℝ) / b)) ∧
    (Odd b → ∀ᶠ i in u, f i ≥ (a : ℝ) / b)

private theorem constantGood (u : Ultrafilter ℕ) (f : ℕ → ℝ) (a b : ℕ)
    (ha : Odd a) (hb : 0 < b) (h : ∀ᶠ i in u, f i = (a : ℝ) / b) : Good u f :=
  ⟨a, b, ha, hb, tendsto_const_nhds.congr' (EventuallyEq.symm h), fun _ => h.mono fun _ hi => hi.ge⟩

private theorem splitNat (u : Ultrafilter ℕ) (f : ℕ → ℕ) :
    (∃ n, ∀ᶠ i in u, f i = n) ∨ Tendsto f u atTop := by
  refine or_iff_not_imp_left.mpr fun h => tendsto_atTop.2 fun b => ?_
  induction b with
  | zero => exact Eventually.of_forall fun _ => Nat.zero_le _
  | succ b ih =>
    have hn : ∀ᶠ i in u, f i ≠ b :=
      not_frequently.mp fun hf => h ⟨b, Ultrafilter.frequently_iff_eventually.mp hf⟩
    filter_upwards [ih, hn] with i hi hne using by omega

private noncomputable def F (p e : ℕ) : ℝ :=
  (σ 1 (p^e) : ℝ) / (p : ℝ)^e

private theorem formula (p e : ℕ) (hp : p.Prime) :
    F p e = (1 - ((p : ℝ)^(e+1))⁻¹) / (1 - (p : ℝ)⁻¹) := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have h0 : (p : ℝ) ≠ 0 := by linarith
  have h1 : (1 : ℝ) - (p : ℝ)⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ h).ne'
  unfold F
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  have hg := geom_sum_mul (p : ℝ) (e+1)
  rw [pow_succ] at hg ⊢
  have hm : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  linear_combination hg

private theorem factorGood (u : Ultrafilter ℕ) (p e : ℕ → ℕ)
    (h : ∀ᶠ i in u, (p i).Prime ∧ Odd (p i) ∧ Even (e i)) :
    Good u (fun i => F (p i) (e i)) := by
  rcases splitNat u p with ⟨q, hq⟩ | hp
  · have hh := h.and hq
    obtain ⟨i, ⟨hi, ho, _⟩, he⟩ := hh.exists
    rw [he] at hi ho
    rcases splitNat u e with ⟨d, hd⟩ | hd
    · obtain ⟨j, hj, hj'⟩ := (h.and hd).exists
      have hev : Even d := hj' ▸ hj.2.2
      apply constantGood u _ (σ 1 (q^d)) (q^d) _ (pow_pos hi.pos _)
      · filter_upwards [hq, hd] with l hl hl' using by simp [F, hl, hl']
      · rw [sigma_one_apply_prime_pow hi, odd_sum_iff_odd_card_odd,
          filter_true_of_mem (fun j _ => ho.pow), card_range]
        exact hev.add_one
    · have ht : 1 < (q : ℝ) := by exact_mod_cast hi.one_lt
      have hq0 : (q : ℝ) ≠ 0 := by linarith
      have hn : (1 : ℝ) - (q : ℝ)⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ ht).ne'
      refine ⟨q, q-1, ho, by have := hi.one_lt; omega, ?_, ?_⟩
      · have ht' : Tendsto (fun i => e i + 1) u atTop :=
          tendsto_atTop_mono (fun i => Nat.le_succ (e i)) hd
        have hz : Tendsto (fun i => ((q : ℝ)^(e i+1))⁻¹) u (𝓝 0) :=
          tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt ht).comp ht')
        rw [show (q : ℝ) / ↑(q-1) = (1-0) / (1 - (q : ℝ)⁻¹) by
          rw [Nat.cast_sub hi.one_lt.le, Nat.cast_one]
          have : (q : ℝ) - 1 ≠ 0 := by linarith
          field_simp
          ring]
        apply ((tendsto_const_nhds.sub hz).div tendsto_const_nhds hn).congr'
        filter_upwards [hq] with j hj
        simp [hj, formula q _ hi]
      · intro hodd
        rw [Nat.odd_iff] at ho hodd
        omega
  · have ht : Tendsto (fun i => (p i : ℝ)) u atTop := tendsto_natCast_atTop_atTop.comp hp
    have ht' : Tendsto (fun i => (p i : ℝ)^(e i+1)) u atTop := by
      apply tendsto_atTop_mono' _ _ ht
      filter_upwards [h] with i hi
      exact le_self_pow₀ (by exact_mod_cast hi.1.one_lt.le) (by omega)
    have hz := tendsto_inv_atTop_zero.comp ht
    have hz' := tendsto_inv_atTop_zero.comp ht'
    have hl := ((tendsto_const_nhds (x := (1 : ℝ))).sub hz').div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hz) (by norm_num)
    -- A disappearing prime may approach one without ever attaining it.
    refine ⟨1, 1, by decide, by decide, ?_, ?_⟩
    · simp only [Nat.cast_one, sub_zero] at hl ⊢
      apply hl.congr'
      filter_upwards [h] with i hi
      exact (formula _ _ hi.1).symm
    · intro _
      filter_upwards [h] with i hi
      rw [Nat.cast_one, div_one, F, sigma_one_apply_prime_pow hi.1]
      push_cast
      have ht0 : 0 < (p i : ℝ) := by exact_mod_cast hi.1.pos
      rw [ge_iff_le, le_div_iff₀ (by positivity), one_mul, sum_range_succ]
      exact le_add_of_nonneg_left (by positivity)

private theorem multGood {u : Ultrafilter ℕ} {f g z : ℕ → ℝ}
    (hf : Good u f) (hg : Good u g)
    (hz : ∀ᶠ i in u, f i * g i = z i) : Good u z := by
  obtain ⟨a,b,ha,hb,tf,ef⟩ := hf
  obtain ⟨c,d,hc,hd,tg,eg⟩ := hg
  refine ⟨a*c,b*d,ha.mul hc, Nat.mul_pos hb hd, ?_, ?_⟩
  · rw [Nat.cast_mul, Nat.cast_mul, ← div_mul_div_comm]
    exact (tf.mul tg).congr' hz
  · intro h
    rw [Nat.cast_mul, Nat.cast_mul, ← div_mul_div_comm]
    filter_upwards [hz, ef (Odd.of_dvd_nat h (dvd_mul_right _ _)),
      eg (Odd.of_dvd_nat h (dvd_mul_left _ _))] with i hi hfi hgi
    rw [← hi]
    exact mul_le_mul hfi hgi (by positivity) (le_trans (by positivity) hfi)

private theorem productGood (u : Ultrafilter ℕ) (r : ℕ) (s : ℕ → Finset ℕ)
    (e : ℕ → ℕ → ℕ)
    (hc : ∀ᶠ i in u, (s i).card ≤ r)
    (h : ∀ᶠ i in u, ∀ p ∈ s i, p.Prime ∧ Odd p ∧ Even (e i p)) :
    Good u (fun i => ∏ p ∈ s i, F p (e i p)) := by
  induction r generalizing s with
  | zero =>
    apply constantGood u _ 1 1 (by decide) (by decide)
    filter_upwards [hc] with i hi
    simp [card_eq_zero.mp (Nat.eq_zero_of_le_zero hi)]
  | succ r ih =>
    by_cases hem : ∀ᶠ i in u, s i = ∅
    · apply constantGood u _ 1 1 (by decide) (by decide)
      filter_upwards [hem] with i hi using by simp [hi]
    have hn : ∀ᶠ i in u, (s i).Nonempty := by
      have ht : ∀ᶠ i in u, s i ≠ ∅ :=
        not_frequently.mp fun hf => hem (Ultrafilter.frequently_iff_eventually.mp hf)
      exact ht.mono fun _ hi => nonempty_iff_ne_empty.mpr hi
    let p := fun i => if hi : (s i).Nonempty then (s i).min' hi else 0
    have hp : ∀ᶠ i in u, p i ∈ s i := by
      filter_upwards [hn] with i hi using by simpa only [p, dif_pos hi] using min'_mem (s i) hi
    refine multGood (factorGood u p (fun i => e i (p i)) ?_)
      (ih (fun i => (s i).erase (p i)) ?_ ?_) ?_
    · filter_upwards [hp,h] with i hi hh using hh _ hi
    · filter_upwards [hp,hc] with i hi hh
      rw [card_erase_of_mem hi]
      omega
    · filter_upwards [h] with i hi using fun q hq => hi q (mem_of_mem_erase hq)
    · filter_upwards [hp] with i hi using mul_prod_erase _ (fun q => F q (e i q)) hi

private theorem index_eq (n : ℕ) (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, F p (n.factorization p)) = (σ 1 n : ℝ) / n := by
  unfold F
  rw [prod_div_distrib, ← Nat.cast_prod]
  have hs : σ 1 n = ∏ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p) :=
    IsMultiplicative.multiplicative_factorization _ isMultiplicative_sigma hn
  have hd : (∏ p ∈ n.primeFactors, (p : ℝ)^n.factorization p) = n := by
    exact_mod_cast Nat.prod_factorization_pow_eq_self hn
  rw [hd, hs]

end IndexGap

open IndexGap

theorem OMA.solution : OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H3_R3.H2 := by
  intro k r _ _
  by_contra! h
  choose m ho hs hc hl hg using fun i : ℕ => h (i+1) (by omega)
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hm (i : ℕ) : m i ≠ 0 := by obtain ⟨a,ha⟩ := ho i; omega
  let f := fun i => ∏ p ∈ (m i).primeFactors, F p ((m i).factorization p)
  have good : Good u f := by
    apply productGood u r _ _ (Eventually.of_forall hc)
    apply Eventually.of_forall
    intro i p hp
    refine ⟨Nat.prime_of_mem_primeFactors hp, Odd.of_dvd_nat (ho i)
      (Nat.dvd_of_mem_primeFactors hp), ?_⟩
    obtain ⟨x,hx⟩ := hs i
    have hx0 : x ≠ 0 := by
      intro hz
      apply hm i
      simp [hx,hz]
    rw [hx, Nat.factorization_mul hx0 hx0, Finsupp.add_apply]
    exact ⟨_, rfl⟩
  have upper (i : ℕ) : f i < k := by
    dsimp [f]
    rw [index_eq _ (hm i), div_lt_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (hm i))]
    exact_mod_cast hl i
  have lower (i : ℕ) : (k : ℝ) - ((↑(i+1) : ℝ))⁻¹ ≤ f i := by
    dsimp [f]
    have hi : 0 < (↑(i+1) : ℝ) := by positivity
    have hp : 0 < (m i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (hm i)
    have hh : (↑(i+1) : ℝ) * (k * (m i : ℝ)) <
        (↑(i+1) : ℝ) * (σ 1 (m i) : ℝ) + m i := by exact_mod_cast hg i
    rw [index_eq _ (hm i), le_div_iff₀ hp]
    apply le_of_mul_le_mul_left _ hi
    rw [← mul_assoc, mul_sub, mul_inv_cancel₀ hi.ne']
    linarith
  have ht : Tendsto (fun i : ℕ => i+1) u atTop :=
    tendsto_atTop_mono (fun i => Nat.le_succ i) (tendsto_id.mono_left (Ultrafilter.of_le _))
  have hz : Tendsto (fun i : ℕ => (↑(i+1) : ℝ)⁻¹) u (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)
  have lim : Tendsto f u (𝓝 (k : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using (tendsto_const_nhds (x := (k : ℝ))).sub hz)
      tendsto_const_nhds (Eventually.of_forall lower) (Eventually.of_forall fun i => (upper i).le)
  obtain ⟨a,b,ha,hb,tf,ef⟩ := good
  have eq := tendsto_nhds_unique tf lim
  have he : a = k*b := by exact_mod_cast (div_eq_iff (by positivity : (b : ℝ) ≠ 0)).mp eq
  obtain ⟨i,hi⟩ := (ef (Odd.of_dvd_nat ha (he ▸ dvd_mul_left b k))).exists
  rw [eq] at hi
  exact (upper i).not_ge hi
