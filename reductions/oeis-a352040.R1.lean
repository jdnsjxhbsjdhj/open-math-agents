import OMAStatements.S_oeis_a352040

-- Credit: @StarrySky123123
/-!
# A352040. Recurrence and return gaps for balanced powers of two

Source: Amiram Eldar, https://oeis.org/A352040.
The digit-length lower bound is due to Chai Wah Wu in that entry.
For the existence argument see Hasselblatt and Katok, A First Course in
Dynamics, Proposition 4.2.5, on prescribing starting digits of powers.

Compactness strengthens mere existence to bounded waiting time at each
fixed threshold n. A congruence strengthens the length estimate to the
strict inequality 10 log₂(10) n < a(n) for n positive. Neither result
requires the two hypotheses.

H1 asks for arbitrarily late exponents of low relative digit energy. H2
bounds the gap to the next such exponent. Together they are necessary and
sufficient. Individual powers may have large errors and no square-root
error bound is needed.
-/

namespace OMA.R_oeis_a352040_R1
open OMA.S_oeis_a352040 Asymptotics Filter
open scoped Topology

private theorem log_irrational : Irrational (Real.logb 10 2) := by
  rintro ⟨q, hq⟩
  have hd : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  rw [Rat.cast_def, div_eq_iff hd.ne'] at hq
  have hp : 0 < (q.num : ℝ) := by
    rw [hq]
    exact mul_pos (Real.logb_pos (by norm_num) (by norm_num)) hd
  have hn : 0 < q.num := by exact_mod_cast hp
  let m := q.num.toNat
  have hm : 0 < m := by dsimp [m]; omega
  have hc : (m:ℝ) = q.num := by exact_mod_cast (show (m:ℤ) = q.num by dsimp [m]; omega)
  have logs : Real.logb 10 ((2:ℝ)^q.den) = Real.logb 10 ((10:ℝ)^m) := by
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), hc, hq]
    ring
  have eq : (2:ℝ)^q.den = (10:ℝ)^m := by
    apply le_antisymm
    · exact (Real.logb_le_logb (by norm_num : (1:ℝ)<10) (by positivity) (by positivity)).mp logs.le
    · exact (Real.logb_le_logb (by norm_num : (1:ℝ)<10) (by positivity) (by positivity)).mp logs.ge
  have eq' : (2:ℕ)^q.den = (10:ℕ)^m := by exact_mod_cast eq
  have div : (5:ℕ) ∣ 2^q.den := by
    rw [eq']
    exact dvd_pow (by decide : 5 ∣ (10:ℕ)) hm.ne'
  exact (by decide : ¬ (5:ℕ) ∣ 2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow div)

/-- A finite set of translates of the target interval covers the circle.
    Thus the waiting time is uniformly bounded over all starting phases. -/
private theorem bounded_wait {α : AddCircle (1:ℝ)}
    (dense : DenseRange (fun k : ℕ => k • α)) {V : Set (AddCircle (1:ℝ))}
    (op : IsOpen V) (ne : V.Nonempty) :
    ∃ B : ℕ, ∀ x : AddCircle (1:ℝ), ∃ j ≤ B, x + j • α ∈ V := by
  let U (j : ℕ) := {x : AddCircle (1:ℝ) | x + j • α ∈ V}
  have opens (j : ℕ) : IsOpen (U j) := op.preimage (continuous_id.add continuous_const)
  have cover : Set.univ ⊆ ⋃ j, U j := by
    intro x _
    have exists_shift : ((fun y => x+y) ⁻¹' V).Nonempty := by
      obtain ⟨z,hz⟩ := ne
      exact ⟨z-x, by simpa only [Set.mem_preimage, add_sub_cancel] using hz⟩
    obtain ⟨j,hj⟩ := dense.exists_mem_open
      (op.preimage (continuous_const.add continuous_id)) exists_shift
    exact Set.mem_iUnion.mpr ⟨j,hj⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover U opens cover
  refine ⟨F.sup id,?_⟩
  intro x
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hF (Set.mem_univ x))
  obtain ⟨hjF,hit⟩ := Set.mem_iUnion.mp hj
  exact ⟨j,Finset.le_sup (f := id) hjF,hit⟩

/-- Every prescribed positive decimal prefix occurs with bounded gaps. -/
theorem prefix_power (p : ℕ) (hp : 0 < p) :
    ∃ B : ℕ, ∀ K : ℕ, ∃ k j : ℕ, K ≤ k ∧ k ≤ K+B ∧ 2^k / 10^j = p := by
  let α := Real.logb 10 2
  have ha : 0 < α := Real.logb_pos (by norm_num) (by norm_num)
  have dens : DenseRange (fun k : ℕ => k • (α : AddCircle (1:ℝ))) := by
    apply denseRange_zsmul_iff_nsmul.mp
    exact AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using log_irrational)
  let l := Real.logb 10 (p : ℝ)
  let u := Real.logb 10 ((p : ℝ)+1)
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have lu : l < u := Real.logb_lt_logb (by norm_num) hp' (by linarith)
  have op : IsOpenMap (fun x : ℝ => (x : AddCircle (1:ℝ))) := QuotientAddGroup.isOpenMap_coe
  have ne := Set.nonempty_Ioo.mpr lu
  obtain ⟨B,wait⟩ := bounded_wait dens (op _ isOpen_Ioo) (ne.image _)
  obtain ⟨M,hM⟩ := exists_nat_gt (u/α)
  refine ⟨M+B,?_⟩
  intro K
  obtain ⟨s,hs,y,⟨hl,hu⟩,e⟩ := wait ((K+M) • (α : AddCircle (1:ℝ)))
  let k := K+M+s
  have big : u < (k:ℝ)*α := by
    have h := (div_lt_iff₀ ha).mp hM
    have mk : M ≤ k := by unfold k; omega
    exact h.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast mk) ha.le)
  have e' : (((k • α) - y : ℝ) : AddCircle (1:ℝ)) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_nsmul]
    apply sub_eq_zero.mpr
    rw [show k = K+M+s from rfl, add_smul]
    exact e.symm
  obtain ⟨r,hr⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp e'
  rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hr
  have rn : 0 ≤ (r:ℝ) := by linarith
  let j := r.toNat
  have rpos : 0 ≤ r := by exact_mod_cast rn
  have je : (j:ℝ) = r := by exact_mod_cast (show (j:ℤ) = r from Int.toNat_of_nonneg rpos)
  have low : (p:ℝ) * (10:ℝ)^j < (2:ℝ)^k := by
    apply (Real.logb_lt_logb_iff (by norm_num : (1:ℝ)<10) (by positivity) (by positivity)).mp
    rw [Real.logb_mul hp'.ne' (by positivity),Real.logb_pow,Real.logb_pow,
      Real.logb_self_eq_one (by norm_num),mul_one,je]
    change l + (r:ℝ) < (k:ℝ)*α
    linarith
  have high : (2:ℝ)^k < ((p:ℝ)+1) * (10:ℝ)^j := by
    apply (Real.logb_lt_logb_iff (by norm_num : (1:ℝ)<10) (by positivity) (by positivity)).mp
    rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_pow,
      Real.logb_self_eq_one (by norm_num),mul_one,je]
    change (k:ℝ)*α < u + (r:ℝ)
    linarith
  have lo : p * 10^j ≤ (2:ℕ)^k := by exact_mod_cast low.le
  have hi : (2:ℕ)^k < (p+1) * 10^j := by exact_mod_cast high
  exact ⟨k,j,by dsimp [k]; omega,by dsimp [k]; omega,
    Nat.le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hi))
      ((Nat.le_div_iff_mul_le (by positivity)).mpr lo)⟩

private theorem digit_count_div (x j d : ℕ) :
    (Nat.digits 10 (x / 10^j)).count d ≤ (Nat.digits 10 x).count d := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    by_cases h : x = 0
    · simp [h]
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    refine (ih (x/10)).trans ?_
    rw [Nat.digits_eq_cons_digits_div (by decide : 1<10) h]
    exact List.count_le_count_cons

/-- At every fixed threshold n, a bound B works after every starting index K. -/
theorem threshold_gaps (n : ℕ) :
    ∃ B : ℕ, ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ k ≤ K+B ∧
      ∀ d : ℕ, d < 10 → n ≤ (Nat.digits 10 (2^k)).count d := by
  let w (m : ℕ) := (List.replicate m (List.range 10)).flatten ++ [1]
  have small : ∀ d ∈ w n, d < 10 := by
    intro d h
    rcases List.mem_append.mp h with hf | he
    · obtain ⟨L,hL,hd⟩ := List.mem_flatten.mp hf
      have : L = List.range 10 := (List.mem_replicate.mp hL).2
      exact List.mem_range.mp (this ▸ hd)
    · have := List.mem_singleton.mp he
      omega
  have nz : ∀ h : w n ≠ [], (w n).getLast h ≠ 0 := by
    intro h
    unfold w at h ⊢
    rw [List.getLast_append_of_right_ne_nil _ [1] (by decide)]
    decide
  let p := Nat.ofDigits 10 (w n)
  have hp : Nat.digits 10 p = w n := Nat.digits_ofDigits 10 (by decide) _ small nz
  have pos : 0 < p := Nat.pos_of_ne_zero (Nat.digits_ne_nil_iff_ne_zero.mp
    (show Nat.digits 10 p ≠ [] by rw [hp]; simp [w]))
  obtain ⟨B,hB⟩ := prefix_power p pos
  refine ⟨B,?_⟩
  intro K
  obtain ⟨k,j,hk,hu,hj⟩ := hB K
  refine ⟨k,hk,hu,?_⟩
  intro d hd
  have lower (m : ℕ) : m ≤ (w m).count d := by
    induction m with
    | zero => omega
    | succ m ih =>
      have one := List.count_pos_iff.mpr (List.mem_range.mpr hd)
      rw [show w (m+1) = List.range 10 ++ w m by simp [w, List.replicate_succ],
        List.count_append]
      omega
  have le := digit_count_div (2^k) j d
  rw [hj,hp] at le
  exact (lower n).trans le

theorem thresholds (n K : ℕ) :
    ∃ k ≥ K, ∀ d : ℕ, d < 10 → n ≤ (Nat.digits 10 (2^k)).count d := by
  obtain ⟨B,hB⟩ := threshold_gaps n
  obtain ⟨k,hk,_,h⟩ := hB K
  exact ⟨k,hk,h⟩

theorem threshold_spec (n : ℕ) :
    ∀ d : ℕ, d < 10 → n ≤ (Nat.digits 10 (2^a n)).count d := by
  obtain ⟨k,_,hk⟩ := thresholds n 0
  exact Nat.sInf_mem (show {j : ℕ | ∀ d : ℕ, d < 10 → n ≤ (Nat.digits 10 (2^j)).count d}.Nonempty
    from ⟨k,hk⟩)

theorem least {n k : ℕ} (hit : ∀ d : ℕ, d < 10 → n ≤ (Nat.digits 10 (2^k)).count d) :
    a n ≤ k := by
  unfold a
  exact Nat.sInf_le hit

theorem monotone_a : Monotone a := by
  intro m n h
  exact least (fun d hd => h.trans (threshold_spec n d hd))

private theorem total_counts {L : List ℕ} (valid : ∀ d ∈ L, d < 10) :
    ∑ d ∈ Finset.range 10, (L.count d : ℝ) = L.length := by
  have total : ∑ d ∈ Finset.range 10, L.count d = L.length := by
    induction L with
    | nil => simp
    | cons x L ih =>
      have hx := valid x List.mem_cons_self
      have hs := ih (fun y hy => valid y (List.mem_cons_of_mem _ hy))
      simp only [List.count_cons, beq_iff_eq, List.length_cons]
      rw [Finset.sum_add_distrib, hs, Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hx)]
  exact_mod_cast total

theorem enough_digits {n : ℕ} {L : List ℕ} (valid : ∀ d ∈ L, d < 10)
    (hit : ∀ d : ℕ, d < 10 → n ≤ L.count d) :
    (10:ℝ)*n ≤ L.length := by
  have h := Finset.sum_le_sum (s := Finset.range 10)
    (f := fun _ => (n:ℝ)) (g := fun d => (L.count d:ℝ))
    (fun d hd => (show (n:ℝ) ≤ L.count d by exact_mod_cast hit d (Finset.mem_range.mp hd)))
  rw [total_counts valid, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  simpa using h

private theorem bpos : 0 < Real.logb 2 10 := Real.logb_pos (by norm_num) (by norm_num)

theorem length_bounds (k : ℕ) :
    let L : ℝ := (Nat.digits 10 (2^k)).length
    (L - 1) * Real.logb 2 10 ≤ k ∧ (k:ℝ) < L * Real.logb 2 10 := by
  intro L
  let m := (Nat.digits 10 (2^k)).length
  have h₁ : (10:ℝ)^m ≤ 10 * 2^k := by
    exact_mod_cast (Nat.base_pow_length_digits_le 10 (2^k) (by decide) (by positivity))
  have h₂ : (2:ℝ)^k < 10^m := by
    exact_mod_cast (Nat.lt_base_pow_length_digits (b := 10) (m := 2^k) (by decide))
  have h := (Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mpr h₁
  have g := Real.logb_lt_logb (by norm_num : (1:ℝ)<2) (by positivity) h₂
  rw [Real.logb_pow, Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at h
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at g
  change ((m:ℝ)-1) * Real.logb 2 10 ≤ k ∧ _
  exact ⟨by linarith, g⟩

/-- Chai Wah Wu's lower bound, now with nonemptiness proved for every n. -/
theorem wu_lower_bound (n : ℕ) :
    (10*(n:ℝ)-1) * Real.logb 2 10 ≤ (a n:ℝ) := by
  have len := enough_digits (fun _ h => Nat.digits_lt_base (by decide) h) (threshold_spec n)
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_right len 1) bpos.le).trans (length_bounds (a n)).1

theorem grows : Tendsto a atTop atTop := by
  refine tendsto_atTop_mono (f := id) ?_ tendsto_id
  intro n
  change n ≤ a n
  by_cases hn : n = 0
  · omega
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hb : 1 ≤ Real.logb 2 10 := by
    have := Real.logb_lt_logb (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<2)
      (by norm_num : (2:ℝ)<10)
    rw [Real.logb_self_eq_one (by norm_num)] at this
    exact this.le
  have low : (n:ℝ) ≤ (a n:ℝ) := (show (n:ℝ) ≤ (10*(n:ℝ)-1) * Real.logb 2 10 by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 10*(n:ℝ)-1 by linarith)
      (show 0 ≤ Real.logb 2 10 - 1 by linarith)]).trans (wu_lower_bound n)
  exact_mod_cast low

/-- Counting one more digit than the length-only argument. When all ten
    counts agree, the sum of the digits is divisible by three. -/
private theorem digit_sum_by_counts {L : List ℕ} (valid : ∀ d ∈ L, d < 10) :
    (∑ d ∈ Finset.range 10, d * L.count d) = L.sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hx := valid x List.mem_cons_self
    have hs := ih (fun y hy => valid y (List.mem_cons_of_mem _ hy))
    simp only [List.count_cons, beq_iff_eq, List.sum_cons, mul_add, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_add_distrib, hs, Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hx)]
    omega

theorem strict_length {n k : ℕ}
    (hit : ∀ d : ℕ, d < 10 → n ≤ (Nat.digits 10 (2^k)).count d) :
    10*n < (Nat.digits 10 (2^k)).length := by
  let L := Nat.digits 10 (2^k)
  have valid : ∀ d ∈ L, d < 10 := fun _ h => Nat.digits_lt_base (by decide) h
  change 10*n < L.length
  by_contra! hle
  have len : (L.length:ℝ) ≤ 10*n := by exact_mod_cast hle
  have lower (d : ℕ) (hd : d ∈ Finset.range 10) : 0 ≤ (L.count d:ℝ) - n :=
    sub_nonneg.mpr (by exact_mod_cast hit d (Finset.mem_range.mp hd))
  have same (d : ℕ) (hd : d ∈ Finset.range 10) : L.count d = n := by
    have upper := Finset.single_le_sum lower hd
    rw [Finset.sum_sub_distrib, total_counts valid, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at upper
    push_cast at upper
    have e : (L.count d:ℝ) = n := by linarith [lower d hd]
    exact_mod_cast e
  have sum : L.sum = 45*n := by
    rw [← digit_sum_by_counts valid]
    calc
      _ = ∑ d ∈ Finset.range 10, d*n := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [same d hd]
      _ = _ := by
        rw [← Finset.sum_mul]
        have val : (∑ d ∈ Finset.range 10, d) = 45 := by decide
        rw [val]
  have modEq : (2^k)%3 = L.sum%3 := Nat.modEq_digits_sum 3 10 (by decide) (2^k)
  rw [sum] at modEq
  have dv : 3 ∣ (2:ℕ)^k := Nat.dvd_of_mod_eq_zero (by omega)
  exact (by decide : ¬ (3:ℕ) ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow dv)

/-- For every positive threshold the conjectured linear main term is
    already a strict lower bound, without any distribution hypothesis. -/
theorem sharp_lower (n : ℕ) (hn : 0 < n) :
    10 * Real.logb 2 10 * n < (a n:ℝ) := by
  have le := (Nat.lt_digits_length_iff (by decide : 1<10) (2^a n)).mp
    (strict_length (threshold_spec n))
  have ne : 10^(10*n) ≠ (2:ℕ)^a n := by
    intro h
    have dvd : (5:ℕ) ∣ 2^a n := by
      rw [← h]
      exact dvd_pow (by decide : 5 ∣ (10:ℕ)) (by omega)
    exact (by decide : ¬ (5:ℕ) ∣ 2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow dvd)
  have h : (10:ℝ)^(10*n) < 2^(a n) := by exact_mod_cast lt_of_le_of_ne le ne
  have g := Real.logb_lt_logb (by norm_num : (1:ℝ)<2) (by positivity) h
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at g
  push_cast at g
  linarith

theorem zero_value : a 0 = 0 :=
  Nat.eq_zero_of_le_zero (least (fun _ _ => Nat.zero_le _))

/-!
## A two-point statistic

The sum of the squared counts is the number of ordered pairs of positions
carrying the same digit. After centering, one deficient digit gives a
lower bound on the energy. Conversely a word meeting threshold n has
energy at most 810 times the square of its surplus length.
-/

theorem collision_identity {L : List ℕ} (valid : ∀ d ∈ L, d < 10) :
    ∑ d ∈ Finset.range 10, (10*(L.count d:ℝ) - L.length)^2 =
      100 * (∑ d ∈ Finset.range 10, (L.count d:ℝ)^2) - 10*(L.length:ℝ)^2 := by
  calc
    _ = ∑ d ∈ Finset.range 10, (100*(L.count d:ℝ)^2 -
        20*(L.length:ℝ)*(L.count d:ℝ) + (L.length:ℝ)^2) := by
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        total_counts valid, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring

theorem energy_of_surplus {L : List ℕ} {n : ℕ}
    (valid : ∀ d ∈ L, d < 10) (hit : ∀ d : ℕ, d < 10 → n ≤ L.count d) :
    ∑ d ∈ Finset.range 10, (10*(L.count d:ℝ) - L.length)^2 ≤
      810 * ((L.length:ℝ) - 10*n)^2 := by
  let r := (L.length:ℝ) - 10*n
  have nr : 0 ≤ r := sub_nonneg.mpr (enough_digits valid hit)
  have pos (d : ℕ) (hd : d ∈ Finset.range 10) : 0 ≤ (L.count d:ℝ) - n := by
    exact sub_nonneg.mpr (by exact_mod_cast hit d (Finset.mem_range.mp hd))
  have term (d : ℕ) (hd : d ∈ Finset.range 10) :
      (10*(L.count d:ℝ)-L.length)^2 ≤ (9*r)^2 := by
    have hd' := pos d hd
    have upper := Finset.single_le_sum pos hd
    rw [Finset.sum_sub_distrib, total_counts valid, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at upper
    push_cast at upper
    have h1 : 0 ≤ 9*r - (10*(L.count d:ℝ)-L.length) := by dsimp [r]; linarith
    have h2 : 0 ≤ 9*r + (10*(L.count d:ℝ)-L.length) := by dsimp [r] at *; linarith
    nlinarith only [mul_nonneg h1 h2]
  exact (Finset.sum_le_sum term).trans (by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    dsimp only [r]
    exact le_of_eq (by ring))

theorem energy_forces_counts {L : List ℕ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∑ d ∈ Finset.range 10, (10*(L.count d:ℝ) - L.length)^2 ≤
      (δ*(L.length:ℝ))^2) (d : ℕ) (hd : d < 10) :
    (1-δ)*(L.length:ℝ) ≤ 10*(L.count d:ℝ) := by
  have one := (Finset.single_le_sum
    (f := fun j => (10*(L.count j:ℝ)-L.length)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr hd)).trans h
  have bound := (sq_le_sq.mp one)
  rw [abs_of_nonneg (show 0 ≤ δ*(L.length:ℝ) by positivity)] at bound
  have := (abs_le.mp bound).1
  linarith

/-- Arbitrarily far out there is a power with small relative digit energy. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ K : ℕ, ∃ k ≥ K,
    let L := Nat.digits 10 (2^k)
    ∑ d ∈ Finset.range 10, (10*(L.count d:ℝ) - L.length)^2 ≤ (ε*(L.length:ℝ))^2

/-- A return after a good exponent k occurs by (1+ε)(k+1).
    The threshold K may depend on ε. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    let good := fun k : ℕ =>
      let L := Nat.digits 10 (2^k)
      ∑ d ∈ Finset.range 10, (10*(L.count d:ℝ) - L.length)^2 ≤ (ε*(L.length:ℝ))^2
    ∃ K : ℕ, ∀ k ≥ K, good k →
      ∃ j : ℕ, k < j ∧ (j:ℝ) ≤ (1+ε)*((k:ℝ)+1) ∧ good j

theorem windows :
    H1 ∧ H2 ↔
    ∀ ε : ℝ, 0 < ε →
      let good := fun k : ℕ =>
        let L := Nat.digits 10 (2^k)
        ∑ d ∈ Finset.range 10, (10*(L.count d:ℝ) - L.length)^2 ≤ (ε*(L.length:ℝ))^2
      ∃ K : ℕ, ∀ q ≥ K, ∃ k ≥ q, (k:ℝ) ≤ (1+ε)*q ∧ good k := by
  constructor
  · rintro ⟨h₁,h₂⟩ ε hε good
    obtain ⟨K,next⟩ := h₂ ε hε
    obtain ⟨u,hu,hit⟩ := h₁ ε hε K
    refine ⟨u,?_⟩
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => exact ⟨u,le_rfl,by nlinarith [mul_nonneg hε.le (Nat.cast_nonneg (α:=ℝ) u)],hit⟩
    | succ q hq ih =>
      obtain ⟨k,hk,upper,hgood⟩ := ih
      rcases eq_or_lt_of_le hk with h | h
      · subst k
        obtain ⟨j,hj,hju,gv⟩ := next q (by omega) hgood
        exact ⟨j,hj,by push_cast; exact hju,gv⟩
      · exact ⟨k,h,upper.trans (by push_cast; nlinarith),hgood⟩
  · intro h
    constructor
    · intro ε hε K
      obtain ⟨T,w⟩ := h ε hε
      obtain ⟨k,hk,_,good⟩ := w (max K T) (le_max_right ..)
      exact ⟨k,(le_max_left K T).trans hk,good⟩
    · intro ε hε good
      obtain ⟨T,w⟩ := h ε hε
      refine ⟨T,?_⟩
      intro k hk _
      obtain ⟨j,hj,hu,hg⟩ := w (k+1) (by omega)
      exact ⟨j,hj,by push_cast at hu; exact hu,hg⟩

private theorem eventually_large (p A : ℝ) (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, A ≤ p*n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (A/p)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [mul_comm]
  exact ((div_lt_iff₀ hp).mp hN).le.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hp.le)

private theorem small_delta {s : ℝ} (hs : 0 < s) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧ 100*δ ≤ s := by
  refine ⟨min (1/4) (s/100), lt_min (by norm_num) (by positivity), min_le_left .., ?_⟩
  linarith [min_le_right (1/4:ℝ) (s/100)]

private theorem ratio_iff :
    IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => 10 * Real.logb 2 10 * n) ↔
    Tendsto (fun n : ℕ => (a n:ℝ) / (10 * Real.logb 2 10 * n)) atTop (𝓝 1) := by
  have hb := bpos
  apply isEquivalent_iff_tendsto_one
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  positivity

private theorem from_windows (h : H1 ∧ H2) :
    IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => 10 * Real.logb 2 10 * n) := by
  let C := 10 * Real.logb 2 10
  have hb := bpos
  have hc : 0 < C := by unfold C; positivity
  apply ratio_iff.mpr
  apply tendsto_order.mpr
  constructor
  · intro l hl
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hstrict : C*n < (a n:ℝ) := sharp_lower n hn
    exact hl.trans ((one_lt_div (by positivity : 0 < C*n)).mpr hstrict)
  · intro u hu
    obtain ⟨δ,hδ,hsmall,hd⟩ := small_delta (sub_pos.mpr hu)
    obtain ⟨K,w⟩ := windows.mp h δ hδ
    filter_upwards [eventually_gt_atTop (0:ℕ), eventually_large C K hc,
      eventually_large (δ*C) 1 (mul_pos hδ hc)] with n hn hnK hnδ
    have cp : 0 < C*n := by positivity
    let q := ⌈(1+2*δ)*(C*n)⌉₊
    have qlo : (1+2*δ)*(C*n) ≤ (q:ℝ) := Nat.le_ceil _
    have qhi : (q:ℝ) < (1+2*δ)*(C*n)+1 := Nat.ceil_lt_add_one (by positivity)
    have qK : K ≤ q := by
      have eq : (K:ℝ) ≤ q := by linarith [mul_pos hδ cp]
      exact_mod_cast eq
    have upper : (q:ℝ) ≤ (1+3*δ)*(C*n) := by linarith
    obtain ⟨k,hk,hu',good⟩ := w q qK
    have kmin : (1+2*δ)*(C*n) ≤ (k:ℝ) := qlo.trans (by exact_mod_cast hk)
    let D := Nat.digits 10 (2^k)
    have low : 10*(n:ℝ) ≤ (1-δ)*(D.length:ℝ) := by
      have pos : 0 ≤ 1-δ := by linarith
      have gain : 1 ≤ (1-δ)*(1+2*δ) := by nlinarith
      apply le_of_mul_le_mul_right _ hb
      calc
        10*(n:ℝ)*Real.logb 2 10 = C*n := by unfold C; ring
        _ ≤ ((1-δ)*(1+2*δ))*(C*n) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right gain cp.le
        _ = (1-δ)*((1+2*δ)*(C*n)) := mul_assoc ..
        _ ≤ (1-δ)*(k:ℝ) := mul_le_mul_of_nonneg_left kmin pos
        _ ≤ (1-δ)*(D.length:ℝ)*Real.logb 2 10 := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (length_bounds k).2.le pos
    have hit : ∀ d : ℕ, d < 10 → n ≤ D.count d := by
      intro d hd'
      have cmp : (1-δ)*(D.length:ℝ) ≤ 10*(D.count d:ℝ) :=
        energy_forces_counts (L:=D) hδ good d hd'
      have hle : (n:ℝ) ≤ D.count d := by linarith
      exact_mod_cast hle
    have amin : (a n:ℝ) ≤ k := by exact_mod_cast least hit
    apply (div_lt_iff₀ cp).mpr
    have small : (1+δ)*(1+3*δ) < u := by nlinarith
    calc
      (a n:ℝ) ≤ k := amin
      _ ≤ (1+δ)*(q:ℝ) := hu'
      _ ≤ (1+δ)*((1+3*δ)*(C*n)) := mul_le_mul_of_nonneg_left upper (by positivity)
      _ = ((1+δ)*(1+3*δ))*(C*n) := (mul_assoc ..).symm
      _ < u*(C*n) := mul_lt_mul_of_pos_right small cp

private theorem to_windows
    (h : IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => 10 * Real.logb 2 10 * n)) :
    H1 ∧ H2 := by
  apply windows.mpr
  intro ε hε good
  obtain ⟨δ,hδ,hsmall,hd⟩ := small_delta hε
  let C := 10 * Real.logb 2 10
  have hb := bpos
  have hc : 0 < C := by unfold C; positivity
  have near : ∀ᶠ n : ℕ in atTop, (a n:ℝ)/(C*n) < 1+δ :=
    (tendsto_order.mp (ratio_iff.mp h)).2 _ (by linarith)
  obtain ⟨M,beyond⟩ := eventually_atTop.1 near
  have large : ∀ᶠ q : ℕ in atTop, ∃ k ≥ q, (k:ℝ) ≤ (1+ε)*q ∧ good k := by
    filter_upwards [eventually_gt_atTop (0:ℕ), eventually_large δ C hδ,
      eventually_large 1 (C*M) (by norm_num)] with q hq hqδ hqM
    let n := ⌈(q:ℝ)/C⌉₊
    have qp : 0 < (q:ℝ) := by exact_mod_cast hq
    have lo : (q:ℝ) ≤ C*n := by
      rw [mul_comm]
      exact (div_le_iff₀ hc).mp (Nat.le_ceil _)
    have hi : C*n < q + C := by
      have e : (n:ℝ) < q/C+1 := Nat.ceil_lt_add_one (by positivity)
      have lt := mul_lt_mul_of_pos_right e hc
      rw [add_mul, div_mul_cancel₀ _ hc.ne', one_mul, mul_comm (n:ℝ)] at lt
      exact lt
    have hn : M ≤ n := by
      have hmn : (M:ℝ) ≤ n := le_of_mul_le_mul_left (by linarith) hc
      exact_mod_cast hmn
    have hnδ : 1 ≤ δ*n := by
      apply le_of_mul_le_mul_left _ hc
      linarith [mul_le_mul_of_nonneg_left lo hδ.le]
    have posn : 0 < n := by
      by_contra! hn'
      have z : n = 0 := by omega
      rw [z, Nat.cast_zero, mul_zero] at hnδ
      norm_num at hnδ
    have greater : (q:ℝ) ≤ a n := lo.trans (sharp_lower n posn).le
    have upper : (a n:ℝ) < (1+δ)*(C*n) :=
      (div_lt_iff₀ (by positivity : 0 < C*n)).mp (beyond n hn)
    refine ⟨a n, by exact_mod_cast greater, ?_, ?_⟩
    · have up : C*n ≤ (1+δ)*q := by linarith
      have comp : (1+δ)*(1+δ) ≤ 1+ε := by nlinarith
      calc
        (a n:ℝ) ≤ (1+δ)*(C*n) := upper.le
        _ ≤ (1+δ)*((1+δ)*q) := mul_le_mul_of_nonneg_left up (by positivity)
        _ = ((1+δ)*(1+δ))*q := (mul_assoc ..).symm
        _ ≤ (1+ε)*q := mul_le_mul_of_nonneg_right comp qp.le
    · let D := Nat.digits 10 (2^a n)
      have valid : ∀ d ∈ D, d < 10 := fun _ h => Nat.digits_lt_base (by decide) h
      have hit : ∀ d : ℕ, d < 10 → n ≤ D.count d := threshold_spec n
      have total : (10:ℝ)*n ≤ D.length := enough_digits valid hit
      have first : ((D.length:ℝ)-1)*Real.logb 2 10 ≤ (a n:ℝ) := (length_bounds (a n)).1
      have surplus : (D.length:ℝ)-10*n ≤ 11*δ*n := by
        have e : (D.length:ℝ)-1 ≤ (1+δ)*(10*n) := by
          apply le_of_mul_le_mul_right _ hb
          dsimp only [C] at upper
          linarith
        linarith
      have small : 30*((D.length:ℝ)-10*n) ≤ ε*D.length := by
        have eq := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) n)
        have le := mul_le_mul_of_nonneg_left total hε.le
        linarith [mul_pos hδ (show 0 < (n:ℝ) by positivity)]
      have lo' : 0 ≤ 30*((D.length:ℝ)-10*n) := by linarith
      exact (energy_of_surplus valid hit).trans (calc
        810*((D.length:ℝ)-10*n)^2 ≤ (30*((D.length:ℝ)-10*n))^2 := by
          nlinarith only [sq_nonneg ((D.length:ℝ)-10*n)]
        _ ≤ (ε*D.length)^2 := pow_le_pow_left₀ lo' small 2)
  exact eventually_atTop.1 large

/-- Equivalence with the original limit. Only recurrence and return gaps
    of powers with arbitrarily small relative digit energy are required. -/
theorem characterization :
    H1 ∧ H2 ↔
    IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => 10 * Real.logb 2 10 * n) :=
  ⟨from_windows,to_windows⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352040.main := by
  intro h₁ h₂
  exact from_windows ⟨h₁,h₂⟩

end OMA.R_oeis_a352040_R1
