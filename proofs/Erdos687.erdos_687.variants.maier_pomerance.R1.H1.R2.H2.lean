import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R1_H1_R2
/-!
# An upper sieve for primes in a short interval

Adapted from @bennybuoy's H2 proof in #285190.

For primes above `z`, the sum of `W i m / i` over positive `i ≤ z` equals the harmonic sum.
We bound its second moment by expanding the products over prime divisors. The main term
for a pair vanishes unless the two prime-factor sets coincide. On each such diagonal,
an Euler product bounds the sum of reciprocal weights. This gives the estimate
`(x - a) / H z + 2 * z ^ 2` for the prime count in `(a, x]` when `z ≤ a`.
-/

open Finset Filter
open scoped Classical
noncomputable section
namespace ShortSieve

def H (z : ℕ) : ℝ := ∑ i ∈ Icc 1 z, (i : ℝ)⁻¹

lemma hp {n p : ℕ} (h : p ∈ n.primeFactors) : p.Prime := (Nat.mem_primeFactors.mp h).1

lemma error {n z : ℕ} (hn : n ∈ Icc 1 z) :
    ∏ p ∈ n.primeFactors, (1 + (p : ℝ)) ≤ n * H z := by
  obtain ⟨hn, hz⟩ := mem_Icc.mp hn
  have h : ∏ p ∈ n.primeFactors, (1 + (p : ℝ)⁻¹) ≤ H z := by
    rw [prod_one_add]
    let f := fun s : Finset ℕ ↦ ∏ p ∈ s, p
    have hf : ∀ s ∈ n.primeFactors.powerset, (f s).primeFactors = s :=
      fun _ hs ↦ Nat.primeFactors_prod fun _ h ↦ hp (mem_powerset.mp hs h)
    have hi : Set.InjOn f ↑n.primeFactors.powerset := by
      intro a ha b hb e
      exact (hf a ha).symm.trans ((congrArg Nat.primeFactors e).trans (hf b hb))
    simp_rw [prod_inv_distrib]
    have eq (s : Finset ℕ) : (∏ p ∈ s, (p : ℝ)) = (f s : ℝ) := by simp [f]
    simp_rw [eq]
    rw [← sum_image hi (f := fun i : ℕ ↦ (i : ℝ)⁻¹)]
    apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
    intro i hi
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hi
    have hd : f s ∣ n := (prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hs)).trans
      n.prod_primeFactors_dvd
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hn, (Nat.le_of_dvd hn hd).trans hz⟩
  calc
    _ = ∏ p ∈ n.primeFactors, (p : ℝ) * (1 + (p : ℝ)⁻¹) := by
      apply prod_congr rfl
      intro p h
      have h0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hp h).ne_zero
      field_simp
      ring
    _ ≤ _ := by
      rw [prod_mul_distrib, ← Nat.cast_prod]
      exact mul_le_mul (Nat.cast_le.mpr (Nat.le_of_dvd hn n.prod_primeFactors_dvd)) h
        (by positivity) (by positivity)

def D (s : Finset ℕ) : ℝ := ∏ p ∈ s, ((p : ℝ) - 1)

lemma diagonal (n z : ℕ) :
    (∑ m ∈ Icc 1 z, if n.primeFactors = m.primeFactors then D n.primeFactors * (m : ℝ)⁻¹
      else 0) ≤ 1 := by
  let s := n.primeFactors
  let r := ∏ p ∈ s, p
  have hr : 0 < r := prod_pos fun _ h ↦ (hp h).pos
  let f : ℕ →* ℝ := { toFun := fun k ↦ (k : ℝ)⁻¹,
                       map_one' := by simp,
                       map_mul' := by intros; simp [mul_comm] }
  have hf : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p h
    have h1 : (1 : ℝ) < p := by exact_mod_cast h.one_lt
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ h1
  have hs := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hf s).2
  let t := (Icc 1 z).filter fun m ↦ s = m.primeFactors
  have hd (m : ℕ) (hm : m ∈ t) : r ∣ m := by
    unfold r
    rw [(mem_filter.mp hm).2]
    exact m.prod_primeFactors_dvd
  have he (m : ℕ) (hm : m ∈ t) : m / r * r = m := Nat.div_mul_cancel (hd m hm)
  let g : t → Nat.factoredNumbers s := fun m ↦ ⟨m.val / r, by
    have hm : m.val ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp m.property).1).1
    apply Nat.mem_factoredNumbers_of_dvd _ (Nat.div_dvd_of_dvd (hd _ m.property))
    rw [(mem_filter.mp m.property).2]
    exact ⟨hm, fun p h ↦ Nat.mem_primeFactors.mpr
      ⟨((Nat.mem_primeFactorsList hm).mp h).1, ((Nat.mem_primeFactorsList hm).mp h).2, hm⟩⟩⟩
  have hg : Function.Injective g := by
    intro a b e
    have h : a.val / r = b.val / r := congrArg Subtype.val e
    exact Subtype.ext ((he _ a.property).symm.trans ((congrArg (· * r) h).trans (he _ b.property)))
  have hsum := hs.summable.sum_le_tsum (univ.image g) (fun i _ ↦
    show 0 ≤ (i.val : ℝ)⁻¹ by positivity)
  change (∑ i ∈ univ.image g, f i.val) ≤ ∑' i : Nat.factoredNumbers s, f i.val at hsum
  rw [sum_image hg.injOn, hs.tsum_eq, show s.filter Nat.Prime = s from filter_true_of_mem (fun p h ↦ hp h)] at hsum
  have hD : 0 < D s := prod_pos fun p h ↦ sub_pos.mpr (by exact_mod_cast (hp h).one_lt)
  rw [← sum_filter]
  change ∑ m ∈ t, D s * (m : ℝ)⁻¹ ≤ 1
  rw [← t.sum_attach]
  calc
    _ = D s / r * ∑ m : t, f (g m).val := by
      rw [mul_sum]
      apply sum_congr (by ext; simp)
      intro m _
      change D s * (m.val : ℝ)⁻¹ = D s / r * ((m.val / r : ℕ) : ℝ)⁻¹
      conv_lhs => rw [← he _ m.property, Nat.cast_mul]
      simp [div_eq_mul_inv, mul_assoc, mul_comm]
    _ ≤ D s / r * ∏ p ∈ s, (1 - f p)⁻¹ := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := by
      unfold D r
      rw [Nat.cast_prod, ← prod_div_distrib, ← prod_mul_distrib]
      apply prod_eq_one
      intro p h
      have h1 : (1 : ℝ) < p := by exact_mod_cast (hp h).one_lt
      change ((p : ℝ) - 1) / p * (1 - (p : ℝ)⁻¹)⁻¹ = 1
      have h0 : (p : ℝ) ≠ 0 := by linarith
      rw [show 1 - (p : ℝ)⁻¹ = (p - 1 : ℝ) / p by field_simp]
      exact mul_inv_cancel₀ (by positivity)

lemma average (x : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (c : ℕ → ℝ) :
    |(∑ m ∈ Ioc 0 x, ∏ p ∈ s, (1 + if p ∣ m then c p else 0)) -
      x * ∏ p ∈ s, (1 + c p / p)| ≤ ∏ p ∈ s, (1 + |c p|) := by
  simp_rw [prod_one_add]
  rw [sum_comm, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro t ht
  have h := fun p hp ↦ hs p (mem_powerset.mp ht hp)
  let d := ∏ p ∈ t, p
  have hd : 0 < d := prod_pos fun p hp ↦ (h p hp).pos
  have eq (m : ℕ) (hm : m ∈ Ioc 0 x) :
      (∏ p ∈ t, if p ∣ m then c p else 0) = if d ∣ m then ∏ p ∈ t, c p else 0 := by
    have hm0 := (mem_Ioc.mp hm).1.ne'
    have iff : d ∣ m ↔ ∀ p ∈ t, p ∣ m := by
      have a := Nat.prod_primeFactors_dvd_iff (n := d) hm0
      rw [show d.primeFactors = t from Nat.primeFactors_prod h] at a
      exact a.trans ⟨fun b p hp ↦ (Nat.mem_primeFactors.mp (b hp)).2.1,
        fun b p hp ↦ Nat.mem_primeFactors.mpr ⟨h p hp, b p hp, hm0⟩⟩
    split
    · rename_i b
      exact prod_congr rfl fun p hp ↦ if_pos (iff.mp b p hp)
    · rename_i b
      rw [iff] at b
      push Not at b
      obtain ⟨p, hp, hpm⟩ := b
      exact prod_eq_zero hp (if_neg hpm)
  rw [sum_congr rfl eq, ← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div,
    nsmul_eq_mul, prod_div_distrib, ← Nat.cast_prod, ← abs_prod]
  have h₁ : ((x / d : ℕ) : ℝ) * d ≤ x := by exact_mod_cast Nat.div_mul_le_self x d
  have h₂ : (x : ℝ) < ((x / d : ℕ) : ℝ) * d + d := by exact_mod_cast Nat.lt_div_mul_add hd
  have h₃ : |((x / d : ℕ) : ℝ) - x / (d : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> field_simp <;> linarith
  rw [show (x : ℝ) * ((∏ p ∈ t, c p) / d) = (x / (d : ℝ)) * ∏ p ∈ t, c p by ring,
    ← sub_mul, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) h₃

def W (n m : ℕ) : ℝ := ∏ p ∈ n.primeFactors, (1 + if p ∣ m then -(p : ℝ) else 0)

lemma pair {i j z : ℕ} (hi : i ∈ Icc 1 z) (hj : j ∈ Icc 1 z) (x : ℕ) :
    |(∑ m ∈ Ioc 0 x, W i m * W j m) -
      x * (if i.primeFactors = j.primeFactors then D i.primeFactors else 0)| ≤
      (i * H z) * (j * H z) := by
  let a := i.primeFactors
  let b := j.primeFactors
  let s := a ∪ b
  let c := fun p : ℕ ↦ if p ∈ a ∩ b then (p : ℝ)^2 - 2*p else -(p : ℝ)
  have hs (p : ℕ) (h : p ∈ s) : p.Prime := (mem_union.mp h).elim hp hp
  have extprod (t : Finset ℕ) (ht : t ⊆ s) (f : ℕ → ℝ) :
      (∏ p ∈ t, f p) = ∏ p ∈ s, if p ∈ t then f p else 1 :=
    calc
      _ = ∏ p ∈ t, if p ∈ t then f p else 1 :=
        prod_congr rfl fun p h ↦ (if_pos h).symm
      _ = _ := prod_subset ht fun p _ h ↦ if_neg h
  have hw (m : ℕ) : W i m * W j m = ∏ p ∈ s, (1 + if p ∣ m then c p else 0) := by
    unfold W
    rw [extprod a subset_union_left, extprod b subset_union_right, ← prod_mul_distrib]
    apply prod_congr rfl
    intro p h
    have hm : p ∈ a ∨ p ∈ b := mem_union.mp h
    by_cases ha : p ∈ a <;> by_cases hb : p ∈ b <;> by_cases hd : p ∣ m <;>
      simp [c, ha, hb, hd] at hm ⊢
    ring
  have hmain : (∏ p ∈ s, (1 + c p / p)) = if a = b then D a else 0 := by
    split
    · rename_i e
      rw [show s = a by simp [s, ← e]]
      apply prod_congr rfl
      intro p h
      have h0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hp h).ne_zero
      simp [c, ← e, h]
      field_simp
      ring
    · rename_i e
      obtain ⟨p, h, hn⟩ : ∃ p ∈ s, p ∉ a ∩ b := by
        by_contra! h
        exact e (Subset.antisymm (fun p hp ↦ (mem_inter.mp (h p (mem_union_left _ hp))).2)
          (fun p hp ↦ (mem_inter.mp (h p (mem_union_right _ hp))).1))
      apply prod_eq_zero h
      have h0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hs p h).ne_zero
      simp only [mem_inter] at hn
      simp [c, hn, h0]
  simp_rw [hw]
  have hav := average x s hs c
  rw [hmain] at hav
  apply hav.trans
  refine le_trans ?_ (mul_le_mul (error hi) (error hj) (by positivity)
    ((show 0 ≤ ∏ p ∈ a, (1 + (p : ℝ)) by positivity).trans (error hi)))
  rw [extprod a subset_union_left, extprod b subset_union_right, ← prod_mul_distrib]
  apply prod_le_prod (by intros; positivity)
  intro p h
  have hm : p ∈ a ∨ p ∈ b := mem_union.mp h
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hs p h).two_le
  have hn : 0 ≤ (p : ℝ)^2 - 2*p := by nlinarith
  by_cases ha : p ∈ a <;> by_cases hb : p ∈ b <;>
    simp [c, ha, hb, abs_of_nonneg hn] at hm ⊢
  nlinarith

def V (i m : ℕ) : ℝ := (i : ℝ)⁻¹ * W i m

lemma cross {i j z a x : ℕ} (hi : i ∈ Icc 1 z) (hj : j ∈ Icc 1 z) (ha : a ≤ x) :
    ∑ m ∈ Ioc a x, V i m * V j m ≤
      ((x : ℝ) - a) * (i : ℝ)⁻¹ *
        (if i.primeFactors = j.primeFactors then D i.primeFactors * (j : ℝ)⁻¹ else 0)
        + 2 * H z ^ 2 := by
  have u := (abs_le.mp (pair hi hj x)).2
  have l := (abs_le.mp (pair hi hj a)).1
  rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) ha,
    sum_union (Ioc_disjoint_Ioc_of_le le_rfl)] at u
  have h : ∑ m ∈ Ioc a x, W i m * W j m ≤
      ((x : ℝ) - a) * (if i.primeFactors = j.primeFactors then D i.primeFactors else 0) +
        2 * (i * H z) * (j * H z) := by linarith
  have hi0 : (0 : ℝ) < i := by exact_mod_cast (mem_Icc.mp hi).1
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (mem_Icc.mp hj).1
  simp_rw [V, mul_mul_mul_comm (i : ℝ)⁻¹ _ (j : ℝ)⁻¹, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (i : ℝ)⁻¹ * (j : ℝ)⁻¹)).trans ?_
  split <;> field_simp <;> exact le_of_eq (by ring)

lemma sieve {z a x : ℕ} (hz : z ≤ a) (ha : a ≤ x) :
    (((Ioc a x).filter Nat.Prime).card : ℝ) * H z ^ 2 ≤
      ((x : ℝ) - a) * H z + 2 * z ^ 2 * H z ^ 2 := by
  let S := Icc 1 z
  have hcard : S.card = z := by simp [S, Nat.card_Icc]
  have hrow (i : ℕ) (hi : i ∈ S) :
      (∑ j ∈ S, ∑ m ∈ Ioc a x, V i m * V j m) ≤
        ((x : ℝ) - a) * (i : ℝ)⁻¹ + z * (2 * H z ^ 2) := by
    refine (sum_le_sum fun j hj ↦ cross hi hj ha).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, hcard, nsmul_eq_mul]
    have hx : (a : ℝ) ≤ x := by exact_mod_cast ha
    exact add_le_add_left (mul_le_of_le_one_right (by positivity) (diagonal i z)) _
  have hprime (m : ℕ) (hm : m ∈ (Ioc a x).filter Nat.Prime) :
      ∑ i ∈ S, V i m = H z := by
    obtain ⟨hm, hpr⟩ := mem_filter.mp hm
    apply sum_congr rfl
    intro i hi
    have hw : W i m = 1 := by
      apply prod_eq_one
      intro p h
      have hlt := ((Nat.le_of_dvd (mem_Icc.mp hi).1 (Nat.mem_primeFactors.mp h).2.1).trans
        ((mem_Icc.mp hi).2.trans hz)).trans_lt (mem_Ioc.mp hm).1
      have hd : ¬ p ∣ m := fun hd ↦ ((hpr.eq_one_or_self_of_dvd p hd).elim
        (hp h).ne_one hlt.ne)
      simp [hd]
    simp [V, hw]
  calc
    _ = ∑ m ∈ (Ioc a x).filter Nat.Prime, (∑ i ∈ S, V i m)^2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun m h ↦ by rw [hprime m h]
    _ ≤ ∑ m ∈ Ioc a x, (∑ i ∈ S, V i m)^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
    _ = ∑ i ∈ S, ∑ j ∈ S, ∑ m ∈ Ioc a x, V i m * V j m := by
      simp_rw [sq, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_comm
    _ ≤ _ := by
      refine (sum_le_sum hrow).trans ?_
      rw [sum_add_distrib, ← mul_sum, sum_const, hcard, nsmul_eq_mul]
      change ((x : ℝ) - a) * H z + _ ≤ _
      exact le_of_eq (by ring)

lemma cutoff {x : ℕ} (hx : (1000 : ℝ) ≤ x) :
    (0.899 : ℝ) * x ≤ (↑(9 * x / 10 : ℕ) : ℝ) := by
  have h : (9 : ℝ) * x ≤ 10 * (↑(9 * x / 10 : ℕ) : ℝ) + 10 := by
    exact_mod_cast (show 9 * x ≤ 10 * (9 * x / 10) + 10 by omega)
  linarith

lemma level {x : ℕ} (hx : (1000 : ℝ) ≤ x) (hl : 1 ≤ Real.log x)
    (he : Real.log x ≤ 0.0005 * (x : ℝ) ^ (0.01 : ℝ)) :
    ∃ z : ℕ, z ≤ 9 * x / 10 ∧ 0.495 * Real.log x ≤ H z ∧
      2 * (z : ℝ)^2 * Real.log x ≤ 0.001 * x := by
  have h0 : (0 : ℝ) < x := by linarith
  let r := (x : ℝ) ^ (0.495 : ℝ)
  let z := ⌊r⌋₊
  have hz : (z : ℝ) ≤ r := Nat.floor_le (by unfold r; positivity)
  have hsmall : 2 * (z : ℝ)^2 * Real.log x ≤ 0.001 * x := by
    calc
      _ ≤ 2 * r^2 * (0.0005 * (x : ℝ) ^ (0.01 : ℝ)) := by gcongr
      _ = 0.001 * (r^2 * (x : ℝ) ^ (0.01 : ℝ)) := by ring
      _ = _ := by
        unfold r
        rw [← Real.rpow_mul_natCast h0.le, ← Real.rpow_add h0]
        norm_num
  have ha := cutoff hx
  refine ⟨z, ?_, ?_, hsmall⟩
  · apply Nat.cast_le (α := ℝ) |>.mp
    nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (z : ℝ)), sq_nonneg ((z : ℝ) - 1)]
  · have h := log_le_harmonic_floor r (by unfold r; positivity)
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
    rw [← Real.log_rpow h0]
    exact h

lemma count {x : ℕ} (hx : (1000 : ℝ) ≤ x) (hl : 1 ≤ Real.log x)
    (he : Real.log x ≤ 0.0005 * (x : ℝ) ^ (0.01 : ℝ)) :
    (((Ioc (9*x/10) x).filter Nat.Prime).card : ℝ) * Real.log x ≤ 0.206 * x := by
  obtain ⟨z, hz, hh, hs⟩ := level hx hl he
  let a := 9*x/10
  have ha : (0.899 : ℝ) * x ≤ a := cutoff hx
  have h₀ : 0 < H z := by linarith
  have h₁ : 0 < Real.log x := by linarith
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos h₀)
  have hb := sieve hz (show a ≤ x by unfold a; omega)
  have hm : ((x : ℝ) - a) * Real.log x ≤ 0.205 * x * H z := by
    nlinarith [mul_le_mul_of_nonneg_right ha h₁.le,
      mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) x)]
  change (((Ioc a x).filter Nat.Prime).card : ℝ) * Real.log x * H z ^ 2 ≤ _
  linarith only [mul_le_mul_of_nonneg_right hb h₁.le, mul_le_mul_of_nonneg_right hm h₀.le,
    mul_le_mul_of_nonneg_right hs (sq_nonneg (H z))]

end ShortSieve
end

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R1_H1_R2.H2 := by
  have he := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.01)).bound
    (by norm_num : (0 : ℝ) < 0.0005)
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 1000),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1), ht.eventually he]
    with x hx hl h
  change (1000 : ℝ) ≤ x at hx
  change 1 ≤ Real.log x at hl
  have h0 : 0 < Real.log x := by linarith
  change ‖Real.log x‖ ≤ 0.0005 * ‖(x : ℝ) ^ (0.01 : ℝ)‖ at h
  rw [Real.norm_of_nonneg h0.le, Real.norm_of_nonneg (by positivity)] at h
  have hc := ShortSieve.count hx hl h
  intro y hy
  let d := 9*x/10 + 1
  let k := y/d
  have hd : (9 : ℝ)*x ≤ 10*d := by exact_mod_cast (show 9*x ≤ 10*d by unfold d; omega)
  have hk : (k : ℝ)*d ≤ y := by exact_mod_cast Nat.div_mul_le_self y d
  have hy' : (10 : ℝ)*x ≤ y := by exact_mod_cast hy
  have hb : (x : ℝ) * (k + 1 : ℝ) ≤ (10 / 9 + 1 / 10) * y := by
    nlinarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) k)]
  apply (le_div_iff₀ (by positivity : 0 < 4 * Real.log x)).mpr
  change _ * ((k : ℝ) + 1) * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (k : ℝ) + 1), hb,
    Nat.cast_nonneg (α := ℝ) y]
