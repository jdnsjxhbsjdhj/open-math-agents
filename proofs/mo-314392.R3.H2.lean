import OMAReductions.R_mo_314392_R3

/-!
# Proper prime powers in a box

Step mo-314392.R3.H2 of https://mathoverflow.net/questions/314392
Credit: @MonMothma1ABY
The counting argument is due to @tjark (desk note #3128578, reduction #362688).
We encode a point by the prime base, exponent and second coordinate. For the
logarithmic factor we compare a fixed power of the height bound with 2^t.
-/

open Filter Finset
open scoped Classical

namespace ProperPowerBox

/-- Every point counted by the filter is the image of a triple from a
smaller box. Its first coordinate can be recovered since m is positive. -/
lemma box_bound (m c t : ℕ) (hm : 0 < m) :
    ((Icc 1 (t ^ 4) ×ˢ Icc 1 (t ^ 4)).filter
      (fun z => IsPrimePow (m * z.1 + c * z.2) ∧ ¬ (m * z.1 + c * z.2).Prime)).card ≤
      (m+c) * t^2 * (Nat.log 2 ((m+c)*t^4) * t^4) := by
  let codes := Icc 1 ((m+c)*t^2) ×ˢ (Icc 1 (Nat.log 2 ((m+c)*t^4)) ×ˢ Icc 1 (t^4))
  have count : codes.card = (m+c) * t^2 * (Nat.log 2 ((m+c)*t^4) * t^4) := by
    simp [codes, card_product, Nat.card_Icc]
  rw [← count]
  apply card_le_card_of_surjOn (fun z => ((z.1 ^ z.2.1 - c * z.2.2) / m, z.2.2))
  rintro ⟨x,y⟩ hz
  obtain ⟨hxy,pp,np⟩ := mem_filter.mp hz
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  obtain ⟨p,e,hp,he,eq⟩ := (isPrimePow_nat_iff _).mp pp
  change p^e = m*x + c*y at eq
  have he2 : 2 ≤ e := by
    by_contra! h
    rw [show e = 1 by omega, pow_one] at eq
    exact np (eq ▸ hp)
  have cap : p^e ≤ (m+c)*t^4 := by
    rw [eq, add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left m (mem_Icc.mp hx).2)
      (Nat.mul_le_mul_left c (mem_Icc.mp hy).2)
  have base : p ≤ (m+c)*t^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      p^2 ≤ p^e := Nat.pow_le_pow_right hp.pos he2
      _ ≤ (m+c)*t^4 := cap
      _ ≤ (m+c)^2*t^4 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
      _ = ((m+c)*t^2)^2 := by ring
  have expo : e ≤ Nat.log 2 ((m+c)*t^4) :=
    Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hp.two_le e).trans cap)
  refine ⟨(p,e,y), mem_product.mpr ⟨mem_Icc.mpr ⟨hp.pos,base⟩,
    mem_product.mpr ⟨mem_Icc.mpr ⟨he,expo⟩,hy⟩⟩, ?_⟩
  change ((p^e - c*y) / m, y) = (x,y)
  rw [eq, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hm]

/-- Any fixed multiple of the logarithm of the height is eventually below t. -/
lemma log_bound (a b : ℕ) (ha : 0 < a) :
    ∀ᶠ t : ℕ in atTop, b * Nat.log 2 (a*t^4) < t := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt (4*b) (by norm_num : 1 < (2:ℝ))).const_mul
    ((a:ℝ)^b)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)), eventually_gt_atTop 0]
    with t ht tp
  have small : (a*t^4)^b < 2^t := by
    change (a:ℝ)^b * ((t:ℝ)^(4*b) / (2:ℝ)^t) < 1 at ht
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at ht
    rw [mul_pow, ← pow_mul]
    exact_mod_cast ht
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  rw [mul_comm b, pow_mul]
  exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by positivity : a*t^4 ≠ 0)) b).trans_lt small

end ProperPowerBox

theorem OMA.solution : OMA.R_mo_314392_R3.H2 := by
  intro m c K hm
  filter_upwards [ProperPowerBox.log_bound (m+c) (K*(m+c)) (by omega), eventually_gt_atTop 0]
    with t ht tp
  calc
    _ ≤ K * ((m+c)*t^2 * (Nat.log 2 ((m+c)*t^4)*t^4)) :=
      Nat.mul_le_mul_left K (ProperPowerBox.box_bound m c t hm)
    _ = K*(m+c)*Nat.log 2 ((m+c)*t^4) * t^6 := by ring
    _ < t*t^6 := Nat.mul_lt_mul_of_pos_right ht (by positivity)
    _ = t^7 := by ring
