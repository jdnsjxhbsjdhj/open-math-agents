import OMAReductions.R_mo_480537_R1

/-!
# Dyadic counts for square divisors in short intervals

The tail in the reduction by @bigdegenenergy is equivalent, as a family
of estimates, to counting unweighted hits of a remainder condition on one
dyadic interval at a time. The forward estimate uses a small increase in
the exponent paid for by the available slack in the lower bound on y.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_mo_480537_R1_H2_R2

open Finset

/-- The arithmetic input counts only roots in a single block [D,2D).
The constant must be uniform in D as well as in x and y. -/
def H1 : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ α : ℝ, 0 < α → α < 1 → ∃ C : ℝ, 0 < C ∧
    ∀ x y : ℝ, 2 ≤ x → x ^ (θ / 2 + α) < y → y < x → y < x ^ ((1 + θ) / 2) →
    ∀ D : ℝ, 1 ≤ D →
      ((((Ioc ⌊y ^ (1 / (1 + θ))⌋₊ (Nat.sqrt ⌊x⌋₊)).filter
        (fun d => ⌊x⌋₊ % (d ^ 2) < ⌊x⌋₊ - ⌊x - y⌋₊)).filter
        (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D)).card : ℝ) * D ^ θ ≤ C * y

/-- Exact replacement of the inner count by a remainder test on the tail.
It also applies when the original short-interval range is empty. -/
def H2 : Prop :=
  ∀ θ x y : ℝ, 0 < θ → θ < 1 → 1 ≤ y → y ≤ x →
    ∑ d ∈ Ioc ⌊y ^ (1 / (1 + θ))⌋₊ (Nat.sqrt ⌊x⌋₊),
      (d : ℝ) ^ θ * (((Ioc ⌊x - y⌋₊ ⌊x⌋₊).filter (fun n => d ^ 2 ∣ n)).card : ℝ) =
    ∑ d ∈ (Ioc ⌊y ^ (1 / (1 + θ))⌋₊ (Nat.sqrt ⌊x⌋₊)).filter
      (fun d => ⌊x⌋₊ % (d ^ 2) < ⌊x⌋₊ - ⌊x - y⌋₊), (d : ℝ) ^ θ


/-- Quantitative dyadic transfer on an arbitrary finite set of roots.
K solves the geometric recurrence for the loss across successive blocks. -/
theorem dyadic_transfer (s : Finset ℕ) {θ β A K : ℝ}
    (ht : 0 ≤ θ) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hrec : (2:ℝ)^θ + K * (2:ℝ)^(θ-β) = K)
    (hblock : ∀ D : ℝ, 1 ≤ D →
      ((s.filter (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D)).card : ℝ) * D ^ β ≤ A)
    (N : ℕ) (D : ℝ) (hD : 1 ≤ D)
    (hmax : ∀ d ∈ s, (d : ℝ) < 2^N * D) :
    ∑ d ∈ s.filter (fun d : ℕ => D ≤ (d : ℝ)), (d : ℝ) ^ θ ≤ K * A * D ^ (θ-β) := by
  induction N generalizing D with
  | zero =>
    have he : s.filter (fun d : ℕ => D ≤ (d : ℝ)) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro d hd
      have h := hmax d hd
      simp only [pow_zero, one_mul] at h
      exact h.not_ge
    rw [he, sum_empty]
    have : 0 < D := by linarith
    positivity
  | succ N ih =>
    have hD0 : 0 < D := by linarith
    let s₁ := s.filter (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D)
    let s₂ := s.filter (fun d : ℕ => 2*D ≤ (d : ℝ))
    have hu : s.filter (fun d : ℕ => D ≤ (d : ℝ)) = s₁ ∪ s₂ := by
      ext d
      simp only [s₁, s₂, mem_filter, mem_union]
      constructor
      · rintro ⟨hd, h⟩
        rcases lt_or_ge (d : ℝ) (2*D) with hh | hh
        · exact Or.inl ⟨hd, h, hh⟩
        · exact Or.inr ⟨hd, hh⟩
      · rintro (⟨hd, h, _⟩ | ⟨hd, h⟩)
        · exact ⟨hd, h⟩
        · exact ⟨hd, by linarith⟩
    have hdis : Disjoint s₁ s₂ := by
      exact Finset.disjoint_left.mpr fun d hd hd' =>
        ((mem_filter.mp hd).2.2).not_ge (mem_filter.mp hd').2
    have hlow : (∑ d ∈ s₁, (d : ℝ)^θ) ≤ (2:ℝ)^θ * A * D^(θ-β) := by
      calc
        _ ≤ ∑ _d ∈ s₁, (2*D)^θ := sum_le_sum fun d hd =>
          Real.rpow_le_rpow (Nat.cast_nonneg _) (mem_filter.mp hd).2.2.le ht
        _ = (2:ℝ)^θ * ((s₁.card : ℝ)*D^β) * D^(θ-β) := by
          rw [sum_const, nsmul_eq_mul, Real.mul_rpow (by norm_num) hD0.le,
              Real.rpow_sub hD0]
          have hpow : 0 < D^β := by positivity
          field_simp
        _ ≤ _ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hblock D hD) (by positivity)) (by positivity)
    have hhi : (∑ d ∈ s₂, (d : ℝ)^θ) ≤ K*A*(2*D)^(θ-β) := by
      apply ih (2*D) (by linarith)
      intro d hd
      rw [← mul_assoc, ← pow_succ]
      exact hmax d hd
    rw [hu, sum_union hdis]
    refine (add_le_add hlow hhi).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) hD0.le]
    linear_combination A * D^(θ-β) * hrec

/-- Necessity uses the input at exactly the exponent of the desired block. -/
theorem block_necessity (h2 : H2) (h : OMA.R_mo_480537_R1.H2) : H1 := by
  intro θ ht ht1 α ha ha1
  obtain ⟨C, hC, hweight⟩ := h θ ht ht1 α ha ha1
  refine ⟨C, hC, ?_⟩
  intro x y hx hlo hyx hup D hD
  have hy : 1 ≤ y := (Real.one_le_rpow (show 1 ≤ x by linarith)
    (show 0 ≤ θ/2+α by linarith)).trans hlo.le
  have hw := hweight x y hx hlo hyx hup
  rw [h2 θ x y ht ht1 hy hyx.le] at hw
  let s := (Ioc ⌊y ^ (1 / (1 + θ))⌋₊ (Nat.sqrt ⌊x⌋₊)).filter
    (fun d => ⌊x⌋₊ % (d ^ 2) < ⌊x⌋₊ - ⌊x - y⌋₊)
  let t := s.filter (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D)
  calc
    _ = ∑ _d ∈ t, D^θ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ d ∈ t, (d : ℝ)^θ := sum_le_sum fun d hd =>
        Real.rpow_le_rpow (by linarith) (mem_filter.mp hd).2.1 ht.le
    _ ≤ ∑ d ∈ s, (d : ℝ)^θ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => by positivity)
    _ ≤ _ := hw

theorem main : H1 → H2 → OMA.R_mo_480537_R1.H2 := by
  intro h1 h2 θ ht ht1 α ha ha1
  let β := min ((1+θ)/2) (θ+α)
  have htb : θ < β := lt_min (by linarith) (by linarith)
  have hb : 0 < β := ht.trans htb
  have hb1 : β < 1 := (min_le_left _ _).trans_lt (by linarith)
  have hba : β ≤ θ+α := min_le_right _ _
  obtain ⟨C, hC, hcount⟩ := h1 β hb hb1 (α/2) (by linarith) (by linarith)
  have hq : (2:ℝ)^(θ-β) < 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2)
        (show θ-β < 0 by linarith)
  let K := (2:ℝ)^θ / (1 - (2:ℝ)^(θ-β))
  have hden : 0 < 1 - (2:ℝ)^(θ-β) := sub_pos.mpr hq
  have hK : 0 < K := by unfold K; positivity
  have hrec : (2:ℝ)^θ + K * (2:ℝ)^(θ-β) = K := by
    have h : K * (1 - (2:ℝ)^(θ-β)) = (2:ℝ)^θ := div_mul_cancel₀ _ hden.ne'
    linarith
  refine ⟨K*C, by positivity, ?_⟩
  intro x y hx hlo hyx hup
  have hx1 : 1 ≤ x := by linarith
  have hy : 1 ≤ y := (Real.one_le_rpow hx1 (show 0 ≤ θ/2+α by linarith)).trans hlo.le
  have hy0 : 0 < y := by linarith
  have hlb : x ^ (β/2+α/2) < y :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : β/2+α/2 ≤ θ/2+α)).trans_lt hlo
  have hub : y < x ^ ((1+β)/2) :=
    hup.trans_le (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hcut : ⌊y ^ (1 / (1 + β))⌋₊ ≤ ⌊y ^ (1 / (1 + θ))⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hy
      (one_div_le_one_div_of_le (by linarith) (by linarith)))
  rw [h2 θ x y ht ht1 hy hyx.le]
  let s := (Ioc ⌊y ^ (1 / (1 + β))⌋₊ (Nat.sqrt ⌊x⌋₊)).filter
    (fun d => ⌊x⌋₊ % (d ^ 2) < ⌊x⌋₊ - ⌊x - y⌋₊)
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((Nat.sqrt ⌊x⌋₊) : ℝ)
    (by norm_num : (1:ℝ) < 2)
  have hmax (d : ℕ) (hd : d ∈ s) : (d : ℝ) < 2^N * 1 := by
    rw [mul_one]
    exact lt_of_le_of_lt (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hd).1).2) hN
  have hbound := dyadic_transfer s ht.le (mul_nonneg hC.le hy0.le) hK.le hrec
    (hcount x y hx hlb hyx hub) N 1 le_rfl hmax
  rw [Real.one_rpow, mul_one, ← mul_assoc] at hbound
  refine le_trans ?_ hbound
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro d hd
  obtain ⟨hdI, hh⟩ := mem_filter.mp hd
  obtain ⟨hdlo, hdhi⟩ := mem_Ioc.mp hdI
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hcut.trans_lt hdlo, hdhi⟩, hh⟩, ?_⟩
  exact_mod_cast (show 1 ≤ d by omega)

end OMA.R_mo_480537_R1_H2_R2


