import OMAReductions.R_Erdos325_erdos_325_variants_weaker_R1_H1_R2

/-! A divisor estimate in the Gaussian integers for fixed power sums. -/
namespace PairEstimate
open Finset UniqueFactorizationMonoid

private def box (N : ℕ) : Finset GaussianInt :=
  ((Icc (-(N : ℤ)) N) ×ˢ (Icc (-(N : ℤ)) N)).image fun p => ⟨p.1,p.2⟩

private lemma inbox (z : GaussianInt) (N : ℕ) (h : z.norm ≤ N) : z ∈ box N := by
  refine mem_image.mpr ⟨(z.re,z.im), ?_, rfl⟩
  simp only [mem_product, mem_Icc]
  rw [Zsqrtd.norm_def] at h
  norm_num at h
  have a : z.re * z.re ≤ N := by nlinarith [sq_nonneg z.im]
  have b : z.im * z.im ≤ N := by nlinarith [sq_nonneg z.re]
  have aux (x : ℤ) (hx : x*x ≤ N) : -(N : ℤ) ≤ x ∧ x ≤ N := by
    constructor <;> nlinarith [show 0 ≤ x*(x+1) by
      rcases le_or_gt 0 x with he|he
      · exact mul_nonneg he (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos he.le (by omega),
      show 0 ≤ x*(x-1) by
        rcases le_or_gt x 0 with he|he
        · exact mul_nonneg_of_nonpos_of_nonpos he (by omega)
        · exact mul_nonneg he.le (by omega)]
  exact ⟨aux _ a, aux _ b⟩

private lemma unitnorm (u : GaussianIntˣ) : (u.val).norm = 1 := by
  have h := Int.isUnit_iff_natAbs_eq.mp ((Zsqrtd.isUnit_iff_norm_isUnit _).mp u.isUnit)
  have := GaussianInt.abs_natCast_norm u.val
  omega

/-- Each divisor is a product of a submultiset of the normalized factors and a unit.
For large primes the norm to the power δ already bounds the number of exponent
choices per factor. The finitely many small primes contribute a constant. -/
private lemma estimate (δ : ℝ) (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : GaussianInt, y ≠ 0 →
      ∃ S : Finset GaussianInt, (∀ x, x ∣ y → x ∈ S) ∧
        (S.card : ℝ) ≤ C * (y.norm : ℝ) ^ δ := by
  let _ : StrongNormalizationMonoid GaussianInt := UniqueFactorizationMonoid.strongNormalizationMonoid
  obtain ⟨N,hN⟩ := exists_nat_gt ((2:ℝ) ^ δ⁻¹)
  let A := max 1 ((2:ℝ)^δ - 1)⁻¹
  have ha : 1 ≤ A := le_max_left _ _
  have hu : 0 < (box 1).card := card_pos.mpr ⟨1,inbox 1 1 (by simp)⟩
  refine ⟨A ^ (box N).card * (box 1).card, by positivity, fun y hy => ?_⟩
  let s := normalizedFactors y
  refine ⟨((Iic s) ×ˢ box 1).image (fun p => p.1.prod * p.2), ?_, ?_⟩
  · intro x hx
    have hn : x ≠ 0 := ne_zero_of_dvd_ne_zero hy hx
    obtain ⟨u,hu'⟩ := prod_normalizedFactors hn
    exact mem_image.mpr ⟨(normalizedFactors x,u.val),mem_product.mpr
      ⟨mem_Iic.mpr ((dvd_iff_normalizedFactors_le_normalizedFactors hn hy).mp hx),
       inbox _ _ (by simp [unitnorm])⟩,hu'⟩
  have nn (p : GaussianInt) : 0 ≤ (p.norm : ℝ) := by exact_mod_cast GaussianInt.norm_nonneg p
  have total : ∏ p ∈ s.toFinset, (p.norm : ℝ) ^ s.count p = y.norm := by
    obtain ⟨u,h⟩ := prod_normalizedFactors hy
    have e : s.prod.norm = y.norm := by
      simpa [Zsqrtd.norm_mul,unitnorm] using congrArg Zsqrtd.norm h
    rw [prod_multiset_count] at e
    have e' : ∏ p ∈ s.toFinset, p.norm ^ s.count p = y.norm := by
      rw [← e]
      exact ((map_prod Zsqrtd.normMonoidHom (fun p => p ^ s.count p) s.toFinset).trans
        (prod_congr rfl fun p _ => map_pow Zsqrtd.normMonoidHom p _)).symm
    exact_mod_cast e'
  have localBound (p : GaussianInt) (hp : p ∈ s.toFinset) (n : ℕ) :
      (n : ℝ) + 1 ≤ (if p ∈ box N then A else 1) * ((p.norm : ℝ)^n)^δ := by
    rw [← Real.rpow_natCast_mul (nn p), mul_comm (n : ℝ), Real.rpow_mul_natCast (nn p)]
    split
    next =>
      have pr := prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp : p ∈ normalizedFactors y)
      have hn := GaussianInt.norm_pos.mpr pr.ne_zero
      have ht : p.norm ≠ 1 := fun he => pr.not_isUnit
        ((Zsqrtd.isUnit_iff_norm_isUnit _).mpr (he.symm ▸ isUnit_one))
      have hl : (2:ℝ) ≤ p.norm := by exact_mod_cast (show (2:ℤ) ≤ p.norm by omega)
      have hd' := Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hd
      have hi : 1 ≤ A * ((2:ℝ)^δ - 1) := by
        rw [← div_le_iff₀ (by linarith), one_div]
        exact le_max_right _ _
      calc
        _ ≤ A * (1 + n * ((2:ℝ)^δ - 1)) := by
          nlinarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) n)]
        _ ≤ A * ((2:ℝ)^δ)^n := by
          gcongr
          simpa using one_add_mul_le_pow (by linarith : -2 ≤ (2:ℝ)^δ - 1) n
        _ ≤ _ := by gcongr
    next h =>
      have hgt : (N:ℝ) < p.norm := by exact_mod_cast lt_of_not_ge (mt (inbox p N) h)
      have hl := Real.rpow_le_rpow (by positivity) (hN.trans hgt).le hd.le
      rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hd.ne', Real.rpow_one] at hl
      rw [one_mul]
      exact le_trans (by simpa [add_comm, one_add_one_eq_two] using one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1) n :
        (n:ℝ)+1 ≤ (2:ℝ)^n) (by gcongr)
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  rw [card_product, Nat.cast_mul, Multiset.card_Iic, Nat.cast_prod, mul_right_comm _ ((box 1).card : ℝ)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  push_cast
  refine (prod_le_prod (by intros; positivity) (fun p hp => localBound p hp (s.count p))).trans ?_
  rw [prod_mul_distrib, ← prod_filter, prod_const, Real.finsetProd_rpow _ _ (fun p _ => pow_nonneg (nn p) _) _, total]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ ha (card_le_card (fun p hp => (mem_filter.mp hp).2)))
    (Real.rpow_nonneg (nn y) _)

/-- Moving the endpoints of a pair inward strictly decreases its power sum. -/
private lemma spread {a b c d k : ℕ} (hk : 2 ≤ k) (hac : a < c) (hcd : c ≤ d)
    (hs : a + b = c + d) : c ^ k + d ^ k < a ^ k + b ^ k := by
  have hdb : d < b := by omega
  have step (n : ℕ) (hn : n ≠ 0) (ih : c^n + d^n ≤ a^n + b^n) :
      c^(n+1) + d^(n+1) < a^(n+1) + b^(n+1) := by
    have ha := Nat.pow_le_pow_left hac.le n
    have hb := Nat.pow_lt_pow_left (show a < b by omega) hn
    have e : (a + b) * a ^ n = (c + d) * a ^ n := by rw [hs]
    have h := Nat.mul_le_mul_left d ih
    simp only [pow_succ]
    zify at h ha hb e hcd hdb ⊢
    linarith only [h, e, mul_pos (sub_pos.mpr hdb) (sub_pos.mpr hb),
      mul_nonneg (sub_nonneg.mpr hcd) (sub_nonneg.mpr ha)]
  induction k, hk using Nat.le_induction with
  | base => exact step 1 one_ne_zero (by simpa using hs.symm.le)
  | succ n hn ih => exact step n (by omega) ih.le

private lemma sorted_unique {a b c d k : ℕ} (hk : 2 ≤ k)
    (hab : a ≤ b) (hcd : c ≤ d) (hs : a + b = c + d)
    (he : a ^ k + b ^ k = c ^ k + d ^ k) : a = c ∧ b = d := by
  rcases lt_trichotomy a c with h|h|h
  · exact absurd (spread hk h hcd hs) (not_lt_of_ge he.le)
  · omega
  · exact absurd (spread hk h hab hs.symm) (not_lt_of_ge he.ge)

/-- Encode each representation by a Gaussian divisor and at most one bit. -/
private lemma count {k m : ℕ} (hk : 3 ≤ k) (F : Finset (ℕ × ℕ))
    (hf : ∀ p ∈ F, p.1 ^ k + p.2 ^ k = m)
    (S : Finset GaussianInt) (hs : ∀ x, x ∣ (m : GaussianInt) → x ∈ S) :
    F.card ≤ S.card * 2 := by
  rcases Nat.even_or_odd k with ⟨n, rfl⟩ | hodd
  · let f : ℕ × ℕ → GaussianInt := fun p => ⟨↑(p.1 ^ n), ↑(p.2 ^ n)⟩
    refine le_trans (card_le_card_of_injOn (s := F) (t := S) f ?_ ?_) (by omega)
    · intro p hp
      have h := hf p hp
      rw [pow_add, pow_add] at h
      have e : (f p).norm = (m : ℤ) := by
        rw [Zsqrtd.norm_def]
        simp only [f, neg_mul, one_mul, sub_neg_eq_add]
        exact_mod_cast h
      apply hs
      refine ⟨star (f p), ?_⟩
      rw [← Zsqrtd.norm_eq_mul_conj, e, Int.cast_natCast]
    · intro p _ q _ he
      have hn : n ≠ 0 := by omega
      apply Prod.ext
      · apply Nat.pow_left_injective hn
        exact Int.ofNat_inj.mp (congrArg Zsqrtd.re he)
      · apply Nat.pow_left_injective hn
        exact Int.ofNat_inj.mp (congrArg Zsqrtd.im he)
  · let f : ℕ × ℕ → GaussianInt × Bool :=
      fun p => (↑(p.1 + p.2), decide (p.1 ≤ p.2))
    suffices F.card ≤ (S ×ˢ (univ : Finset Bool)).card by simpa using this
    apply card_le_card_of_injOn f
    · intro p hp
      refine mem_product.mpr ⟨hs _ ?_, mem_univ _⟩
      change (↑(p.1 + p.2) : GaussianInt) ∣ (m : GaussianInt)
      rw [← hf p hp]
      exact Nat.cast_dvd_cast (hodd.nat_add_dvd_pow_add_pow p.1 p.2)
    · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
      have h := (hf _ hp).trans (hf _ hq).symm
      simp only [f, Prod.mk.injEq, Nat.cast_inj, decide_eq_decide] at he
      dsimp only at h
      by_cases hab : a ≤ b
      · exact Prod.ext_iff.mpr (sorted_unique (by omega) hab (he.2.mp hab) he.1 h)
      · have hr : b ^ k + a ^ k = d ^ k + c ^ k := by omega
        obtain ⟨h₁,h₂⟩ := sorted_unique (by omega) (by omega : b ≤ a)
          (by omega : d ≤ c) (by omega) hr
        exact Prod.ext h₂ h₁

end PairEstimate

open Finset

theorem OMA.solution : OMA.R_Erdos325_erdos_325_variants_weaker_R1_H1_R2.H1 := by
  intro η hη k hk _
  have hk' : 0 < k + k := by omega
  let δ := η / ((k + k : ℕ) : ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨C,hC,hdiv⟩ := PairEstimate.estimate δ hd
  refine ⟨C * 4 ^ δ * 2, by positivity, ?_⟩
  intro B hB m
  let F := (Icc 1 B ×ˢ Icc 1 B).filter fun p => p.1 ^ k + p.2 ^ k = m
  change (F.card : ℝ) ≤ _
  rcases F.eq_empty_or_nonempty with h | ⟨p,hp⟩
  · rw [h, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨hp', he⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_product.mp hp'
  obtain ⟨ha₀,ha₁⟩ := mem_Icc.mp ha
  obtain ⟨hb₀,hb₁⟩ := mem_Icc.mp hb
  have hm : 0 < m := by rw [← he]; positivity
  have hm' : (m : ℝ) ≤ 2 * (B : ℝ) ^ k := by
    rw [← he, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, two_mul]
    gcongr
  obtain ⟨S,hs,hcard⟩ := hdiv (m : GaussianInt) (Nat.cast_ne_zero.mpr hm.ne')
  have hnorm : ((m : GaussianInt).norm : ℝ) ≤ 4 * (B : ℝ) ^ (k + k) := by
    rw [Zsqrtd.norm_natCast, Int.cast_mul, Int.cast_natCast, pow_add]
    calc
      _ ≤ (2 * (B : ℝ) ^ k) * (2 * (B : ℝ) ^ k) := by gcongr
      _ = _ := by ring
  have hpow : ((4 : ℝ) * (B : ℝ) ^ (k+k)) ^ δ = 4 ^ δ * (B : ℝ) ^ η := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul (by positivity),
      show ((k+k : ℕ) : ℝ) * δ = η from mul_div_cancel₀ η (by positivity)]
  calc
    _ ≤ (S.card : ℝ) * 2 := by
      exact_mod_cast PairEstimate.count hk F (fun q hq => (mem_filter.mp hq).2) S hs
    _ ≤ C * ((4 : ℝ) * (B : ℝ) ^ (k+k)) ^ δ * 2 := by
      have hn : 0 ≤ ((m : GaussianInt).norm : ℝ) := by
        exact_mod_cast GaussianInt.norm_nonneg (m : GaussianInt)
      exact mul_le_mul_of_nonneg_right (hcard.trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn hnorm hd.le) hC.le)) (by norm_num)
    _ = _ := by rw [hpow]; ring
