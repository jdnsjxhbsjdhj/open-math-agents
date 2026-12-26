import OMAReductions.R_Erdos385_erdos_385_variants_lb_R1

open Filter Real

namespace OMA.R_Erdos385_erdos_385_variants_lb_R1_H1_R1

/-- Fit a fixed rational interval strictly inside the desired annulus.
This is an elementary density statement, independent of primes. -/
def H1 : Prop := ∀ ε : ℝ, 0 < ε →
  ∃ u v : ℚ, 0 < u ∧ u < v ∧ 2 < (u:ℝ)^2 ∧ (v:ℝ)^2 < 2 + ε

/-- Local Goldbach at the even midpoint one above a prime.
Only fixed rational bands of normalized offsets above √2 are needed. -/
def H2 : Prop := ∀ u v : ℚ, 0 < u → u < v → 2 < (u:ℝ)^2 →
  ∀ᶠ p : ℕ in atTop, p.Prime →
    ∃ t : ℕ, (p+1-t).Prime ∧ (p+1+t).Prime ∧
      (u:ℝ)*√(p:ℝ) ≤ t ∧ (t:ℝ) ≤ (v:ℝ)*√(p:ℝ)

theorem rational_band : H1 := by
  intro ε hε
  obtain ⟨u, hu, hu'⟩ := exists_rat_btwn
    (Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 2) (show (2:ℝ) < 2 + ε by linarith))
  obtain ⟨v, hv, hv'⟩ := exists_rat_btwn hu'
  have h : 0 < (u:ℝ) := lt_trans (by positivity) hu
  refine ⟨u,v,by exact_mod_cast h,by exact_mod_cast hv,?_,?_⟩
  · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg (2:ℝ)]
  · nlinarith [Real.sq_sqrt (show 0 ≤ 2 + ε by linarith)]

theorem main : H1 → H2 → OMA.R_Erdos385_erdos_385_variants_lb_R1.H1 := by
  intro band gold δ hd _hd'
  obtain ⟨u,v,hu,huv,hl,hr⟩ := band δ hd
  have grow : Tendsto (fun p : ℕ => (p:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [gold u v hu huv hl,
    grow.eventually (eventually_gt_atTop (1 / ((u:ℝ)^2 - 2))),
    grow.eventually (eventually_gt_atTop ((v:ℝ)^2 / δ^2))] with p hg hlarge hbal
  intro hp _
  obtain ⟨t,ha,hb,ht,ht'⟩ := hg hp
  have pos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have low := (div_lt_iff₀ (by linarith : 0 < (u:ℝ)^2 - 2)).mp hlarge
  have high := (div_lt_iff₀ (by positivity : 0 < δ^2)).mp hbal
  have lo := pow_le_pow_left₀ (by positivity) ht 2
  have hi := pow_le_pow_left₀ (by positivity) ht' 2
  rw [mul_pow, Real.sq_sqrt pos.le] at lo hi
  have small : (t:ℝ) ≤ δ*p := by
    nlinarith only [hi, mul_lt_mul_of_pos_right high pos, mul_pos hd pos, Nat.cast_nonneg (α := ℝ) t]
  have hsub : t ≤ p+1 := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h.le] at ha
    exact Nat.not_prime_zero ha
  have hs : √((p*p:ℕ):ℝ) = p := by
    rw [Nat.cast_mul, Real.sqrt_mul_self pos.le]
  refine ⟨p+1-t,p+1+t,ha,hb,by omega,?_,?_,?_⟩
  · have h : (((p+1-t)*(p+1+t):ℕ):ℝ) < ((p*p:ℕ):ℝ) := by
      push_cast [Nat.cast_sub hsub]
      linarith only [lo, low]
    exact_mod_cast h
  · rw [hs]
    push_cast [Nat.cast_sub hsub]
    linarith only [hi, mul_lt_mul_of_pos_right hr pos]
  · rw [hs]
    push_cast [Nat.cast_sub hsub]
    linarith only [small]

end OMA.R_Erdos385_erdos_385_variants_lb_R1_H1_R1
