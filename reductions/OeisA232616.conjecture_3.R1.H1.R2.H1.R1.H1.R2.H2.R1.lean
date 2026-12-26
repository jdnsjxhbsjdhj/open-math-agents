import OMAReductions.R_OeisA232616_conjecture_3_R1_H1_R2_H1_R1_H1_R2

-- Reduction OeisA232616.conjecture_3.R1.H1.R2.H1.R1.H1.R2.H2.R1 of step OeisA232616.conjecture_3.R1.H1.R2.H1.R1.H1.R2.H2
-- Credit: @erubboli

/-!
A small-unit obstruction in the nonsquare-exponent case of A232616.
For related primitive normalization on the odd-base branch see
@ordinarybob, https://github.com/lefttosolve2/open-math-agents/pull/138727.
Write z² − x·(x^⌊n/2⌋)² = n and remove the common square g². If the
remaining norm N is not a square, every Pell unit a+b√x of either sign
with a,b positive must satisfy 2a ≤ b²N+2. Otherwise multiplication by
a−b√x, followed by absolute values, strictly decreases the denominator
until it is zero. In particular the obstruction applies with b=1 when
x is one away from a square.

Split at x=N². Above that threshold the reduced ratio must also be a
continued-fraction convergent of √x by Legendre's theorem. The two
residual norm exclusions remain unproved.
-/

namespace OMA.R_OeisA232616_conjecture_3_R1_H1_R2_H1_R1_H1_R2_H2_R1

/-- Bases bounded by the square of the reduced norm. -/
def H1 : Prop := ∀ x n g u v N : ℕ, 1 < x → 1 < n → Even x → n%8=1 →
    ¬ IsSquare x → (x+n)%3=0 → ¬ IsSquare N → 0 < N → 0 < v → u.Coprime v →
    n=g^2*N → x^(n/2)=v*g →
    (∀ a b : ℕ, 0 < b → (a^2=x*b^2+1 ∨ x*b^2=a^2+1) → 2*a ≤ b^2*N+2) →
    x ≤ N^2 → u^2 ≠ x*v^2+N

/-- Larger bases, with the additional continued-fraction constraint. -/
def H2 : Prop := ∀ x n g u v N : ℕ, 1 < x → 1 < n → Even x → n%8=1 →
    ¬ IsSquare x → (x+n)%3=0 → ¬ IsSquare N → 0 < N → 0 < v → u.Coprime v →
    n=g^2*N → x^(n/2)=v*g →
    (∀ a b : ℕ, 0 < b → (a^2=x*b^2+1 ∨ x*b^2=a^2+1) → 2*a ≤ b^2*N+2) →
    N^2 < x → (∃ j : ℕ, (u:ℚ)/v = (Real.sqrt x).convergent j) → u^2 ≠ x*v^2+N

lemma gap {a b x u v N : ℤ} (hu : 0 ≤ u) (hv : 0 < v) (hb : 0 < b)
    (h : |u^2-x*v^2|=N) (he : |a^2-x*b^2|=1) (hs : b^2*N+2 < 2*a) :
    |a*v-b*u| < v := by
  have hN : 0 ≤ N := h ▸ abs_nonneg _
  have ha : 1 < a := by nlinarith [mul_nonneg (sq_nonneg b) hN]
  have hdiff : |(a*v)^2-(b*u)^2| ≤ v^2 + b^2*N := by
    rw [show (a*v)^2-(b*u)^2=(a^2-x*b^2)*v^2-b^2*(u^2-x*v^2) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,he,h,abs_of_nonneg (sq_nonneg v),abs_of_nonneg (sq_nonneg b),one_mul]
  have hnear : |(a*v)^2-(b*u)^2| < (2*a-1)*v^2 := by
    have hc : 0 < 2*a-2 := by omega
    have hh := mul_le_mul_of_nonneg_left (show 1 ≤ v^2 by nlinarith) hc.le
    linarith
  rw [abs_lt] at hnear ⊢
  constructor
  · by_contra! hh
    have hl : (a+1)*v ≤ b*u := by linarith
    have hm := pow_le_pow_left₀ (by positivity : 0 ≤ (a+1)*v) hl 2
    nlinarith only [hm,hnear.1,sq_nonneg v]
  · by_contra! hh
    have hl : b*u ≤ (a-1)*v := by linarith
    have hm := pow_le_pow_left₀ (mul_nonneg hb.le hu) hl 2
    nlinarith only [hm,hnear.2]

/-- Descent works for either sign of the norm and either sign of the unit. -/
lemma descent {a b x N : ℤ} (hb : 0 < b) (he : |a^2-x*b^2|=1)
    (hs : b^2*N+2 < 2*a) (v : ℕ) (u : ℤ) (hu : 0 ≤ u) (h : |u^2-x*(v:ℤ)^2|=N) :
    ∃ w : ℤ, N = w^2 := by
  induction v using Nat.strong_induction_on generalizing u with
  | h v ih =>
    by_cases hz : v = 0
    · subst v
      exact ⟨u,by simpa [abs_of_nonneg (sq_nonneg u)] using h.symm⟩
    have hlt := gap hu (by positivity : 0 < (v:ℤ)) hb h he hs
    let w := a*v-b*u
    have hw : w.natAbs < v := by
      have h' : (w.natAbs:ℤ) < v := by rw [Int.natCast_natAbs]; exact hlt
      exact_mod_cast h'
    refine ih _ hw |a*u-x*b*v| (abs_nonneg _) ?_
    rw [Int.natCast_natAbs,sq_abs,sq_abs]
    unfold w
    rw [show (a*u-x*b*v)^2-x*(a*v-b*u)^2 =
      (a^2-x*b^2)*(u^2-x*(v:ℤ)^2) by ring,abs_mul,he,h,one_mul]

lemma unit_bound {x u v N : ℕ} (he : u^2=x*v^2+N) (hn : ¬ IsSquare N)
    (a b : ℕ) (hb : 0 < b) (hu : a^2=x*b^2+1 ∨ x*b^2=a^2+1) : 2*a ≤ b^2*N+2 := by
  by_contra! bad
  have eq : |(u:ℤ)^2-x*(v:ℤ)^2| = N := by
    have h : (u:ℤ)^2=x*(v:ℤ)^2+N := by exact_mod_cast he
    rw [h,add_sub_cancel_left,abs_of_nonneg (by positivity : 0 ≤ (N:ℤ))]
  have unit : |(a:ℤ)^2-x*(b:ℤ)^2| = 1 := by
    rcases hu with h|h
    · have hm : (a:ℤ)^2=x*(b:ℤ)^2+1 := by exact_mod_cast h
      rw [hm,add_sub_cancel_left,abs_one]
    · have hm : (x:ℤ)*b^2=a^2+1 := by exact_mod_cast h
      rw [hm]; norm_num
  obtain ⟨w,hw⟩ := descent (by exact_mod_cast hb) unit (by exact_mod_cast bad) v u
    (by positivity) eq
  apply hn
  refine ⟨w.natAbs,?_⟩
  have h : (N:ℤ) = (w.natAbs:ℤ) * w.natAbs := by rw [Int.natCast_natAbs,← sq,sq_abs]; exact hw
  exact_mod_cast h

lemma convergent {x u v N : ℕ} (hv : 0 < v) (hN : 0 < N) (hcop : u.Coprime v)
    (he : u^2 = x*v^2+N) (hbig : N^2 < x) :
    ∃ j : ℕ, (u:ℚ)/v = (Real.sqrt x).convergent j := by
  have hden : ((u:ℚ)/v).den = v := by
    have h := Rat.den_div_eq_of_coprime (show 0 < (v:ℤ) by positivity)
      (show (u:ℤ).natAbs.Coprime (v:ℤ).natAbs by simpa using hcop)
    simpa using h
  have hvr : (0:ℝ) < v := by positivity
  have hnr : (0:ℝ) < N := by positivity
  have eq : (u:ℝ)^2 = x*(v:ℝ)^2 + N := by exact_mod_cast he
  have big : (N:ℝ) < Real.sqrt x :=
    (Real.lt_sqrt hnr.le).mpr (by exact_mod_cast hbig)
  have diff : ((u:ℝ)-Real.sqrt x*v)*(u+Real.sqrt x*v) = N := by
    rw [mul_comm,← sq_sub_sq, mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  have low : 0 < (u:ℝ)+Real.sqrt x*v := add_pos_of_nonneg_of_pos (by positivity)
    (mul_pos (hnr.trans big) hvr)
  have pos : 0 < (u:ℝ)-Real.sqrt x*v := pos_of_mul_pos_left (diff.trans_gt hnr) low.le
  have small : 2*(v:ℝ)*((u:ℝ)-Real.sqrt x*v) < 1 := by
    apply lt_of_mul_lt_mul_right _ low.le
    rw [mul_assoc,diff,one_mul]
    linarith [mul_lt_mul_of_pos_right big hvr]
  apply Real.exists_rat_eq_convergent
  rw [hden]
  push_cast
  rw [abs_of_neg (sub_neg.mpr ((lt_div_iff₀ hvr).mpr (sub_pos.mp pos)))]
  field_simp
  linarith

lemma primitive {x z n : ℕ} (hx : 1 < x) (hz : 1 < z) (ho : ¬2 ∣ n)
    (hns : ¬ IsSquare n) (he : x^n+n = z^2) :
    ∃ g u v N : ℕ, 0 < N ∧ 0 < v ∧ u.Coprime v ∧ n=g^2*N ∧ x^(n/2)=v*g ∧
      ¬ IsSquare N ∧ u^2 = x*v^2+N := by
  let g := z.gcd (x^(n/2))
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨u,v,hcop,hz',hv'⟩ := Nat.exists_coprime z (x^(n/2))
  change z = u*g at hz'
  change x^(n/2) = v*g at hv'
  have hv : 0 < v := by
    have h : 0 < v*g := hv'.symm.trans_gt (by positivity)
    exact Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  have hpow : x^n = x*(v*g)^2 := by
    calc
      _ = x^(n/2*2+1) := by congr 1; omega
      _ = _ := by rw [pow_succ',pow_mul,hv']
  rw [hpow,hz'] at he
  have eq : g^2*(x*v^2)+n = g^2*u^2 := by linear_combination he
  have hd : g^2 ∣ n := (Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr
    (show g^2 ∣ g^2*(x*v^2)+n by rw [eq]; exact dvd_mul_right _ _)
  obtain ⟨N,hn⟩ := hd
  have hn0 : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hn; exact ho (hn ▸ dvd_zero _))
  have hN : ¬ IsSquare N := by
    rintro ⟨a,ha⟩
    exact hns ⟨g*a,by rw [hn,ha]; ring⟩
  refine ⟨g,u,v,N,hn0,hv,hcop,hn,hv',hN,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hg 2)
  rw [mul_add,← hn,eq]

theorem main : H1 → H2 → OMA.R_OeisA232616_conjecture_3_R1_H1_R2_H1_R1_H1_R2.H2 := by
  intro small large x z n hx hz hn ho hxe h8 hxs h3 _ hns _ _ he
  obtain ⟨g,u,v,N,hN,hv,hcop,hng,hxg,hns',h⟩ := primitive hx hz ho hns he
  have test := unit_bound h hns'
  rcases le_or_gt x (N^2) with hle | hgt
  · exact small x n g u v N hx hn hxe h8 hxs h3 hns' hN hv hcop hng hxg test hle h
  · exact large x n g u v N hx hn hxe h8 hxs h3 hns' hN hv hcop hng hxg test hgt
      (convergent hv hN hcop h hgt) h

end OMA.R_OeisA232616_conjecture_3_R1_H1_R2_H1_R1_H1_R2_H2_R1
