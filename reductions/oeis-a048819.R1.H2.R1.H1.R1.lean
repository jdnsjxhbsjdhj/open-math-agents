import OMAReductions.R_oeis_a048819_R1_H2_R1

-- Reduction oeis-a048819.R1.H2.R1.H1.R1 of step oeis-a048819.R1.H2.R1.H1
-- Credit: @marksbuild

/-!
# An integer orbit for the fixed point of Minkowski's question-mark function

See OEIS A048819 and Gayfulin and Shulga, arXiv:1811.10139, Conjecture 1.
We use the crossing interval from PR 47281 and its maximum principle minkBound.
This reduction gives two sufficient integer tests on a single forward orbit.

The current state represents a possible fixed point x via an auxiliary t in [0,1]
with f(t) = 2^m x - j. Its other equation is

    (b (1-t) + d t) (2 f(t) - 1) = u (1-t) + v t.

Here b and d are adjacent Stern-Brocot denominators. Applying a functional
equation updates all four integers by additions and subtractions. If u and v
have the same strict sign, f(t) is strictly on one side of 1/2 so the next bit
is forced. The early ambiguities are handled by finite splitting of both children.
At depth 17 this gives (b,d,u,v) = (1934,697,-1794,-511), j = 55099.

Unconditionally, the next 40000 bits are forced, certified by kernel reduction.
finiteDiameter gives width at most 2^(-40017), and certifiedDigits gives the
first 12000 decimal digits for every possible fixed point in the interval.
For the infinite tail, b v - d u = 2^(m+1) exactly. H1 bounds this determinant
relative to b d. H2 keeps the normalized midpoint value away from zero.
Together these force matching signs at every remaining depth.
-/

namespace OMA.R_oeis_a048819_R1_H2_R1_H1_R1

section
open Set
variable {f : ℝ → ℝ}
  (hc : ContinuousOn f (Icc 0 1))
  (hl : ∀ t ∈ Icc (0 : ℝ) 1, f (t / (1 + t)) = f t / 2)
  (hs : ∀ t ∈ Icc (0 : ℝ) 1, f (1 - t) = 1 - f t)
include hc hl hs

theorem inUnit {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : f x ∈ Icc (0 : ℝ) 1 := by
  have h := OMA.R_oeis_a048819_R1_H2_R1.minkBound f hc hl hs
  have h' := h (1-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩
  exact ⟨by linarith [hs x hx],h x hx⟩

omit hc in
theorem binaryStep {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (∃ y ∈ Icc (0 : ℝ) 1, x = y/(1+y) ∧ f x = f y/2) ∨
    (∃ y ∈ Icc (0 : ℝ) 1, x = 1/(2-y) ∧ f x = (1+f y)/2) := by
  have H (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
      ∃ y ∈ Icc (0 : ℝ) 1, t = y/(1+y) ∧ f t = f y/2 := by
    let y := t/(1-t)
    have hd : 0 < 1-t := by linarith
    have hy : y ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht hd.le, (div_le_iff₀ hd).mpr (by linarith)⟩
    have he : t = y/(1+y) := by
      apply (eq_div_iff (by linarith [hy.1] : 1+y ≠ 0)).mpr
      dsimp only [y]
      field_simp
      ring
    exact ⟨y,hy,he,(congrArg f he).trans (hl _ hy)⟩
  by_cases h : x ≤ 1/2
  · exact Or.inl (H x hx.1 h)
  obtain ⟨z,hz,hx',hf⟩ := H (1-x) (by linarith [hx.2]) (by linarith)
  refine Or.inr ⟨1-z, ⟨by linarith [hz.2],by linarith [hz.1]⟩,?_,?_⟩
  · have hd : 0 < 1+z := by linarith [hz.1]
    rw [show 2-(1-z) = 1+z by ring]
    rw [eq_div_iff hd.ne'] at hx' ⊢
    linarith
  · linarith [hs x hx,hs z hz]

omit hc in
theorem splitCell (b d u v : ℤ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (he : (b*(1-x) + d*x) * (2*f x-1) = u*(1-x) + v*x) :
    (∃ y ∈ Icc (0 : ℝ) 1, f x = f y/2 ∧
        (b*(1-y) + ((b+d : ℤ) : ℝ)*y) * (2*f y-1) =
          ((2*u+b : ℤ) : ℝ)*(1-y) + ((2*(u+v)+b+d : ℤ) : ℝ)*y) ∨
    (∃ y ∈ Icc (0 : ℝ) 1, f x = (1+f y)/2 ∧
        (((b+d : ℤ) : ℝ)*(1-y) + d*y) * (2*f y-1) =
          ((2*(u+v)-b-d : ℤ) : ℝ)*(1-y) + ((2*v-d : ℤ) : ℝ)*y) := by
  rcases binaryStep hl hs hx with ⟨y,hy,hx',hf⟩|⟨y,hy,hx',hf⟩
  · refine Or.inl ⟨y,hy,hf,?_⟩
    have hd : 0 < 1+y := by linarith [hy.1]
    rw [hf,hx'] at he
    push_cast
    field_simp at he
    linear_combination 2 * he
  · refine Or.inr ⟨y,hy,hf,?_⟩
    have hd : 0 < 2-y := by linarith [hy.2]
    rw [hf,hx'] at he
    push_cast
    field_simp at he
    linear_combination 2 * he

omit hc hl hs in
theorem weightedPos {p q x : ℝ} (hp : 0 < p) (hq : 0 < q) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < p*(1-x) + q*x := by
  rcases eq_or_lt_of_le hx.1 with h|h
  · simpa [← h] using hp
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hp.le (sub_nonneg.mpr hx.2)) (mul_pos hq h)

theorem deadCell (b d u v : ℤ) (hb : 0 < b) (hd : 0 < d)
    (h : (b < u ∧ d < v) ∨ (u < -b ∧ v < -d)) :
    ∀ x ∈ Icc (0 : ℝ) 1, (b*(1-x)+d*x)*(2*f x-1) ≠ u*(1-x)+v*x := by
  intro x hx he
  have hg := inUnit hc hl hs hx
  have hw := weightedPos (p := (b:ℝ)) (q := (d:ℝ)) (by exact_mod_cast hb) (by exact_mod_cast hd) hx
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · have hp := weightedPos (p := (u:ℝ)-b) (q := (v:ℝ)-d)
      (by exact_mod_cast sub_pos.mpr h1) (by exact_mod_cast sub_pos.mpr h2) hx
    linarith [mul_nonneg hw.le (sub_nonneg.mpr hg.2)]
  · have hp := weightedPos (p := -(b:ℝ)-u) (q := -(d:ℝ)-v)
      (by exact_mod_cast sub_pos.mpr h1) (by exact_mod_cast sub_pos.mpr h2) hx
    linarith [mul_nonneg hw.le hg.1]

omit hc in
theorem deadSplit (b d u v : ℤ)
    (h0 : ∀ x ∈ Icc (0 : ℝ) 1, (b*(1-x)+((b+d:ℤ):ℝ)*x)*(2*f x-1) ≠
       ((2*u+b:ℤ):ℝ)*(1-x)+((2*(u+v)+b+d:ℤ):ℝ)*x)
    (h1 : ∀ x ∈ Icc (0 : ℝ) 1, (((b+d:ℤ):ℝ)*(1-x)+d*x)*(2*f x-1) ≠
       ((2*(u+v)-b-d:ℤ):ℝ)*(1-x)+((2*v-d:ℤ):ℝ)*x) :
    ∀ x ∈ Icc (0 : ℝ) 1, (b*(1-x)+d*x)*(2*f x-1) ≠ u*(1-x)+v*x := by
  intro x hx he
  rcases splitCell hl hs b d u v hx he with ⟨y,hy,_,he⟩|⟨y,hy,_,he⟩
  · exact h0 y hy he
  · exact h1 y hy he

end

section
open Set
variable {f : ℝ → ℝ}
  (hc : ContinuousOn f (Icc 0 1))
  (hl : ∀ t ∈ Icc (0 : ℝ) 1, f (t / (1 + t)) = f t / 2)
  (hs : ∀ t ∈ Icc (0 : ℝ) 1, f (1 - t) = 1 - f t)
include hc hl hs

set_option maxHeartbeats 1500000 in
theorem seed {x : ℝ} (hx : x ∈ Ioo (2/5 : ℝ) (3/7)) (hfx : f x = x) :
    ∃ t ∈ Icc (0 : ℝ) 1, f t = 131072*x - 55099 ∧
     (((1934:ℤ):ℝ)*(1-t)+((697:ℤ):ℝ)*t)*(2*f t-1) =
       (((-1794):ℤ):ℝ)*(1-t)+(((-511):ℤ):ℝ)*t := by
  have hx0 : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have e0 : (((1:ℤ):ℝ)*(1-x)+((1:ℤ):ℝ)*x)*(2*f x-1) =
      (((-1):ℤ):ℝ)*(1-x)+((1:ℤ):ℝ)*x := by rw [hfx]; norm_num; ring
  rcases splitCell hl hs 1 1 (-1) 1 hx0 (by norm_num at e0 ⊢; exact e0) with
    ⟨t1,hx1,h1,e1⟩|⟨z,hz,hz1,hz2⟩
  swap
  · have hh := inUnit hc hl hs hz
    linarith only [hz1,hh.1,hh.2,hx.1,hx.2,hfx]
  have g1 : f t1 = 2*x - 0 := by linarith only [h1,hfx]
  rcases splitCell hl hs 1 2 (-1) 2 hx1 (by norm_num at e1 ⊢; exact e1) with
    ⟨z,hz,hz1,hz2⟩|⟨t2,hx2,h2,e2⟩
  · have hh := inUnit hc hl hs hz
    linarith only [hz1,hh.1,hh.2,hx.1,hx.2,g1]
  have g2 : f t2 = 4*x - 1 := by linarith only [h2,g1]
  rcases splitCell hl hs 3 2 (-1) 2 hx2 (by norm_num at e2 ⊢; exact e2) with
    ⟨z,hz,hz1,hz2⟩|⟨t3,hx3,h3,e3⟩
  · have hh := inUnit hc hl hs hz
    linarith only [hz1,hh.1,hh.2,hx.1,hx.2,g2]
  have g3 : f t3 = 8*x - 3 := by linarith only [h3,g2]
  rcases splitCell hl hs 5 2 (-3) 2 hx3 (by norm_num at e3 ⊢; exact e3) with
    ⟨t4,hx4,h4,e4⟩|⟨z,hz,hz1,hz2⟩
  swap
  · have hh := inUnit hc hl hs hz
    linarith only [hz1,hh.1,hh.2,hx.1,hx.2,g3]
  have g4 : f t4 = 16*x - 6 := by linarith only [h4,g3]
  rcases splitCell hl hs 5 7 (-1) 5 hx4 (by norm_num at e4 ⊢; exact e4) with
    ⟨z,hz,hz1,hz2⟩|⟨t5,hx5,h5,e5⟩
  · exact ((deadSplit hl hs 5 12 3 20
      (by have aux := (deadCell hc hl hs 5 17 11 63 (by decide) (by decide) (by decide)); norm_num at aux ⊢; exact aux)
      (by have aux := (deadCell hc hl hs 17 12 29 28 (by decide) (by decide) (by decide)); norm_num at aux ⊢; exact aux)) z hz (by norm_num at hz2 ⊢; exact hz2)).elim
  have g5 : f t5 = 32*x - 13 := by linarith only [h5,g4]
  rcases splitCell hl hs 12 7 (-4) 3 hx5 (by norm_num at e5 ⊢; exact e5) with
    ⟨t6,hx6,h6,e6⟩|⟨z,hz,hz1,hz2⟩
  swap
  · exact ((deadSplit hl hs 19 7 (-21) (-1)
      (by have aux := (deadSplit hl hs 19 26 (-23) (-18)
      (by have aux := (deadSplit hl hs 19 45 (-27) (-37)
      (by have aux := (deadSplit hl hs 19 64 (-35) (-64)
      (by have aux := (deadCell hc hl hs 19 83 (-51) (-115) (by decide) (by decide) (by decide)); norm_num at aux ⊢; exact aux)
      (by have aux := (deadCell hc hl hs 83 64 (-281) (-192) (by decide) (by decide) (by decide)); norm_num at aux ⊢; exact aux)); norm_num at aux ⊢; exact aux)
      (by have aux := (deadCell hc hl hs 64 45 (-192) (-119) (by decide) (by decide) (by decide)); norm_num at aux ⊢; exact aux)); norm_num at aux ⊢; exact aux)
      (by have aux := (deadCell hc hl hs 45 26 (-127) (-62) (by decide) (by decide) (by decide)); norm_num at aux ⊢; exact aux)); norm_num at aux ⊢; exact aux)
      (by have aux := (deadCell hc hl hs 26 7 (-70) (-9) (by decide) (by decide) (by decide)); norm_num at aux ⊢; exact aux)) z hz (by norm_num at hz2 ⊢; exact hz2)).elim
  have g6 : f t6 = 64*x - 26 := by linarith only [h6,g5]
  rcases splitCell hl hs 12 19 4 17 hx6 (by norm_num at e6 ⊢; exact e6) with
    ⟨z,hz,hz1,hz2⟩|⟨t7,hx7,h7,e7⟩
  · exact ((deadCell hc hl hs 12 31 20 73 (by decide) (by decide) (by decide)) z hz (by norm_num at hz2 ⊢; exact hz2)).elim
  have g7 : f t7 = 128*x - 53 := by linarith only [h7,g6]
  rcases splitCell hl hs 31 19 11 15 hx7 (by norm_num at e7 ⊢; exact e7) with
    ⟨z,hz,hz1,hz2⟩|⟨t8,hx8,h8,e8⟩
  · exact ((deadCell hc hl hs 31 50 53 102 (by decide) (by decide) (by decide)) z hz (by norm_num at hz2 ⊢; exact hz2)).elim
  have g8 : f t8 = 256*x - 107 := by linarith only [h8,g7]
  rcases splitCell hl hs 50 19 2 11 hx8 (by norm_num at e8 ⊢; exact e8) with
    ⟨z,hz,hz1,hz2⟩|⟨t9,hx9,h9,e9⟩
  · exact ((deadCell hc hl hs 50 69 54 95 (by decide) (by decide) (by decide)) z hz (by norm_num at hz2 ⊢; exact hz2)).elim
  have g9 : f t9 = 512*x - 215 := by linarith only [h9,g8]
  rcases splitCell hl hs 69 19 (-43) 3 hx9 (by norm_num at e9 ⊢; exact e9) with
    ⟨t10,hx10,h10,e10⟩|⟨z,hz,hz1,hz2⟩
  swap
  · exact ((deadSplit hl hs 88 19 (-168) (-13)
      (by have aux := (deadCell hc hl hs 88 107 (-248) (-255) (by decide) (by decide) (by decide)); norm_num at aux ⊢; exact aux)
      (by have aux := (deadCell hc hl hs 107 19 (-469) (-45) (by decide) (by decide) (by decide)); norm_num at aux ⊢; exact aux)) z hz (by norm_num at hz2 ⊢; exact hz2)).elim
  have g10 : f t10 = 1024*x - 430 := by linarith only [h10,g9]
  rcases splitCell hl hs 69 88 (-17) 8 hx10 (by norm_num at e10 ⊢; exact e10) with
    ⟨t11,hx11,h11,e11⟩|⟨z,hz,hz1,hz2⟩
  swap
  · exact ((deadSplit hl hs 157 88 (-175) (-72)
      (by have aux := (deadCell hc hl hs 157 245 (-193) (-249) (by decide) (by decide) (by decide)); norm_num at aux ⊢; exact aux)
      (by have aux := (deadCell hc hl hs 245 88 (-739) (-232) (by decide) (by decide) (by decide)); norm_num at aux ⊢; exact aux)) z hz (by norm_num at hz2 ⊢; exact hz2)).elim
  have g11 : f t11 = 2048*x - 860 := by linarith only [h11,g10]
  rcases splitCell hl hs 69 157 35 139 hx11 (by norm_num at e11 ⊢; exact e11) with
    ⟨z,hz,hz1,hz2⟩|⟨t12,hx12,h12,e12⟩
  · exact ((deadCell hc hl hs 69 226 139 574 (by decide) (by decide) (by decide)) z hz (by norm_num at hz2 ⊢; exact hz2)).elim
  have g12 : f t12 = 4096*x - 1721 := by linarith only [h12,g11]
  rcases splitCell hl hs 226 157 122 121 hx12 (by norm_num at e12 ⊢; exact e12) with
    ⟨z,hz,hz1,hz2⟩|⟨t13,hx13,h13,e13⟩
  · exact ((deadCell hc hl hs 226 383 470 869 (by decide) (by decide) (by decide)) z hz (by norm_num at hz2 ⊢; exact hz2)).elim
  have g13 : f t13 = 8192*x - 3443 := by linarith only [h13,g12]
  rcases splitCell hl hs 383 157 103 85 hx13 (by norm_num at e13 ⊢; exact e13) with
    ⟨z,hz,hz1,hz2⟩|⟨t14,hx14,h14,e14⟩
  · exact ((deadCell hc hl hs 383 540 589 916 (by decide) (by decide) (by decide)) z hz (by norm_num at hz2 ⊢; exact hz2)).elim
  have g14 : f t14 = 16384*x - 6887 := by linarith only [h14,g13]
  rcases splitCell hl hs 540 157 (-164) 13 hx14 (by norm_num at e14 ⊢; exact e14) with
    ⟨t15,hx15,h15,e15⟩|⟨z,hz,hz1,hz2⟩
  swap
  · exact ((deadSplit hl hs 697 157 (-999) (-131)
      (by have aux := (deadCell hc hl hs 697 854 (-1301) (-1406) (by decide) (by decide) (by decide)); norm_num at aux ⊢; exact aux)
      (by have aux := (deadCell hc hl hs 854 157 (-3114) (-419) (by decide) (by decide) (by decide)); norm_num at aux ⊢; exact aux)) z hz (by norm_num at hz2 ⊢; exact hz2)).elim
  have g15 : f t15 = 32768*x - 13774 := by linarith only [h15,g14]
  rcases splitCell hl hs 540 697 212 395 hx15 (by norm_num at e15 ⊢; exact e15) with
    ⟨z,hz,hz1,hz2⟩|⟨t16,hx16,h16,e16⟩
  · exact ((deadCell hc hl hs 540 1237 964 2451 (by decide) (by decide) (by decide)) z hz (by norm_num at hz2 ⊢; exact hz2)).elim
  have g16 : f t16 = 65536*x - 27549 := by linarith only [h16,g15]
  rcases splitCell hl hs 1237 697 (-23) 93 hx16 (by norm_num at e16 ⊢; exact e16) with
    ⟨z,hz,hz1,hz2⟩|⟨t17,hx17,h17,e17⟩
  · exact ((deadSplit hl hs 1237 1934 1191 2074
      (by have aux := (deadCell hc hl hs 1237 3171 3619 9701 (by decide) (by decide) (by decide)); norm_num at aux ⊢; exact aux)
      (by have aux := (deadCell hc hl hs 3171 1934 3359 2214 (by decide) (by decide) (by decide)); norm_num at aux ⊢; exact aux)) z hz (by norm_num at hz2 ⊢; exact hz2)).elim
  have g17 : f t17 = 131072*x - 55099 := by linarith only [h17,g16]
  exact ⟨t17,hx17,g17,by norm_num at e17 ⊢; exact e17⟩

end

section
open Function
theorem orbitInvariant (n : ℕ) :
    let step := fun z : ℤ × ℤ × ℤ × ℤ =>
      let (b,d,u,v) := z
      if 0 < u+v then (b+d,d,2*(u+v)-b-d,2*v-d)
      else (b,b+d,2*u+b,2*(u+v)+b+d)
    let z := step^[n] (1934,697,-1794,-511)
    0 < z.1 ∧ 0 < z.2.1 ∧ z.1*z.2.2.2-z.2.1*z.2.2.1 = (2:ℤ)^(n+18) := by
  intro step
  induction n with
  | zero => norm_num [Function.iterate_zero_apply]
  | succ n ih =>
    rw [iterate_succ_apply']
    generalize step^[n] (1934,697,-1794,-511) = z at ih ⊢
    obtain ⟨b,d,u,v⟩ := z
    dsimp only at ih
    obtain ⟨hb,hd,he⟩ := ih
    rw [show n.succ+18 = n+18+1 by omega,pow_succ]
    dsimp only [step]
    split <;> dsimp only <;> refine ⟨by omega,by omega,?_⟩ <;> linear_combination 2 * he

theorem signsFromBounds (b d u v k : ℤ)
    (hb : 0 < b) (hd : 0 < d) (hk : 0 < k)
    (he : 0 < b*v-d*u) (hg : k*(b*v-d*u) < b*d) (ha : b+d ≤ k*|u+v|) :
    (0 < u ∧ 0 < v) ∨ (u < 0 ∧ v < 0) := by
  by_cases h : 0 ≤ u+v
  · rw [abs_of_nonneg h] at ha
    have hu : 0 < u := by
      by_contra! h'
      have h1 := mul_nonneg (show 0 ≤ k*(b+d) by positivity) (neg_nonneg.mpr h')
      linarith only [mul_le_mul_of_nonneg_left ha hb.le,hg,h1,sq_nonneg b]
    have hv : 0 < b*v := by linarith [mul_pos hd hu]
    exact Or.inl ⟨hu,pos_of_mul_pos_right hv hb.le⟩
  · rw [abs_of_neg (not_le.mp h)] at ha
    have hv : v < 0 := by
      by_contra! h'
      have h1 := mul_nonneg (show 0 ≤ k*(b+d) by positivity) h'
      linarith only [mul_le_mul_of_nonneg_left ha hd.le,hg,h1,sq_nonneg d]
    have hu : d*u < 0 := by linarith [mul_neg_of_pos_of_neg hb hv]
    exact Or.inr ⟨neg_of_mul_neg_right hu hd.le,hv⟩

end

section
open Set Function
variable {f : ℝ → ℝ}
  (hc : ContinuousOn f (Icc 0 1))
  (hl : ∀ t ∈ Icc (0 : ℝ) 1, f (t / (1 + t)) = f t / 2)
  (hs : ∀ t ∈ Icc (0 : ℝ) 1, f (1 - t) = 1 - f t)
include hc hl hs

theorem forcedStep (b d u v : ℤ)
    (hb : 0 < b) (hd : 0 < d) (h : (0 < u ∧ 0 < v) ∨ (u < 0 ∧ v < 0))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (he : (b*(1-x) + d*x) * (2*f x-1) = u*(1-x) + v*x) :
    let z := if 0 < u+v then (b+d,d,2*(u+v)-b-d,2*v-d)
             else (b,b+d,2*u+b,2*(u+v)+b+d)
    ∃ y ∈ Icc (0 : ℝ) 1, f y = 2*f x - (if 0 < u+v then 1 else 0) ∧
     (z.1*(1-y)+z.2.1*y)*(2*f y-1) = z.2.2.1*(1-y)+z.2.2.2*y := by
  have hw := weightedPos (p := (b:ℝ)) (q := (d:ℝ)) (by exact_mod_cast hb) (by exact_mod_cast hd) hx
  have hr := splitCell hl hs b d u v hx he
  rcases h with ⟨hu,hv⟩|⟨hu,hv⟩
  · have hh := weightedPos (p := (u:ℝ)) (q := (v:ℝ))
      (by exact_mod_cast hu) (by exact_mod_cast hv) hx
    simp only [if_pos (add_pos hu hv)]
    rcases hr with ⟨y,hy,hx',ht⟩|⟨y,hy,hx',ht⟩
    · have hlt : 0 < 2*f x-1 := pos_of_mul_pos_right (he.trans_gt hh) hw.le
      linarith [(inUnit hc hl hs hy).2]
    · exact ⟨y,hy,by linarith,ht⟩
  · have hh := weightedPos (p := -(u:ℝ)) (q := -(v:ℝ))
      (by exact_mod_cast neg_pos.mpr hu) (by exact_mod_cast neg_pos.mpr hv) hx
    simp only [if_neg (by omega : ¬ 0 < u+v)]
    rcases hr with ⟨y,hy,hx',ht⟩|⟨y,hy,hx',ht⟩
    · exact ⟨y,hy,by linarith,ht⟩
    · have hlt : 2*f x-1 < 0 := neg_of_mul_neg_right (by linarith only [he,hh]) hw.le
      linarith [(inUnit hc hl hs hy).1]

end

section
open Function
theorem prefixCheck (N : ℕ) (step : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ × ℤ × ℤ)
    (a : ℤ × ℤ × ℤ × ℤ)
    (ok : (Nat.rec (motive := fun _ => (ℤ × ℤ × ℤ × ℤ) × Bool) (a,true)
       (fun _ z => (step z.1,z.2 && decide ((0 < z.1.2.2.1 ∧ 0 < z.1.2.2.2) ∨
                                      (z.1.2.2.1 < 0 ∧ z.1.2.2.2 < 0)))) N).2 = true) :
    ∀ i < N, let z := step^[i] a;
              (0 < z.2.2.1 ∧ 0 < z.2.2.2) ∨ (z.2.2.1 < 0 ∧ z.2.2.2 < 0) := by
  let R (n : ℕ) := Nat.rec (motive := fun _ => (ℤ × ℤ × ℤ × ℤ) × Bool) (a,true)
    (fun _ z => (step z.1,z.2 && decide ((0 < z.1.2.2.1 ∧ 0 < z.1.2.2.2) ∨
                                   (z.1.2.2.1 < 0 ∧ z.1.2.2.2 < 0)))) n
  have he (n) : (R n).1 = step^[n] a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change step (R n).1 = _
      rw [ih,iterate_succ_apply']
  change (R N).2 = true at ok
  induction N with
  | zero => intro i hi; omega
  | succ N ih =>
    change ((R N).2 && decide ((0 < (R N).1.2.2.1 ∧ 0 < (R N).1.2.2.2) ∨
                               ((R N).1.2.2.1 < 0 ∧ (R N).1.2.2.2 < 0))) = true at ok
    rw [Bool.and_eq_true,decide_eq_true_eq,he] at ok
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
    · exact ih ok.1 _ h
    · exact ok.2

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 150000 in
theorem early :
    let step := fun z : ℤ × ℤ × ℤ × ℤ =>
      let (b,d,u,v) := z
      if 0 < u+v then (b+d,d,2*(u+v)-b-d,2*v-d)
      else (b,b+d,2*u+b,2*(u+v)+b+d)
    ∀ i < 40000, let z := step^[i]  (1934,697,-1794,-511);
                  (0 < z.2.2.1 ∧ 0 < z.2.2.2) ∨ (z.2.2.1 < 0 ∧ z.2.2.2 < 0) := by
  intro step
  apply prefixCheck
  unfold step
  decide +kernel

end

section
open Set Function
variable {f : ℝ → ℝ}
  (hc : ContinuousOn f (Icc 0 1))
  (hl : ∀ t ∈ Icc (0 : ℝ) 1, f (t / (1 + t)) = f t / 2)
  (hs : ∀ t ∈ Icc (0 : ℝ) 1, f (1 - t) = 1 - f t)
include hc hl hs

theorem tagWindow (n : ℕ) :
    let step := fun z : ℤ × ℤ × ℤ × ℤ =>
      let (b,d,u,v) := z
      if 0 < u+v then (b+d,d,2*(u+v)-b-d,2*v-d)
      else (b,b+d,2*u+b,2*(u+v)+b+d)
    let T (i : ℕ) := step^[i] (1934,697,-1794,-511)
    (∀ i < n, let z := T i; (0 < z.2.2.1 ∧ 0 < z.2.2.2) ∨ (z.2.2.1 < 0 ∧ z.2.2.2 < 0)) →
    let R (m : ℕ) := Nat.rec (motive := fun _ => (ℤ × ℤ × ℤ × ℤ) × ℤ)
      ((1934,697,-1794,-511),55099)
      (fun _ z => (step z.1,2*z.2 + if 0 < z.1.2.2.1 + z.1.2.2.2 then 1 else 0)) m
    ∀ x ∈ Ioo (2/5 : ℝ) (3/7), f x = x →
      ∃ y ∈ Icc (0 : ℝ) 1, f y = 2^(n+17)*x-(R n).2 ∧
       ((T n).1*(1-y)+(T n).2.1*y)*(2*f y-1) = (T n).2.2.1*(1-y)+(T n).2.2.2*y := by
  intro step T h R
  have hr (m : ℕ) : (R m).1 = T m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change step (R m).1 = _
      rw [ih]
      exact (Function.iterate_succ_apply' step m _).symm
  induction n with
  | zero =>
    intro x hx hfx
    obtain ⟨y,hy,he,hc⟩ := seed hc hl hs hx hfx
    exact ⟨y,hy,by norm_num [R]; exact he,hc⟩
  | succ n ih =>
    have hj := ih (fun i hi => h i (by omega))
    have inv := orbitInvariant n
    change 0 < (T n).1 ∧ 0 < (T n).2.1 ∧ _ at inv
    let bit : ℤ := if 0 < (T n).2.2.1 + (T n).2.2.2 then 1 else 0
    have hj' : (R n.succ).2 = 2*(R n).2+bit := by
      change 2*(R n).2 + (if 0 < (R n).1.2.2.1 + (R n).1.2.2.2 then 1 else 0) = _
      rw [hr]
    intro x hx hfx
    obtain ⟨t,ht,he,ht'⟩ := hj _ hx hfx
    obtain ⟨y,hy,hf,hy'⟩ := forcedStep hc hl hs _ _ _ _ inv.1 inv.2.1 (h n (by omega)) ht ht'
    refine ⟨y,hy,?_,?_⟩
    · rw [hf,he,hj',show n.succ+17 = n+17+1 by omega,pow_succ]
      dsimp only [bit]
      push_cast
      ring
    · have ht'' : T n.succ = step (T n) := Function.iterate_succ_apply' step n _
      rw [ht'']
      exact hy'


omit hc hl hs in
theorem tagInside (a b : ℕ) (j D : ℤ) (x y : ℝ)
    (hy : y ∈ Icc (0:ℝ) 1) (he : y = 2^a*x-j)
    (h : D*2^a ≤ j*10^b ∧ (j+1)*10^b < (D+1)*2^a) :
    (D:ℝ) ≤ 10^b*x ∧ 10^b*x < D+1 := by
  have hlo : (D:ℝ)*2^a ≤ j*10^b := by exact_mod_cast h.1
  have hhi : ((j:ℝ)+1)*10^b < (D+1)*2^a := by exact_mod_cast h.2
  have hp : (0:ℝ) < 2^a := by positivity
  have hq : (0:ℝ) < 10^b := by positivity
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith only [hlo,mul_le_mul_of_nonneg_left (show (j:ℝ) ≤ 2^a*x by linarith [hy.1]) hq.le]
  · apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [hhi,mul_le_mul_of_nonneg_left (show 2^a*x ≤ (j:ℝ)+1 by linarith [hy.2]) hq.le]

end

section
open Set Function
variable {f : ℝ → ℝ}
  (hc : ContinuousOn f (Icc 0 1))
  (hl : ∀ t ∈ Icc (0 : ℝ) 1, f (t / (1 + t)) = f t / 2)
  (hs : ∀ t ∈ Icc (0 : ℝ) 1, f (1 - t) = 1 - f t)
include hc hl hs

theorem diameter (n : ℕ) :
    let step := fun z : ℤ × ℤ × ℤ × ℤ =>
      let (b,d,u,v) := z
      if 0 < u+v then (b+d,d,2*(u+v)-b-d,2*v-d)
      else (b,b+d,2*u+b,2*(u+v)+b+d)
    (∀ i < n, let z := step^[i] (1934,697,-1794,-511);
      (0 < z.2.2.1 ∧ 0 < z.2.2.2) ∨ (z.2.2.1 < 0 ∧ z.2.2.2 < 0)) →
    ∀ x ∈ Ioo (2/5 : ℝ) (3/7), f x = x →
    ∀ y ∈ Ioo (2/5 : ℝ) (3/7), f y = y → 2^(n+17)*|x-y| ≤ 1 := by
  intro _ h x hx hfx y hy hfy
  have hj := tagWindow hc hl hs n h
  obtain ⟨r,hr,h1,_⟩ := hj x hx hfx
  obtain ⟨s,hS,h2,_⟩ := hj y hy hfy
  have h3 := inUnit hc hl hs hr
  have h4 := inUnit hc hl hs hS
  rw [← abs_of_pos (by positivity : 0 < (2:ℝ)^(n+17)), ← abs_mul, abs_le]
  constructor <;> linarith [h3.1,h3.2,h4.1,h4.2]

end

section
open Set Function
variable {f : ℝ → ℝ}
  (hc : ContinuousOn f (Icc 0 1))
  (hl : ∀ t ∈ Icc (0 : ℝ) 1, f (t / (1 + t)) = f t / 2)
  (hs : ∀ t ∈ Icc (0 : ℝ) 1, f (1 - t) = 1 - f t)
include hc hl hs


set_option maxHeartbeats 15000000 in
set_option maxRecDepth 150000 in
theorem certifiedDigits {x : ℝ} (hx : x ∈ Ioo (2/5 : ℝ) (3/7)) (hfx : f x = x) :
    let D : ℤ := 420372339423223075640993006646221873949189866600611871291654664686553370885979080355743905603928336494431901558352197016188612954445005868821528442174959549641877608043581696435081713199344829577412369034495784548146510812882613222693871819351440585246082815955246057063130359638590728598007321461866241351747128630494351879352706761278498340612890145519891513353229200831367156192800451868695771913700710893719538870153719136883518420370760392546925262507696525610642936423541223237341770449985469404985094571306988369154599360595902575440311569380310368457941924385471292790267603672736236566840195696951659917809102369811519724720155214068886557689803872352591975959508170389025130629231510020996869081868599806813477242342465924101070284223790343978099050166850494699087113432363336880551379342244154680934582622002727231595186090085216345953674198540666569984374895491133755080475438306369090387701478106337449584546183080117003776941857654383576576988451201558162017367518428159069546614917259622502943631599285810420058070534814975544160518013038758698206376280838924746306666234990412908963985758664644977561675616355219710797096424696453974859293798178570459843341841037855714351489986002894455756302133633015223096470596287776024181804771060027034142159226126020777944825929451172998759543365262797369150437333742236485794113813413706913556863316830545711147210324662325140783122578786907088415737361919325410865989063977242840283201758691574043627960685174727339644481851366660240786940744500667549977114831795113268242658911704612306198007810339065029474609251127739401052249378855471533472877140770413189479169361766449357709448509752988419780839358311048655765586397123723018309821097971221477608242875490374802698149869848152212717248443025729759937056859860913464149395421024481637148500339247491090198989326475862539240163076080291705500066613314546005392834698838815657844760829034415074619273834015375683414928680438657386405467495967510990668816703159584514028365440316839968420659655134295296519582126171065860162262533134169881905093241274208327384308088253692518001564850732357763373275265462017579758570525522031661552011719151055071873270058275864638171587245625695727358523713973808869324064318548876984096052828741335115946499601399471466623524695150839871772708646160336790481455703864460184637353091969466505447932955853233612992738019998591503145697882300003395194486889377952656734457401247016687976115851344161790243655987617008395803465162530674917535458977255318939088351635483544438449332020890412173564647100292752576742972592894801375985336753985019179076321385929678705559808036168168587794633989101438608702172532408584390999719009969067980921317426526510756193507569705691302509043042958482515715861559021060564191033969450214143799851055137610620383140950879098199122278954581370442014675029760468109684419278077316187338447387721101394310163623529188319686601957569553388536994788458688863297159432467434140278715504386661062692289383519584546082523270602403626837923835757909554660861337134885196354709216293722117202973961022631707148540221252333054170903640895634456423783083501506478429684026249368573384952383223279834457540197291493566768967734800313826171284817200597339472430308496901292722091303449422911058114536318020646252961485949194906585651481911969427522231439772943204085698510495679620903198181281130505453583124949267092247825327540281285596890837090463214029426352736181503223007070612316833082335555704116273036218341688644545860805402938739354158944963826811250652485276381266824591119592045028466605139027038402193137944625003121828835628020764287945648809053909126108463938495474778001972799349541194947969802191678093056010914194740136501945721259485769804857467551325126415318129046921416434233536290250140619420217724220156997295614035175654094618075243562457647184852653173234144725048240149074280534717120223286684713689270049245815001974609569236586207865278850045719699289677759105785231834818567513921119730680208691338991832406213405980271756232463786550076587869697610300755144674346823578896093261861684748150145257673274813187747758787849809290353873107726668448850971745530442703927608076278667002112293738446277883053502573136071606726622673305970788032871527083769050936918237666479932285595087836582850254774349157373269307416591059893399654848886309325654475981520638589274292624613731130242775132833456176699592316989380749438425823237811948022917054578578836618377065345609190930011698271708090460908243479016721261397849740177032600710874636091061334102615448568915695381461891751222305855111605183431614878628004702386742223052928494145894083910352710948958027637365811359448433808390861709539758109257020892651950832557852830118886446914510626284481804449559702675232651571993544157724163119852122592059665884766199994124882498040933827486516407102646638035759035199650548832335786991327947194672971341321612207959752629666221393912293772431328695065483631011169590860883620573290091301667432179856981977776620865056630331393945882643853561902124455646072264717463492815766122595649783513333634129052684626012974486687523446887115670542157668484419663069628160121065489563194580215171772407143671483590330365003234422542654796074533824603581570518341516480041716174278233775033991898058752326312775114934759268465578462778764429569854180073123538803310104040161230088901843395049804122495056249846878461165879001279582640585643799382980206399831501381577318229677732456597703591923627273409349470568134749034644148318376666206317369521331060708384004123119802125228917618678967240196414575449730473057196600061054095894921116269235089820869044614802672889836286537749397407230036816546851626166496810517257851180947719587053102064727941708155932420715238996913383735229248215364558016772409703798443329538787790256367694034869567609904040085496773744387249676632749950979745447451342208918321955064847931906515473590612031188608272737257710927008208996203217242860610586438078438426605132433911452328815573789828843939145167288761793781349508839477615948623280400726001054860367005041040237630138981324146592524151932346111128424216838391018465848756179544817586076499657345939052984512505105762817527552295806995522813679158380492023102222384749835089267372487306981238272879519141684814726680460347681458540384079084448128663132209037486007493493546641455564863873580083158202173501898171849696731620469236791125603414088707925228476494756828481414825988892925860022146955018392541499108514784388284733217142650968543823428762027323534061743759103859384033330746494106011136782960883016910823206188984338691490941604313771388930024080517434971698351547309274474978221828039491995671855819295100882450111408324249707353431711215564490226160695637039898399877540974533072845003957737675915100709100439231759834097988786853943240573849300564071531165309671440607601339649389829600446967389590519160831839577463165114975654109646155249667060511251383493020778344781178598921902754948856507674021982238414610678928464430755900209109675344804028031396479618295515375085804653669369581480316746281597920666538014944303870306311240365484534975137989195527418513074242698089821784240144851440061095357437397619084081686011800799343822907666727513274392862969015726200586438244708018541488384416194992189739266796099453497228923260856550038628615717794045845068429690252688636530523842903714095542099802143728941073556579027563422748525138201384578784061884078748396943067041481084693547954461790015976805759604876525191917357159935394592148609506775324967789015389928499114691473736382322086415929931209702732313572193058193115965091263811016039023546537215298081105045978632947651653841753808605684908580147206577843596189493737825682370854645645260956464752073383489536295366012609713809046481026227034948117817474457863992717345664538105466569227867505470427853753808882964797101961411363855101373666092715651647545079167649420305807156370783011785273939100134849997013218967383204850965142723969707661130987002248018291573132077409208050082427216979864429938314615676149182254385458858103146091932968980085980316641367654433275553993695047950984322156464187228721834966385443959834599257600429818872965925687504733517644011891535637428816543532886929028767198053929093917014783598228784940553989716836835783244096522156635884537176828872132453827524638060045419019860933580873379712550182671476821588100371819456601903733785400512634091096130807297670294299890919028903287977813719782576179058090040285508515978993764875054167241643039743148014034080898318673927931341738321565116597467506501738695820329184002831645209028116834425429664414719497594114631223110410978814042810988432481362495723657169747918794506591550448118641606722134697241180274711100139519739820160211345118777696827386440113518028070804933376268218124372844608074140883344630199733787766642196379223360037963000248014515393659128203638882602274402820386720560233749273711897168557705836753335615317290568983286678499065585807362413974664612431863741346733731661887766407289167957847022922722858999672070162892109769042325807023968501636058319096756781711453458582166984557912616665710377953120458276984570194632564312430256649107903257922948282142418643115355890385448263195377132879203391253514304619659537931268959632764578749188158153506373314455055969554981916981367087084031312975755306288053666983719190821406091110370605124556901846404038411255751260701167162942233201700159973387507803781346400767832198363223933439178329303014673255436992772500613078418689945984292714210518513027554660860423009540505306158325588411504432314406787184722292965875702276707981071782309554250056142437023795663801452928853803137024618492970834515367915384643698869648086220542021657633516591765394409392315841558856605255365899411822747617958198275951463257921801276387944509595635263189915749144202988088158979889106607066547666237031789908705920116856371351228642732818572148296881095079591496541963649718970889741462092961614473696149533959219667876230714879218282195481795525603053279676070206862170518186251280584086524961475098163689748408098981535280790067370151119739264052444309738510551051583839023038603644356198490192895478931936585417408033446510243779235250925698281981977298478906348880534083010303490465793789431982608959851422703184235683351337334850562348531489534650215305399664051504932669565880877581449500047491794676894488808246316157450130634851244339000057586891424459317499366872215047485274403223623568496253327543527690647674606359259956436332614209035912439820545639788549090959666371789729735420083688930231338097230239956022310470039722224663198426898941774138534723757134866402923519157715738546026652873371745628445310758256403693617860544975628530894634286827369773753845548262531344099902027545690348013459018771948049086027356170285004963150272494285083595988961825675240980943363415453748120107250576396946840008464278465815249596183937915045141454682376416766191807423039317257053164900340891478784569410917388867173119318785372686660855192182550404925451002738391947984641502361539442851950365380875135294112018101048780377913822067100053811492185429214840543948498570276741346403238284383163662721956894564262309081373933951316326332403473384185261676556789682211590828633078608864283338864809885268809378729694753559501455822976693008609770958366867939857692444464453223599346635562851353979272958995540000168776172507360936547314060785914912912273843784426215922699193950174229918559877125954467166023128880075024445415286435845046197017070361765615519377532964311328725248037468682606936579700874392256025981547599066125562697975134127278540305316337412935402269699430043712135392700567587314726582375617835928469640306806682133734899053790854199598390924535717567956127275298594773111562289829328686718303486274694483313239553666078495267217271601391203973897407951755318381577487331345341007270351751470479086212938308990268914389058987460754789309078801709207451537746095328129570649702087619631451930328324
    (D:ℝ) ≤ 10^12000*x ∧ 10^12000*x < D+1 := by
  intro D
  obtain ⟨t,ht,ht',_⟩ := tagWindow hc hl hs 40000 early x hx hfx
  refine tagInside _ 12000 _ D x (f t) (inUnit hc hl hs ht) ht' ?_
  unfold D
  decide +kernel

end

open Set Function

/-- All fixed points in the crossing interval are at distance at most 2^(-40017)
from each other. This finite assertion uses neither of the hypotheses below. -/
theorem finiteDiameter {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 1))
    (hl : ∀ t ∈ Icc (0 : ℝ) 1, f (t / (1 + t)) = f t / 2)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, f (1 - t) = 1 - f t) :
    ∀ x ∈ Ioo (2/5 : ℝ) (3/7), f x = x →
    ∀ y ∈ Ioo (2/5 : ℝ) (3/7), f y = y → 2^40017*|x-y| ≤ 1 :=
  diameter hc hl hs 40000 early

/-- Growth of the product of adjacent denominators on one integer orbit. -/
def H1 : Prop := ∀ n : ℕ, 40000 ≤ n →
    let step := fun z : ℤ × ℤ × ℤ × ℤ =>
      let (b,d,u,v) := z
      if 0 < u+v then (b+d,d,2*(u+v)-b-d,2*v-d)
      else (b,b+d,2*u+b,2*(u+v)+b+d)
    let z := step^[n] (1934,697,-1794,-511)
    ((n:ℤ)+17)^2 * 2^(n+18) < z.1*z.2.1

/-- Separation from the midpoint on the same orbit. -/
def H2 : Prop := ∀ n : ℕ, 40000 ≤ n →
    let step := fun z : ℤ × ℤ × ℤ × ℤ =>
      let (b,d,u,v) := z
      if 0 < u+v then (b+d,d,2*(u+v)-b-d,2*v-d)
      else (b,b+d,2*u+b,2*(u+v)+b+d)
    let z := step^[n] (1934,697,-1794,-511)
    z.1+z.2.1 ≤ ((n:ℤ)+17)^2 * |z.2.2.1+z.2.2.2|

theorem main : H1 → H2 → OMA.R_oeis_a048819_R1_H2_R1.H1 := by
  intro h₁ h₂ f hc hl hs x hx hfx y hy hfy
  have H (n : ℕ) : 2^(n+17)*|x-y| ≤ 1 := by
    refine diameter hc hl hs n ?_ x hx hfx y hy hfy
    intro i hi
    by_cases h : i < 40000
    · exact early i h
    · have ht := orbitInvariant i
      refine signsFromBounds _ _ _ _ (((i:ℤ)+17)^2) ht.1 ht.2.1 (by positivity) ?_ ?_ ?_
      · rw [ht.2.2]
        positivity
      · rw [ht.2.2]
        exact h₁ i (by omega)
      · exact h₂ i (by omega)
  by_contra hne
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n,hn⟩ := exists_nat_gt (1/|x-y|)
  have ht : n < 2^(n+17) := lt_trans (show n < n+17 by omega) (Nat.lt_two_pow_self)
  have ht' : (n:ℝ) < 2^(n+17) := by exact_mod_cast ht
  exact ((div_lt_iff₀ hp).mp (hn.trans ht')).not_ge (H n)

end OMA.R_oeis_a048819_R1_H2_R1_H1_R1
