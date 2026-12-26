import OMAReductions.R_oeis_a220848_R2_H3_R1
import Mathlib

/-!
A220848, recovery before the doubled-count boundary.

Credit: @qma951654-ctrl
This builds on @PythonProgrammer77's bounds in PR 296012 and
@intellicoins1's inverse proof in PR 142105, including the product
comparison credited there to @tongjingqi. The statement is by @mradon1337.

Write D and s for the divisor counts of m and n, respectively. In this
step we have 5 ≤ s < D < 2s. The larger partner, if it exists, is
recovered from only the LAST TWO partial products of m for 2D ≤ 3s.
The last three suffice for the rest. In particular the first interval
needs just m, D, s, with no query of the input sum or its least prime.

This sharpens the broader suffix recovery from the owner's earlier
batch #278053. No file in that batch is imported here. Both remaining
one-index exclusions are open.
-/

namespace OMA.R_oeis_a220848_R2_H3_R1_H1_R1
open OMA.S_oeis_a220848 Finset DivisorSearch

/-- Recover n from the complete product and the term just before it. -/
def H1 : Prop := ∀ m s : ℕ, 1024 < m → 5 ≤ s → s < m.divisors.card →
  2*m.divisors.card ≤ 3*s →
  let W := (m^m.divisors.card * (m+1)^2 - 1) / m^2
  let n := Nat.nthRoot s W
  m < n → n.divisors.card=s → a m ≠ a n

/-- In the upper interval, also use the least prime of m. -/
def H2 : Prop := ∀ m s : ℕ, 1024 < m → 5 ≤ s → 3*s < 2*m.divisors.card →
  m.divisors.card < 2*s →
  let W := (m^m.divisors.card * (m^2+m+m.minFac)^2 - 1) / m^4
  let n := Nat.nthRoot s W
  m < n → n.divisors.card=s → a m ≠ a n

section
variable {m n p t k u v : ℕ}
lemma submul_divisors {m x y : ℕ} (hm : 0 < m) (h : m = x*y) :
    m.divisors.card ≤ x.divisors.card * y.divisors.card := by
  have hx : 0 < x := by by_contra! he; rw [show x=0 by omega,zero_mul] at h; omega
  have hy : 0 < y := by by_contra! he; rw [show y=0 by omega,mul_zero] at h; omega
  let S := x.divisors ×ˢ y.divisors
  have hs : m.divisors ⊆ S.image (fun z => z.1*z.2) := by
    intro d hd
    have hdv := Nat.dvd_of_mem_divisors hd
    rw [h] at hdv
    obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdv
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha,hx.ne'⟩,
      Nat.mem_divisors.mpr ⟨hb,hy.ne'⟩⟩,rfl⟩
  exact (card_le_card hs).trans (card_image_le.trans_eq (card_product _ _))

lemma min_cube (hm : 1 < m) (hD : 5 ≤ m.divisors.card) : m.minFac^3≤ m := by
  have hp := Nat.minFac_prime hm.ne'
  obtain ⟨w,hw⟩ := Nat.minFac_dvd m
  have hw0 : 0 < w := by
    by_contra! h;rw [show w=0 by omega,mul_zero] at hw;omega
  have ht := submul_divisors (by omega : 0 < m) hw
  rw [Nat.Prime.divisors hp] at ht
  have hh : ({1,m.minFac} : Finset ℕ).card=2 := by
    rw [card_insert_of_notMem (by simpa using hp.ne_one.symm),card_singleton]
  rw [hh] at ht
  have hw1 : 1 < w := by
    by_contra! h
    rw [show w=1 by omega] at ht
    simp at ht
    omega
  have hy : ¬w.Prime := by
    intro he
    rw [Nat.Prime.divisors he,card_insert_of_notMem (by simpa using he.ne_one.symm),
      card_singleton] at ht
    omega
  have hq := Nat.minFac_prime hw1.ne'
  have hw' : w∣m := by exact ⟨_,hw.trans (mul_comm _ _)⟩
  have hwp := Nat.minFac_le_of_dvd hq.one_lt ((Nat.minFac_dvd w).trans hw')
  have hs := (Nat.pow_le_pow_left hwp 2).trans (Nat.minFac_sq_le_self hw0 hy)
  calc
    m.minFac^3 = m.minFac*m.minFac^2 := by ring
    _ ≤ m.minFac*w := Nat.mul_le_mul_left _ hs
    _ = m := hw.symm

lemma leading_lt (hm : 0 < m) (hl : m < n) (he : a m=a n) :
    n^n.divisors.card < (m+1)^m.divisors.card :=
  (OMA.T67Bounds.lower n (by omega)).trans_le
    (he ▸ OMA.T67Bounds.upper m hm : (a n)^2 ≤ (m+1)^m.divisors.card)

lemma low_price (hm : 1024 < m) (hp : p^3 ≤ m) (hn : n^2<(m+1)^3) :
    2*p*n< m^2 := by
  have h1 : 8*p^2< m := by
    by_cases h : p≤8
    · have := Nat.pow_le_pow_left h 2;omega
    have hp0 : 0 < p := by omega
    have he := Nat.mul_lt_mul_of_pos_right (show 8 < p by omega) (show 0 < p^2 by positivity)
    linarith only [hp,he]
  have h2 : (m+1)^3<2*m^3 := by
    have h3 := Nat.mul_le_mul_right (m^2) hm.le
    have h4 := Nat.mul_le_mul_right m hm.le
    linarith
  apply lt_of_pow_lt_pow_left' 2
  have h3 := Nat.mul_le_mul_left (4*p^2) (hn.trans h2).le
  linarith only [h3,Nat.mul_lt_mul_of_pos_right h1 (by positivity : 0< m^3)]

lemma high_price (hm : 1024 < m) (ht : (p*t)^3≤ m^2) (hn : n<(m+1)^2) :
    2*p*t*n< m^3 := by
  have h1 : 4*(p*t)< m := by
    apply lt_of_pow_lt_pow_left' 3
    have h2 := Nat.mul_lt_mul_of_pos_right (show 64< m by omega) (by positivity : 0< m^2)
    linarith only [ht,h2]
  have h2 : (m+1)^2<2*m^2 := by nlinarith
  linarith only [Nat.mul_le_mul_left (2*p*t) (hn.trans h2).le,
    Nat.mul_lt_mul_of_pos_right h1 (by positivity : 0< m^2)]

/-- The subtracted one is important at the open end of the power interval. -/
lemma root_cut (ha : 1< n) (hc : 0<v)
    (lo : (∏ d∈n.divisors,d)*v < (∏ d∈m.divisors,d)*u)
    (up : (∏ d∈m.divisors,d)*u ≤ a n*v) :
    Nat.nthRoot n.divisors.card ((m^m.divisors.card*u^2-1)/v^2)=n := by
  have H := Nat.pow_lt_pow_left lo (by decide : 2≠0)
  have G := Nat.pow_le_pow_left up 2
  rw [mul_pow,mul_pow,OMA.T67Bounds.product_square,OMA.T67Bounds.product_square] at H
  rw [mul_pow,mul_pow,OMA.T67Bounds.product_square] at G
  have h3 := G.trans (Nat.mul_le_mul_right (v^2) (OMA.T67Bounds.upper n (by omega)))
  apply Nat.nthRoot_eq_of_le_of_lt
  · exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)

lemma window {A B X Y r s : ℝ} (ha : 0 < A)
    (hs : 0≤ s) (he : A*(1+r)=B*(1+s))
    (hl : Y*(1+r)≥X) (hu : Y*(1+r)<X+Y*s) (hxy : Y≤ X) :
    B*Y< A*X ∧ A*X≤ B*(1+s)*Y := by
  constructor
  · apply lt_of_mul_lt_mul_right _ (show 0≤1+s by linarith)
    linarith only [congrArg (· * Y) he,mul_lt_mul_of_pos_left hu ha,
      mul_le_mul_of_nonneg_right hxy (mul_nonneg ha.le hs)]
  linarith only [congrArg (· * Y) he,mul_le_mul_of_nonneg_left hl ha.le]

lemma product_positive (m : ℕ) : (0:ℝ) < (↑(∏ d∈m.divisors,d):ℝ) := by
  exact_mod_cast Finset.prod_pos (fun _ h => Nat.pos_of_mem_divisors h)

lemma certified_window (hn : 1 < n) (hc : 0<v)
    {x y : ℝ} (hy : 0≤ y)
    (h1 : (a n:ℝ)=(↑(∏ d∈m.divisors,d):ℝ)*(1+x))
    (h2 : (a n:ℝ)=(↑(∏ d∈n.divisors,d):ℝ)*(1+y))
    (hlt : (v:ℝ)≤ u) (lo : (u:ℝ)≤ v*(1+x)) (up : (v:ℝ)*(1+x)< u+v*y) :
    Nat.nthRoot n.divisors.card ((m^m.divisors.card*u^2-1)/v^2)=n := by
  have a1 := product_positive m
  obtain ⟨ha,hb⟩ := window a1 hy (h1.symm.trans h2) lo up hlt
  rw [←h2] at hb
  exact root_cut hn hc (by exact_mod_cast ha) (by exact_mod_cast hb)

theorem two_terms (hm : 1024 < m) (hl : m< n) (hs : 5≤ n.divisors.card)
    (hc : n.divisors.card< m.divisors.card) (hr : 2*m.divisors.card≤3*n.divisors.card)
    (he : a m=a n) :
    Nat.nthRoot n.divisors.card ((m^m.divisors.card*(m+1)^2-1)/m^2)=n := by
  obtain ⟨p,t,hp,_,_,_,x,hx,hx1,_,_,_,hx2⟩ :=
    leading_tail_bounds (by omega : 3≤ m.divisors.card)
  obtain ⟨_,_,_,_,_,_,y,hy,hy1,_⟩ := leading_tail_bounds (by omega : 3≤ n.divisors.card)
  have hi : n^2<(m+1)^3 := by
    apply lt_of_pow_lt_pow_left' n.divisors.card
    rw [←pow_mul,←pow_mul,mul_comm 2]
    have k := Nat.pow_lt_pow_left (leading_lt (by omega) hl he) (by decide : 2≠0)
    rw [←pow_mul,←pow_mul,mul_comm m.divisors.card] at k
    exact k.trans_le (Nat.pow_le_pow_right (by omega) hr)
  have hd := low_price (p:=p) hm (by rw [hp];exact min_cube (by omega) (by omega)) hi
  have h1 : 2*(p:ℝ)*n<(m:ℝ)^2 := by exact_mod_cast hd
  have h2 : (0:ℝ)< m := by positivity
  have h3 : (0:ℝ)< n := by exact_mod_cast (show 0<n by omega)
  have hy0 : 0≤ y := by by_contra! h;linarith only [hy1,mul_neg_of_pos_of_neg h3 h]
  rw [he] at hx
  apply certified_window (by omega : 1< n) (by omega : 0 < m)
    hy0 hx hy (u:=m+1) (by push_cast;linarith) (by push_cast;linarith)
  push_cast
  apply lt_of_mul_lt_mul_right _ (show 0≤(m:ℝ)*n by positivity)
  linarith only [h1,mul_le_mul_of_nonneg_left hy1 (sq_nonneg (m:ℝ)),
    mul_le_mul_of_nonneg_right hx2 h3.le]

theorem three_terms (hm : 1024 < m) (hl : m< n) (hs : 5≤ n.divisors.card)
    (hr : 3*n.divisors.card<2*m.divisors.card) (hc : m.divisors.card<2*n.divisors.card)
    (he : a m=a n) :
    Nat.nthRoot n.divisors.card ((m^m.divisors.card*(m^2+m+m.minFac)^2-1)/m^4)=n := by
  obtain ⟨p,t,hp,ht,_,_,x,hx,_,_,hx1,hx2,_⟩ := leading_tail_bounds (by omega : 3≤ m.divisors.card)
  obtain ⟨_,_,_,_,_,_,y,hy,hy1,_⟩ := leading_tail_bounds (by omega : 3≤ n.divisors.card)
  have hi : n<(m+1)^2 := by
    apply lt_of_pow_lt_pow_left' n.divisors.card
    rw [←pow_mul]
    exact (leading_lt (by omega) hl he).trans_le (Nat.pow_le_pow_right (by omega) hc.le)
  have h3 := small_divisor_product (by omega : 7 ≤ m.divisors.card) hp ht
  have h1 : 2*(p:ℝ)*t*n<(m:ℝ)^3 := by exact_mod_cast high_price hm h3 hi
  have hm0 : (0:ℝ)< m := by positivity
  have hn0 : (0:ℝ)< n := by exact_mod_cast (show 0<n by omega)
  have hy0 : 0≤ y := by by_contra! h;linarith only [hy1,mul_neg_of_pos_of_neg hn0 h]
  have hu : (m:ℝ)^2*x < m+p+(m:ℝ)^2*y := by
    apply lt_of_le_of_lt hx2
    apply add_lt_add_right
    apply (div_lt_iff₀ hm0).mpr
    apply lt_of_mul_lt_mul_right _ hn0.le
    linarith only [h1,mul_le_mul_of_nonneg_left hy1 (show 0≤(m:ℝ)^3 by positivity)]
  rw [he] at hx
  rw [show 4=2*2 by decide,pow_mul m 2 2]
  rw [←hp]
  apply certified_window (by omega : 1< n) (by positivity : 0 < m^2)
    hy0 hx hy (u:=m^2+m+p) <;> push_cast <;> linarith

end

theorem main : H1 → H2 → OMA.R_oeis_a220848_R2_H3_R1.H1 := by
  intro h1 h2 m n hm hl hs hc hr he
  by_cases h : 2*m.divisors.card ≤ 3*n.divisors.card
  · have ht := h1 m n.divisors.card hm hs hc h
    dsimp only at ht
    rw [two_terms hm hl hs hc h he] at ht
    exact ht hl rfl he
  have hu := lt_of_not_ge h
  have ht := h2 m n.divisors.card hm hs hu hr
  dsimp only at ht
  rw [three_terms hm hl hs hu hr he] at ht
  exact ht hl rfl he

end OMA.R_oeis_a220848_R2_H3_R1_H1_R1
