import OMAReductions.R_oeis_a399970_R1_H4_R1
import Mathlib
namespace QuadCount
open Finset
variable {d : ℕ}

theorem halfW [NeZero d] {w : ZMod d} (ev : 2∣d) (hw : w^2=1) : ∃ a, 2*a=1-w := by
  have := congrArg (ZMod.castHom ev (ZMod 2)) hw
  rw [map_pow,map_one,ZMod.pow_card,←ZMod.natCast_zmod_val w,map_natCast] at this
  obtain ⟨k,hk⟩ := ZMod.natCast_eq_one_iff_odd.1 this
  exact ⟨-k,by rw [←ZMod.natCast_zmod_val w,hk];push_cast;ring⟩

private def closed (S : Finset (ZMod d)) : Prop :=
  (∀ a ∈ S, a^2=1) ∧ (∀ a ∈ S, ∀ b ∈ S, a*b ∈ S)

private def grow (S : Finset (ZMod d)) (u : ZMod d) :=
  S ∪ S.image (fun a => u*a)

private theorem enlarge {S : Finset (ZMod d)} {u : ZMod d}
    (c : closed S) (hu : u^2=1) (out : u ∉ S) :
    closed (grow S u) ∧ (grow S u).card = 2*S.card := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · simp only [grow,mem_union,mem_image]
    rintro _ (h|⟨a,h,rfl⟩)
    · exact c.1 _ h
    rw [mul_pow,hu,c.1 _ h,one_mul]
  · simp only [grow,mem_union,mem_image]
    rintro _ (h|⟨a,h,rfl⟩) _ (t|⟨b,t,rfl⟩)
    · exact .inl (c.2 _ h _ t)
    · exact .inr ⟨_,c.2 _ h _ t,mul_left_comm _ _ _⟩
    · exact .inr ⟨_,c.2 _ h _ t,(mul_assoc _ _ _).symm⟩
    rw [mul_mul_mul_comm,←sq,hu,one_mul]
    exact .inl (c.2 _ h _ t)
  rw [grow,card_union_of_disjoint,
    card_image_of_injective _ (IsUnit.of_pow_eq_one hu two_ne_zero).mul_right_injective,two_mul]
  refine disjoint_left.2 fun a h t => out ?_
  obtain ⟨b,hb,rfl⟩ := mem_image.1 t
  have := c.2 _ h _ hb
  rwa [mul_assoc,←sq,c.1 _ hb,mul_one] at this

private theorem sep {x y : ℕ} (a : 0 < x) (b : x < y) (c : x+y < d)
    (hx : (x:ZMod d)^2=1) :
    (x:ZMod d)*y ∉ ({1,-1} : Finset (ZMod d)) := by
  simp only [mem_insert,mem_singleton]
  rintro (h|h)
  · have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (y-x) d).1
      (by rw [Nat.cast_sub b.le];linear_combination x*h-y*hx))
    omega
  have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (x+y) d).1
    (by push_cast;linear_combination x*h-y*hx))
  omega

private lemma survives {x y F : ZMod d} (hx : x^2=1) (xx : ∃ j,2*j=1-x)
    (fx : F*(1+x)≠0 ∧ F*(1-x)≠0) (fy : F*(1+y)≠0 ∧ F*(1-y)≠0) (fxy : F*(x+y)≠0 ∧ F*(x-y)≠0) :
    ∀ a ∈ grow (grow {1,-1} x) y, F*a=F → a=1 := by
  intro a ha e
  obtain ⟨j,hj⟩ := xx
  simp only [grow,mem_union,mem_image,mem_insert,mem_singleton] at ha
  rcases ha with ((rfl|rfl)|⟨b,rfl|rfl,rfl⟩)|⟨b,(rfl|rfl)|⟨_,rfl|rfl,rfl⟩,rfl⟩
  · rfl
  all_goals exfalso
  · exact fx.2 (by linear_combination -j*e-F*hj)
  · exact fx.2 (by linear_combination -e)
  · exact fx.1 (by linear_combination -e)
  · exact fy.2 (by linear_combination -e)
  · exact fy.1 (by linear_combination -e)
  · exact fxy.2 (by linear_combination -x*e+F*y*hx)
  exact fxy.1 (by linear_combination -x*e-F*y*hx)

private lemma proj {S : Finset (ZMod d)} {F : ZMod d} (c : closed S)
    (a : ∀ t ∈ S, F*t=F → t=1) : Set.InjOn (fun t => F*t) ↑S := by
  intro x hx y hy e
  change F*x=F*y at e
  linear_combination y*c.1 x hx-x*a _ (c.2 x hx y hy) (by linear_combination y*e+F*c.1 y hy)

private theorem double [NeZero d] {S : Finset (ZMod d)} {z : ZMod d} (c : closed S)
    (ev : 2∣d) (hz : z^2=1) :
    (S.image (fun a => (1+z)*a)).card * (S.image (fun b => (1-z)*b)).card ≤
    ((univ.filter fun v : ZMod d => v^2=1).image (fun v => ((1+z)*v,(1-z)*v))).card := by
  rw [←card_product]
  apply card_le_card
  rintro ⟨_,_⟩ h
  simp only [mem_product,mem_image] at h
  obtain ⟨⟨x,hx,rfl⟩,y,hy,rfl⟩ := h
  have xy := c.2 x hx y hy
  obtain ⟨k,hk⟩ := halfW ev hz
  obtain ⟨j,hj⟩ := halfW ev (c.1 _ xy)
  refine mem_image.2 ⟨x*(1-2*k*j),mem_filter.2 ⟨mem_univ _,?_⟩,?_⟩
  · linear_combination x^2*(j^2*((2*k-1-z)*hk+hz)+k*((2*j-1-x*y)*hj+c.1 _ xy))+c.1 _ hx
  simp only [Prod.mk.injEq]
  exact ⟨by linear_combination x*(-(j*(1+z))*hk+j*hz),
    by linear_combination x*(-(1-z)*hj-j*hz-j*(1-z)*hk)+(1-z)*y*c.1 _ hx⟩

theorem fiberB [NeZero d] {z : ZMod d} (h4 : 4∣d) (az : ∃ a, 2*a=1-z) :
    2*((univ.filter fun v : ZMod d => v^2=1).image (fun v => ((1+z)*v,(1-z)*v))).card ≤
    (univ.filter fun v : ZMod d => v^2=1).card := by
  obtain ⟨k,rfl⟩ := h4
  obtain ⟨a,ha⟩ := az
  have p := NeZero.pos (4*k)
  have e : (4:ZMod (4*k))*k=0 := by exact_mod_cast ZMod.natCast_self (4*k)
  apply mul_card_image_le_card
  intro w hw
  obtain ⟨v,hv,rfl⟩ := mem_image.1 hw
  refine one_lt_card.2 ⟨v+2*k,?_,v,mem_filter.2 ⟨hv,rfl⟩,fun h => ?_⟩
  · simp only [mem_filter,mem_univ,true_and,Prod.mk.injEq] at hv ⊢
    exact ⟨by linear_combination hv+(v+k)*e,by linear_combination 2*k*ha+(1-a)*e,
      by linear_combination a*e-2*k*ha⟩
  have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (2*k) (4*k)).1
    (by push_cast;linear_combination h))
  omega

theorem many : OMA.R_oeis_a399970_R1_H4_R1.H3 := by
  intro d x y z hd d4 lo xy hi lz hx hy hz
  dsimp only
  rintro ⟨a1,a2,a3,a4⟩ ⟨b1,b2,b3,b4⟩ ⟨pp,pm,mp,mm⟩
  have ev : 2∣d := by omega
  let S : Finset (ZMod d) := {1,-1}
  have c : closed S := ⟨by simp [S],by simp [S]⟩
  have out (u : ℕ) (l : 1 < u) (b : 1+u < d) : (u:ZMod d) ∉ S := by
    simpa [S] using sep one_pos l b (by simp)
  obtain ⟨cx,sx⟩ := enlarge c hx (out x lo (by omega))
  obtain ⟨cy,sy⟩ := enlarge cx hy (by
    simp only [grow,mem_union,mem_image,not_or,not_exists,not_and]
    refine ⟨out y (by omega) (by omega),fun t h e => sep (by omega) xy hi hx ?_⟩
    rwa [←e,←mul_assoc,←sq,hx,one_mul])
  have s : S.card=2 := card_pair (@ZMod.neg_one_ne_one d ⟨by omega⟩).symm
  have size (F : ZMod d) (p : F*(1+x)≠0 ∧ F*(1-x)≠0) (q : F*(1+y)≠0 ∧ F*(1-y)≠0)
      (w : F*(x+y)≠0 ∧ F*(x-y)≠0) : ((grow (grow S x) y).image (F*·)).card=8 := by
    rw [card_image_of_injOn (proj cy (survives hx (halfW ev hx) p q w)),sy,sx,s]
  have r := double cy ev hz
  rw [size _ ⟨a1,a2⟩ ⟨b1,b2⟩ ⟨pp,pm⟩,size _ ⟨a3,a4⟩ ⟨b3,b4⟩ ⟨mp,mm⟩] at r
  exact le_trans (Nat.mul_le_mul_left 2 r) (fiberB d4 (halfW ev hz))

end QuadCount

theorem OMA.solution : OMA.R_oeis_a399970_R1_H4_R1.H3 := QuadCount.many
