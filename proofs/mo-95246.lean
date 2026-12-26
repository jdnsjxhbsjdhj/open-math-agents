import OMAStatements.S_mo_95246

/-!
# One torus surgery changes smoothability

Source: https://mathoverflow.net/questions/95246/surgering-locally-flat-tori-in-4-manifolds
Credit: @Cameron-Lyons

Use the surgery presentation in the statement. Tube S² × {pt} to itself
locally to obtain a torus retaining a geometric dual sphere. Its normal
Euler number is zero. In S² × S² the exterior is simply connected since
the meridian normally generates its fundamental group and bounds the
punctured dual. Hence its boundary spin character is unique. Along a
meridian a product framing makes one full turn relative to a frame
over the disk, giving the 1 in fills. All boundary changes here are
linear with determinant one, so pullback just precomposes the character.
The two proposed meridians differ by the old meridian. One precludes
spin extension.

The new summand is simply connected by van Kampen (the boundary
surjects onto the tube group). Additivity of Euler characteristic and
Novikov additivity give b₂ = 2, signature zero. By Wu's formula it
has odd form. The proof below treats every possible integral binary
matrix of determinant -1 and this parity, including reduction to a
primitive null basis.

The block is the orthogonal complement of a vector of norm -1 in
the unimodular form I(8,1), as witnessed by stable. This gives a
positive even unimodular lattice of rank 8. By Freedman's realization
and classification take 2r copies of its simply connected manifold.
Their Kirby-Siebenmann terms cancel in pairs. Before surgery the
indefinite spin form has rank 16r+2 and signature 16r, contradicting
Furuta's Theorem 1 for any smoothing. After surgery the lattice
becomes I(16r+1,1) and the Kirby-Siebenmann invariant remains zero.
Freedman's classification gives the homeomorphism to the smooth sum
of 16r+1 projective planes and one oppositely oriented projective plane.

References for these topological inputs:
M. Furuta, Monopole equation and the 11/8-conjecture (2001), Theorem 1.
Friedl, Nagel, Orson, Powell, The foundations of four-manifold theory
(2025), Theorem 12.2 and the discussion of Kirby-Siebenmann invariants.
-/

namespace OMA.S_mo_95246

open Function Filter Set
open scoped Classical Topology BigOperators ContDiff

noncomputable section

/-! ## Explicit boundary homeomorphisms and smooth lifts -/

def winds (k : ℤ) : Wind ≃+ Wind where
  toFun x := (x.2.2,x.2.1,k*x.2.2-x.1)
  invFun x := (k*x.1-x.2.2,x.2.1,x.1)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp; ring

def onCover (k : ℤ) : Plane ≃ₜ Plane where
  toFun x := (x.2.2,x.2.1,(k : ℝ)*x.2.2-x.1)
  invFun x := ((k : ℝ)*x.1-x.2.2,x.2.1,x.1)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def onTube (k : ℤ) : Tor ≃ₜ Tor where
  toFun x := (x.2.2,x.2.1,k • x.2.2-x.1)
  invFun x := (k • x.1-x.2.2,x.2.1,x.1)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma reglue (k : ℤ) : reattach k (winds k) (onTube k) := by
  refine ⟨fun x => rfl,onCover k,?_,?_,fun _ => rfl,fun x => ?_,fun x w => ?_⟩ <;> dsimp [onCover]
  any_goals fun_prop
  · rw [← zsmul_eq_mul]; rfl
  · simp [winds,integral]
    ring

/-! ## The positive even block and its stable integral isometry -/

lemma block_even (x : Block) : Even (e8 x) := by
  have h : ∀ z : ZMod 2, z^2 = z := by decide
  rw [← ZMod.intCast_eq_zero_iff_even]
  push_cast [e8,dots,eighth,h]
  linear_combination (x.2 : ZMod 2) * ZMod.natCast_self 2

lemma nine (x : Block) :
    9*e8 x = x.2^2 + (3*eighth x-x.2)^2 + ∑ i, (3*x.1 i-x.2)^2 := by
  simp only [e8,dots,eighth,Fin.sum_univ_seven]
  ring

lemma block_pos (x : Block) (hx : x ≠ 0) : 0 < e8 x := by
  have h := nine x
  have hs := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (3*x.1 i-x.2)
  have hq := sq_nonneg (3*eighth x-x.2)
  by_contra hn
  have ht : x.2 = 0 := by nlinarith
  refine hx (Prod.ext (funext fun i => ?_) ht)
  have := Finset.single_le_sum (fun j _ => sq_nonneg (3*x.1 j-x.2)) (Finset.mem_univ i)
  rw [ht] at this hs h hq
  change x.1 i = 0
  nlinarith

def stable : (Block × ℤ) ≃+ (Block × ℤ) where
  toFun p := ((fun i => p.1.1 i + p.2,eighth p.1 + p.2),p.1.2+3*p.2)
  invFun p := let c := 3*p.2 - (∑ i, p.1.1 i) - p.1.2; ((fun i => p.1.1 i - c,p.2-3*c),c)
  left_inv p := by ext <;> simp [eighth,Fin.sum_univ_seven] <;> ring
  right_inv p := by ext <;> simp [eighth,Fin.sum_univ_seven] <;> ring
  map_add' p q := by ext <;> simp [eighth,Fin.sum_univ_seven] <;> ring

lemma stable_form (x : Block) (t : ℤ) :
    dots (stable (x,t)).1 - (stable (x,t)).2^2 = e8 x - t^2 := by
  simp [stable,e8,dots,eighth,Fin.sum_univ_seven]
  ring

/-! ## Diagonalizing arbitrarily many blocks against one negative square -/

def splitPile (n : ℕ) : Pile (n+1) × ℤ ≃+ Block × Pile n × ℤ where
  toFun v := (v.1 0,(fun i => v.1 i.succ),v.2)
  invFun v := (Fin.cons v.1 v.2.1,v.2.2)
  left_inv v := by
    refine Prod.ext (funext fun i => ?_) rfl
    cases i using Fin.cases <;> simp
  right_inv v := by simp
  map_add' _ _ := rfl

def swapFront (X Y Z : Type) [Add X] [Add Y] [Add Z] :
    X × Y × Z ≃+ Y × X × Z where
  toFun v := (v.2.1,v.1,v.2.2)
  invFun v := (v.2.1,v.1,v.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def extend {n : ℕ} (L : Pile n × ℤ ≃+ Pile n × ℤ) :
    Pile (n+1) × ℤ ≃+ Pile (n+1) × ℤ :=
  (splitPile n).trans
    (((AddEquiv.refl Block).prodCongr L).trans
      ((swapFront Block (Pile n) ℤ).trans
        (((AddEquiv.refl (Pile n)).prodCongr stable).trans
          ((swapFront (Pile n) Block ℤ).trans (splitPile n).symm))))

lemma pile_iso (n : ℕ) : ∃ L : Pile n × ℤ ≃+ Pile n × ℤ, ∀ v t,
    (∑ i, dots ((L (v,t)).1 i)) - (L (v,t)).2^2 =
      (∑ i, e8 (v i)) - t^2 := by
  induction n with
  | zero => exact ⟨AddEquiv.refl _,by intros; simp⟩
  | succ n ih =>
    obtain ⟨L,hL⟩ := ih
    refine ⟨extend L,?_⟩
    intro v t
    let u : Pile n := fun i => v i.succ
    let p := L (u,t)
    let q := stable (v 0,p.2)
    change (∑ i, dots ((Fin.cons q.1 p.1 : Pile (n+1)) i)) - q.2^2 =
      (∑ i, e8 (v i)) - t^2
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ (fun i => e8 (v i))]
    simp only [Fin.cons_zero,Fin.cons_succ]
    have ha : (∑ i, dots (p.1 i)) - p.2^2 = (∑ i : Fin n, e8 (v i.succ)) - t^2 := hL u t
    have hb : dots q.1 - q.2^2 = e8 (v 0) - p.2^2 := stable_form _ _
    linarith

def binary (h : ℤ) : ℤ × ℤ ≃+ ℤ × ℤ where
  toFun v := (v.1 + h*v.2 + v.2,v.1 + h*v.2)
  invFun v := (v.2 - h*(v.1-v.2),v.1-v.2)
  left_inv v := by apply Prod.ext <;> dsimp <;> ring
  right_inv v := by apply Prod.ext <;> dsimp <;> ring
  map_add' v w := by apply Prod.ext <;> simp <;> ring

lemma odd_iso (n : ℕ) {m : ℤ} (hm : Odd m) :
    ∃ L : Body n ≃+ Body n, ∀ v, form m v = diagonal (L v) := by
  obtain ⟨h,rfl⟩ := hm
  obtain ⟨L,hL⟩ := pile_iso n
  let e := (AddEquiv.refl (Pile n)).prodCongr (binary h)
  let r := swapFront (Pile n) ℤ ℤ
  refine ⟨e.trans (r.trans (((AddEquiv.refl ℤ).prodCongr L).trans r.symm)),?_⟩
  intro v
  let t := v.2.1 + h*v.2.2
  let p := L (v.1,t)
  have H : (∑ i, dots (p.1 i)) - p.2^2 = (∑ i, e8 (v.1 i)) - t^2 := hL v.1 t
  change form (2*h+1) v = (∑ i, dots (p.1 i)) + (t+v.2.2)^2 - p.2^2
  unfold form
  calc
    _ = ((∑ i, e8 (v.1 i)) - t^2) + (t+v.2.2)^2 := by unfold t; ring
    _ = _ := by rw [← H]; ring

/-! ## Binary unimodular forms from arbitrary coordinates -/

lemma primitive_null (a b c : ℤ) (hd : a*c-b^2 = -1) :
    ∃ p q r s : ℤ, p*s-q*r = 1 ∧ quad a b c (p,q) = 0 := by
  by_cases ha : a = 0
  · exact ⟨1,0,0,1,by norm_num,by simp [quad,ha]⟩
  obtain ⟨g,p,q,hg,h1,hp,rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right (1-b) ha)
  refine ⟨p,q,-Int.gcdB p q,Int.gcdA p q,by linarith [Int.gcd_eq_gcd_ab p q],
    mul_left_cancel₀ (by omega : (g:ℤ) ≠ 0) ?_⟩
  simp only [quad]
  linear_combination -q*(p*g+b+1)*hp + q*hd


def changeBasis (p q r s : ℤ) (h : p*s-q*r = 1) : (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun v := (p*v.1 + r*v.2,q*v.1 + s*v.2)
  invFun v := (s*v.1 - r*v.2,p*v.2 - q*v.1)
  left_inv v := by
    apply Prod.ext <;> dsimp
    · linear_combination v.1 * h
    · linear_combination v.2 * h
  right_inv v := by
    apply Prod.ext <;> dsimp
    · linear_combination v.1 * h
    · linear_combination v.2 * h
  map_add' v w := by apply Prod.ext <;> simp <;> ring

def reflect (z : ℤ) (h : z*z = 1) : (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun v := (z*v.1,v.2)
  invFun v := (z*v.1,v.2)
  left_inv v := by simp [← mul_assoc,h]
  right_inv v := by simp [← mul_assoc,h]
  map_add' v w := by simp [mul_add]

lemma normal_plane (a b c : ℤ) (hd : a*c-b^2 = -1) :
    ∃ (m : ℤ) (L : (ℤ × ℤ) ≃+ (ℤ × ℤ)), ∀ v, quad a b c (L v) =
      2*v.1*v.2 + m*v.2^2 := by
  obtain ⟨p,q,r,s,hk,h0⟩ := primitive_null a b c hd
  let z := a*p*r+b*(p*s+q*r)+c*q*s
  let m := quad a b c (r,s)
  have hz : z*z = 1 := by
    calc
      _ = quad a b c (p,q)*m - (a*c-b^2)*(p*s-q*r)^2 := by
        simp only [z,m,quad]; ring
      _ = 1 := by rw [hd,hk,h0]; ring
  refine ⟨m,(reflect z hz).trans (changeBasis p q r s hk),?_⟩
  intro v
  change quad a b c (p*(z*v.1)+r*v.2,q*(z*v.1)+s*v.2) = _
  calc
    _ = quad a b c (p,q)*(z*v.1)^2 + 2*(z*z)*v.1*v.2 + m*v.2^2 := by
      simp only [z,m,quad]; ring
    _ = _ := by rw [h0,hz]; ring

/-! ## All compatible output forms -/

lemma all_odd (n : ℕ) {χ : Spin} (hχ : ¬ fills χ) {a b c : ℤ}
    (h : compatible χ a b c) :
    ∃ L : Body n ≃+ Body n, ∀ v, after a b c v = diagonal (L v) := by
  obtain ⟨m,D,hD⟩ := normal_plane a b c h.1
  have hm : Odd m := Int.not_even_iff_odd.1 fun he => hχ (h.2.1 fun v => by
    obtain ⟨w,rfl⟩ := D.surjective v
    rw [hD]
    exact ((even_two_mul _).mul_right _).add (he.mul_right _))
  obtain ⟨L,hL⟩ := odd_iso n hm
  let T := (AddEquiv.refl (Pile n)).prodCongr D
  refine ⟨T.symm.trans L,fun v => ?_⟩
  obtain ⟨w,rfl⟩ := T.surjective v
  rw [AddEquiv.trans_apply,T.symm_apply_apply,← hL]
  change (∑ i, e8 (w.1 i)) + quad a b c (D w.2) = form m w
  rw [hD]
  unfold form
  ring

end

end OMA.S_mo_95246

open OMA.S_mo_95246 in
theorem OMA.solution : type_of% @OMA.S_mo_95246.main := by
  refine ⟨⟨block_even,block_pos,stable,stable_form⟩,⟨AddMonoidHom.mk' (fun x : Wind => (x.2.2 : ZMod 2))
    (by simp),0,fun x => by simp⟩,fun r hr => ⟨⟨fun v => ((Finset.even_sum _ fun _ _ => block_even _).add
    ((even_two_mul _).mul_right _)).add (Even.zero.mul_right _),by simp [Module.finrank_pi_fintype]; omega⟩,?_⟩⟩
  rintro χ ⟨b,hb⟩
  suffices ∃ k : ℤ, (k = 0 ∨ k = 1) ∧ b (1,0) + k ≠ 1 by
    obtain ⟨k,hk,h⟩ := this
    have hn : ¬ fills (χ.comp (winds k).toAddMonoidHom) := fun ⟨c,hc⟩ =>
      h (by simpa [winds,hb,Prod.mk_zero_zero] using hc (0,0,1))
    exact ⟨k,winds k,onTube k,hk,reglue k,hn,⟨1,0,-1,by norm_num,
      iff_of_false (fun h => by simpa [quad] using h (1,0)) hn⟩,fun _ _ _ => all_odd _ hn⟩
  by_cases he : b (1,0) = 1
  exacts [⟨1,.inr rfl,by simp [he]⟩,⟨0,.inl rfl,by simpa⟩]
