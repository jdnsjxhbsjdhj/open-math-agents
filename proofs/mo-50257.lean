import OMAStatements.S_mo_50257

noncomputable section
namespace Shear
open OMA.S_mo_50257
open scoped unitInterval
abbrev T := AddCircle (1 : ℝ)
abbrev X := T × ℝ × ℝ
abbrev Y := T × T × ℝ
abbrev B := Multiplicative (ℤ × ℤ)
abbrev G := Multiplicative (ℤ × ZMod 2)

def f : B →* G where
  toFun g := Multiplicative.ofAdd (g.toAdd.1, (g.toAdd.2 : ZMod 2))
  map_one' := by change Multiplicative.ofAdd ((0 : ℤ), ((0 : ℤ) : ZMod 2)) = _; simp
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    simp

def act {D W : Type} [Group D] [TopologicalSpace W] (F : D → W → W)
    (c : ∀ g, Continuous (F g)) (e : ∀ x, F 1 x = x)
    (m : ∀ g h x, F (g*h) x = F g (F h x)) : D →* (W ≃ₜ W) where
  toFun g :=
    { toFun := F g
      invFun := F g⁻¹
      left_inv := fun x => by rw [← m, inv_mul_cancel, e]
      right_inv := fun x => by rw [← m, mul_inv_cancel, e]
      continuous_toFun := c _
      continuous_invFun := c _ }
  map_one' := Homeomorph.ext e
  map_mul' g h := Homeomorph.ext (m g h)

def A (g : B) (x : X) : X :=
  (x.1 + g.toAdd.1 • (x.2.1 : T), x.2.1 + g.toAdd.2, x.2.2 + g.toAdd.1)

def D (g : G) (x : Y) : Y :=
  (x.1 + g.toAdd.1 • (x.2.1 + x.2.1), x.2.1 + ZMod.toAddCircle g.toAdd.2,
    x.2.2 + g.toAdd.1)

lemma cast_zero (n : ℤ) : ((n : ℝ) : T) = 0 := by
  rw [← mul_one (n : ℝ), ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]

def a := act A (by intro g; unfold A; fun_prop)
  (by intro x; simp [A]) (by
    intro g h x
    simp [A, add_smul]
    abel_nf
    simp)

def b := act D (by intro g; unfold D; fun_prop)
  (by intro x; simp [D]) (by
    intro g h x
    have H : ZMod.toAddCircle h.toAdd.2 + ZMod.toAddCircle h.toAdd.2 = 0 := by
      rw [← map_add, show h.toAdd.2 + h.toAdd.2 = 0 from (by generalize h.toAdd.2 = j; revert j; decide), map_zero]
    simp [D, add_add_add_comm x.2.1 (ZMod.toAddCircle h.toAdd.2) x.2.1, H, add_smul]
    abel_nf
    simp)

def u : C(X,Y) := ⟨fun x => (x.1, ((x.2.1 / 2 : ℝ) : T), x.2.2), by fun_prop⟩
def d : C(Y,X) := ⟨fun x => (x.1, 0, x.2.2), by fun_prop⟩

lemma eqv (g : B) (x : X) : u (a g x) = b (f g) (u x) := by
  change u (A g x) = D (f g) (u x)
  simp [u, A, D, f, ZMod.toAddCircle_intCast, add_div]
  rw [← smul_add, ← AddCircle.coe_add, add_halves]

lemma fa : Free a := by
  intro g x h
  change A g x = x at h
  obtain ⟨i,j,k⟩ := Prod.ext_iff.mp h |>.imp_right Prod.ext_iff.mp
  apply Multiplicative.toAdd.injective
  simp [A] at j k
  exact Prod.ext k j

lemma fb : Free b := by
  intro g x h
  change D g x = x at h
  obtain ⟨i,j,k⟩ := Prod.ext_iff.mp h |>.imp_right Prod.ext_iff.mp
  apply Multiplicative.toAdd.injective
  simp [D] at j k
  exact Prod.ext k j

lemma sur : Function.Surjective f := by
  intro g
  refine ⟨Multiplicative.ofAdd (g.toAdd.1, (g.toAdd.2.val : ℤ)), ?_⟩
  apply Multiplicative.toAdd.injective
  simp [f]

lemma ns : ¬ ∃ s : G →* B, f.comp s = MonoidHom.id G := by
  rintro ⟨s,h⟩
  let g : G := Multiplicative.ofAdd (0,1)
  have e : g * g = 1 := by
    apply Multiplicative.toAdd.injective
    simp [g]
    decide
  have E := congrArg (fun z : B => z.toAdd.2) (congrArg s e)
  simp at E
  have l : (s g).toAdd.2 = 0 := by omega
  have r := congrArg (fun z : G => z.toAdd.2) (DFunLike.congr_fun h g)
  change ((s g).toAdd.2 : ZMod 2) = 1 at r
  simp [l] at r

lemma dom : (d.comp u).Homotopic (ContinuousMap.id X) := by
  exact ⟨{ toFun := fun p => (p.2.1, (p.1 : ℝ) * p.2.2.1, p.2.2.2)
           continuous_toFun := by fun_prop
           map_zero_left := by intro x; simp [d,u]
           map_one_left := by intro x; simp }⟩

def S : C(X,X) := ⟨fun x => (x.1 + (x.2.1 : T), x.2.1, x.2.2 + 1), by fun_prop⟩
def P : C(X,X) := ⟨fun x => (x.1, x.2.1 + 2, x.2.2), by fun_prop⟩

lemma hs : (ContinuousMap.id X).Homotopic S := by
  exact ⟨{ toFun := fun p => (p.2.1 + (((p.1 : ℝ) * p.2.2.1 : ℝ) : T),
              p.2.2.1, p.2.2.2 + (p.1 : ℝ))
           continuous_toFun := by fun_prop
           map_zero_left := by intro x; simp
           map_one_left := by intro x; simp [S] }⟩

lemma comm (x : X) : S (P x) = P (S x) := by
  have e : ((2 : ℝ) : T) = 0 := by simpa using cast_zero 2
  simp [S,P,e]

lemma const {W : Type} [TopologicalSpace W] [PreconnectedSpace W]
    (k : W → ℝ) (c : Continuous k) (h : ∀ w, (k w : T) = 0)
    (x y : W) : k x = k y := by
  exact congrFun ((AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq c
    (continuous_const (y := k y)) (funext fun w => (h w).trans (h y).symm) y rfl) x

lemma lift (H : C(I × X,T)) (k : C(X,ℝ)) (h : ∀ x, H (0,x) = (k x : T)) :
    ∃ L : C(I × X,ℝ), (∀ p, (L p : T) = H p) ∧ ∀ x, L (0,x) = k x := by
  let c := AddCircle.isCoveringMap_coe (1 : ℝ)
  exact ⟨c.liftHomotopy H k h, congrFun (c.liftHomotopy_lifts H k h),
    c.liftHomotopy_zero H k h⟩

lemma obstruction (r : C(X,X)) (h : (ContinuousMap.id X).Homotopic r)
    (H : r.Homotopy (r.comp S)) (hp : ∀ t x, H (t,P x) = H (t,x)) : False := by
  obtain ⟨J⟩ := h
  obtain ⟨M,hm,_⟩ := lift
    ⟨fun p => (J p).1 - p.2.1, by fun_prop⟩ 0 (by intro x; simp)
  let k : C(X,ℝ) := ⟨fun x => M (1,x), by fun_prop⟩
  have hk (x : X) : (k x : T) = (r x).1 - x.1 := by
    simpa [k] using hm (1,x)
  obtain ⟨L,hl,h0⟩ := lift
    ⟨fun p => (H p).1 - p.2.1, by fun_prop⟩ k (by intro x; simp [hk])
  have endL (x : X) : (L (1,x) : T) = (r (S x)).1 - x.1 := by
    simpa using hl (1,x)
  have a := const (fun p : I × X => L (p.1,P p.2) - L p) (by fun_prop)
    (by
      rintro ⟨t,x⟩
      rw [AddCircle.coe_sub, hl, hl]
      simp only [ContinuousMap.coe_mk, hp]; exact sub_self _ ) (0,S 0) (1,0)
  have b := const (fun x : X => L (1,x) - k (S x) - x.2.1) (by fun_prop)
    (by
      intro x
      rw [AddCircle.coe_sub, AddCircle.coe_sub, endL, hk]
      change (r (S x)).1 - x.1 - ((r (S x)).1 - (x.1 + (x.2.1 : T))) - _ = 0
      abel) (P 0) 0
  dsimp only at a b
  rw [h0,h0] at a
  rw [comm] at b
  have e : (P 0).2.1 = (0 : X).2.1 + 2 := rfl
  linarith

lemma impossible {W : Type} [TopologicalSpace W] (b' : G →* (W ≃ₜ W))
    (v : C(X,W)) (w : C(W,X)) (ev : ∀ g x, v (a g x) = b' (f g) (v x))
    (h : (w.comp v).Homotopic (ContinuousMap.id X))
    (j : (v.comp w).Homotopic (ContinuousMap.id W)) : False := by
  let g : B := Multiplicative.ofAdd (1,0)
  let l : B := Multiplicative.ofAdd (0,2)
  let F : C(W,W) := ⟨b' (f g), (b' (f g)).continuous⟩
  have E (x : X) : v (S x) = F (v x) := by
    have e : a g x = S x := by
      change A g x = _
      simp [A,g,S]
    rw [← e]
    exact ev g x
  have Q (x : X) : v (P x) = v x := by
    have e : a l x = P x := by
      change A l x = _
      simp [A,l,P]
    have z : f l = 1 := by
      apply Multiplicative.toAdd.injective
      simp [f,l]
      <;> decide
    rw [← e, ev, z, map_one]
    rfl
  have m : (v.comp w).Homotopic (F.comp (v.comp w)) := by
    have e : F.comp (v.comp w) = v.comp (S.comp w) :=
      ContinuousMap.ext fun x => (E (w x)).symm
    rw [e]
    exact (ContinuousMap.Homotopic.refl v).comp (hs.comp (.refl w))
  have n : (ContinuousMap.id W).Homotopic F :=
    j.symm.trans (m.trans ((ContinuousMap.Homotopic.refl F).comp j))
  obtain ⟨N⟩ := n
  let H : (w.comp v).Homotopy ((w.comp v).comp S) :=
    { toFun := fun p => w (N (p.1,v p.2))
      continuous_toFun := by fun_prop
      map_zero_left := by intro x; simp
      map_one_left := by intro x; simp [E] }
  apply obstruction _ h.symm H
  intro t x
  change w (N (t,v (P x))) = w (N (t,v x))
  rw [Q]

end Shear
open Shear

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_50257.main) := by
  intro h
  obtain ⟨W,t,b',v,w,_,ev,h₁,h₂⟩ := h B G f sur ns X Y a b fa fb u d eqv dom
  exact impossible b' v w ev h₁ h₂
