import OMAStatements.S_mo_271232

open OMA.S_mo_271232 MulOpposite Matrix

namespace OMA_Helpers

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
abbrev X : V := ![1,0,0]
abbrev Y : V := ![0,1,0]
abbrev Z : V := ![0,0,1]

lemma cube (a : Mat) (h : trace a = 0) (k : trace (a*a) = 0)
    (l : trace (a*a*a) = 0) : a*a*a = 0 := by
  have E : a*a*a = (trace a) • (a*a) +
      ((trace (a*a) - trace a ^ 2) / 2) • a +
      ((trace a ^ 3 - 3 * trace a * trace (a*a) + 2 * trace (a*a*a)) / 6) • (1 : Mat) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [trace_fin_three, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
  simpa [h,k,l] using E

lemma trbr (a b : Mat) : trace (a*b-b*a) = 0 := by
  rw [trace_sub, trace_mul_comm, sub_self]

lemma cyclic (a b c : Mat) (p : a*b-b*a=c) (q : b*c-c*b=a) :
    trace (a*a) = trace (c*c) ∧ trace (a*a*a) = 0 := by
  have f : ∀ u v : Mat, trace ((u*b-b*u)*v) = trace (u*(b*v-v*b)) := by
    intro u v
    rw [sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, mul_assoc, trace_mul_comm b,
      mul_assoc]
  have g := f a c
  rw [p,q] at g
  refine ⟨g.symm, ?_⟩
  have i := f (a*a) c
  rw [show a*a*b-b*(a*a) = a*c+c*a by rw [← p]; noncomm_ring, q, add_mul,
    trace_add, mul_assoc a c, mul_assoc c, trace_mul_comm c, ← mul_assoc a c c] at i
  have t := trbr b (c*c*c)
  rw [show b*(c*c*c)-c*c*c*b = a*c*c+c*a*c+c*c*a by rw [← q]; noncomm_ring,
    trace_add, trace_add, mul_assoc c a, trace_mul_comm c (a*c),
    trace_mul_comm (c*c), ← mul_assoc a] at t
  linarith

lemma vanish (a b c : Mat) (p : a*b-b*a=c) (r : c*a-a*c=b)
    (n : a*a*a=0) : c = 0 := by
  let D := fun v : Mat => a*v-v*a
  have t : D (D (D (D (D b)))) = c := by
    have u : D c = -b := by simp [D, ← r]
    have v : ∀ m, D (-m) = - D m := by intro m; simp [D]; abel
    rw [show D b = c from p,u,v,show D b = c from p,v,u,neg_neg,show D b = c from p]
  rw [← t]
  unfold D
  noncomm_ring
  simp only [show ∀ v : Mat, a*(a*(a*v)) = 0 by
    intro v; rw [← mul_assoc, ← mul_assoc, n, zero_mul],
    show a*(a*a) = 0 by rw [← mul_assoc,n], mul_zero, smul_zero, add_zero]

lemma cas (a b c : Mat) (x y z : V) (p : a*b-b*a=c) (r : c*a-a*c=b)
    (u : a *ᵥ y - b *ᵥ x = z) (v : c *ᵥ x - a *ᵥ z = y) :
    a *ᵥ (a *ᵥ x + b *ᵥ y + c *ᵥ z) = (a*a+b*b+c*c) *ᵥ x := by
  rw [mulVec_add, mulVec_add, mulVec_mulVec y, mulVec_mulVec z,
    show a*b = c+b*a from sub_eq_iff_eq_add.mp p,
    show a*c = c*a-b by rw [← r]; abel, add_mulVec, sub_mulVec,
    ← mulVec_mulVec y, ← mulVec_mulVec z, show a *ᵥ y = z+b *ᵥ x from sub_eq_iff_eq_add.mp u,
    show a *ᵥ z = c *ᵥ x-y by rw [← v]; abel, mulVec_add, mulVec_sub,
    add_mulVec, add_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
  abel

lemma obstruction (a b c : Mat) (p : a*b-b*a=c) (q : b*c-c*b=a) (r : c*a-a*c=b)
    (u : a *ᵥ Y - b *ᵥ X = Z) (v : b *ᵥ Z - c *ᵥ Y = X)
    (w : c *ᵥ X - a *ᵥ Z = Y) : False := by
  have ha := q ▸ trbr b c
  have hb := r ▸ trbr c a
  have hc := p ▸ trbr a b
  let s := a *ᵥ X + b *ᵥ Y + c *ᵥ Z
  have t : (a *ᵥ s) 0 + (b *ᵥ s) 1 + (c *ᵥ s) 2 = 0 := by
    simp [trace_fin_three, X,Y,Z,mulVec,dotProduct,Fin.sum_univ_succ,funext_iff,Fin.forall_fin_succ] at ha hb hc u v w
    simp [mulVec,dotProduct,Fin.sum_univ_succ]
    linear_combination s 0 * (ha - u.2.1 + w.2.2) + s 1 * (hb + u.1 - v.2.2) + s 2 * (hc - w.1 + v.2.1)
  have f : trace (a*a+b*b+c*c) = 0 := by
    have i := cas a b c X Y Z p r u w
    have j := cas b c a Y Z X q p v u
    have k := cas c a b Z X Y r q w v
    rw [show b *ᵥ Y + c *ᵥ Z + a *ᵥ X = s by unfold s; abel,
      show b*b+c*c+a*a = a*a+b*b+c*c by abel] at j
    rw [show c *ᵥ Z + a *ᵥ X + b *ᵥ Y = s by unfold s; abel,
      show c*c+a*a+b*b = a*a+b*b+c*c by abel] at k
    rw [j,k] at t
    unfold s at t
    rw [i] at t
    rw [trace_fin_three]
    simpa [mulVec,dotProduct,Fin.sum_univ_succ,X,Y,Z] using t
  rw [trace_add, trace_add] at f
  have h := vanish a b c p r (cube a ha (by linarith [(cyclic a b c p q).1,
    (cyclic b c a q r).1]) (cyclic a b c p q).2)
  rw [h, mul_zero, zero_mul, sub_zero] at q
  rw [h, mul_zero, zero_mul, sub_zero] at r
  rw [← q, ← r, zero_mulVec, zero_mulVec, sub_zero] at u
  simpa [Z] using congrFun u 2

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_271232.main := by
  intro A M _ _ _ _ _ h x y z d P L e w inj cen comm act der dh ev eh ep ex ey ez gen xy yz zx
  have move (a : A) (m : M) : h • a • m = a • h • m := by
    rw [← cen, ← cen, smul_comm a]
  have add (a : A) (m n : M) : L a (m+n) = L a m + L a n := by
    apply inj
    simp only [smul_add, ← act]
    abel
  have scale (a b : A) (m : M) : L a (b • m) = P a b • m + b • L a m := by
    apply inj
    change h • _ = h • _
    rw [← act, smul_add, ← mul_smul h, ← comm, sub_smul, mul_smul, mul_smul,
      move b, ← act, smul_sub, smul_comm b (op a)]
    abel
  let T : A → Mat := fun a => Matrix.of fun i =>
    ![w (L a (d x)) i, w (L a (d y)) i, w (L a (d z)) i]
  have rep (a : A) (m : M) : T a *ᵥ w m = w (L a m) := by
    obtain ⟨b,c,f,n,rfl⟩ := gen m
    ext i
    simp [add,scale,ev,ep,eh,ex,ey,ez,T,mulVec,dotProduct,Fin.sum_univ_succ]
    ring
  have jac (a b : A) (m : M) : L a (L b m) - L b (L a m) = L (P a b) m := by
    apply inj
    apply inj
    change h • h • _ = h • h • _
    rw [smul_sub, ← act, ← act, ← act, smul_sub, smul_sub, smul_sub, smul_sub,
      move a, move b, smul_comm h (op a), smul_comm h (op b), ← act, ← act,
      ← mul_smul, ← comm, smul_comm h (op (P a b)), ← cen m,
      ← mul_smul (op (P a b)), ← op_mul, ← comm]
    simp only [op_sub, op_mul, sub_smul, mul_smul, smul_sub, smul_comm a (op b),
      smul_comm b (op a)]
    abel
  have pair (a b c : A) (H : ∃ r, P a b = c + h*r) :
      T a*T b - T b*T a = T c ∧ T a *ᵥ w (d b) - T b *ᵥ w (d a) = w (d c) := by
    obtain ⟨r,hr⟩ := H
    constructor
    · have E (m : M) : L (P a b) m = L c m + h • L r m := by
        apply inj
        change h • _ = h • _
        rw [← act, smul_add, ← act, ← act, hr, add_smul, op_add, add_smul,
          mul_smul, op_mul, mul_smul, cen, smul_sub, smul_comm h (op r)]
        abel
      have F (m : M) : (T a*T b - T b*T a) *ᵥ w m = T c *ᵥ w m := by
        rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, rep, rep, rep, rep, rep,
          ← map_sub, jac, E, map_add, ev, eh, zero_smul, add_zero]
      ext l n
      fin_cases n
      · simpa [ex,mulVec,dotProduct,Fin.sum_univ_succ] using congrFun (F (d x)) l
      · simpa [ey,mulVec,dotProduct,Fin.sum_univ_succ] using congrFun (F (d y)) l
      · simpa [ez,mulVec,dotProduct,Fin.sum_univ_succ] using congrFun (F (d z)) l
    · have E : L a (d b) - L b (d a) = d (P a b) := by
        apply inj
        change h • _ = h • _
        rw [smul_sub, ← act, ← act, ← dh, ← comm, map_sub, der, der]
        abel
      rw [rep,rep,← map_sub,E,hr,map_add,dh,map_add,ev,eh,zero_smul,add_zero]
  have i := pair x y z xy
  have j := pair y z x yz
  have k := pair z x y zx
  rw [ex,ey,ez] at i j k
  exact obstruction (T x) (T y) (T z) i.1 j.1 k.1 i.2 j.2 k.2
