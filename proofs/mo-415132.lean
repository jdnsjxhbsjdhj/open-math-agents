import OMAStatements.S_mo_415132
open Matrix MvPolynomial OMA.S_mo_415132
namespace OMA_Helpers
variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {n : ℕ}
abbrev M (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
abbrev V (n : ℕ) (R : Type) := Fin n → R
abbrev P (R : Type) [CommRing R] := MvPolynomial (Fin 2) R

def wd (X Y : M n R) : List Bool → M n R
  | [] => 1
  | b :: l => (if b then X else Y) * wd X Y l

theorem wd_append (X Y : M n R) (u l : List Bool) :
    wd X Y (u ++ l) = wd X Y u * wd X Y l := by
  induction u with
  | nil => simp [wd]
  | cons b u ih => simp [wd, ih, Matrix.mul_assoc]

theorem dot_trace (N : M n R) (i j : V n R) :
    j ⬝ᵥ (N *ᵥ i) = trace (N * vecMulVec i j) := by
  simp only [trace, diag, mul_apply, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ => ?_))
  ring

theorem dot_G (U V' : M n R) (i j : V n R) :
    j ⬝ᵥ ((U * vecMulVec i j * V') *ᵥ i) = (j ⬝ᵥ (U *ᵥ i)) * (j ⬝ᵥ (V' *ᵥ i)) := by
  rw [mul_vecMulVec, vecMulVec_mul, vecMulVec_mulVec, dotProduct_mulVec j V' i]
  simp [dotProduct_smul, mul_comm]

section
variable (X Y : M n R) (i j : V n R)
  (hrel : X * Y - Y * X + vecMulVec i j = 0)

def gw (w : List Bool) : R := j ⬝ᵥ (wd X Y w *ᵥ i)

include hrel in
theorem gw_swap (u l : List Bool) :
    gw X Y i j (u ++ true :: false :: l) = gw X Y i j (u ++ false :: true :: l)
      - gw X Y i j u * gw X Y i j l := by
  have h : X * Y = Y * X - vecMulVec i j := by
    rw [← sub_eq_zero, ← hrel]; abel
  simp only [gw, wd_append, wd]
  simp only [if_true, Bool.false_eq_true, if_false]
  rw [← dot_G]
  rw [← Matrix.mul_assoc X Y, h]
  simp only [Matrix.sub_mul, Matrix.mul_sub, sub_mulVec, dotProduct_sub, Matrix.mul_assoc]

include hrel in
theorem gw_perm (k : ℕ) (hk : ∀ w : List Bool, w.length < k → gw X Y i j w = 0)
    {l1 l2 : List Bool} (h : l1.Perm l2) :
    ∀ u : List Bool, u.length + l1.length ≤ k → gw X Y i j (u ++ l1) = gw X Y i j (u ++ l2) := by
  induction h with
  | nil => intro u _; rfl
  | cons x h ih =>
    intro u hu
    have := ih (u ++ [x]) (by simp at hu ⊢; omega)
    simpa using this
  | swap x y l =>
    intro u hu
    have hu0 : gw X Y i j u = 0 := hk u (by simp at hu; omega)
    cases x <;> cases y
    · rfl
    · rw [gw_swap X Y i j hrel, hu0]; ring
    · rw [gw_swap X Y i j hrel, hu0]; ring
    · rfl
  | trans h1 h2 ih1 ih2 =>
    intro u hu
    rw [ih1 u hu, ih2 u (by rw [← h1.length_eq]; exact hu)]

include hrel in
theorem gz [Algebra ℚ R] (w : List Bool) : gw X Y i j w = 0 := by
  induction w using WellFounded.induction (measure List.length).wf with
  | h w ih =>
    have hp {v : List Bool} (hv : v.Perm w) : gw X Y i j v = gw X Y i j w :=
      gw_perm X Y i j hrel w.length ih hv [] (by simp [hv.length_eq])
    have aux (l u : List Bool) (hl : (u ++ l).Perm (false :: w)) :
        trace (wd X Y u * (wd X Y l * X - X * wd X Y l)) =
        (l.count false : R) * gw X Y i j w := by
      induction l generalizing u with
      | nil => simp [wd]
      | cons b l il =>
        have e := il (u ++ [b]) (by simpa using hl)
        simp only [wd_append, wd, mul_one] at e
        cases b with
        | true =>
          simpa [wd, Matrix.mul_sub, Matrix.mul_assoc] using e
        | false =>
          have g := hp ((List.perm_append_comm).trans (List.perm_middle.symm.trans hl).cons_inv)
          simp only [wd, Bool.false_eq_true, if_false] at e ⊢
          have rel : Y * X = X * Y + vecMulVec i j := by
            apply sub_eq_zero.mp; rw [← neg_eq_zero, ← hrel]; abel
          rw [show Y * wd X Y l * X - X * (Y * wd X Y l) =
            Y * (wd X Y l * X - X * wd X Y l) + vecMulVec i j * wd X Y l by
              rw [Matrix.mul_sub, ← Matrix.mul_assoc Y X, rel]; noncomm_ring,
            Matrix.mul_add, trace_add, ← Matrix.mul_assoc, e, ← Matrix.mul_assoc,
            trace_mul_cycle, ← wd_append, ← dot_trace, ← gw, g]
          simp [add_mul]
    have e := aux (false :: w) [] (by simp)
    rw [show wd X Y [] = 1 by rfl, one_mul, trace_sub, trace_mul_comm, sub_self] at e
    have hu := (isUnit_iff_ne_zero.mpr (show (((false :: w).count false : ℕ) : ℚ) ≠ 0 by
      simp; positivity)).map (algebraMap ℚ R)
    rw [map_natCast] at hu
    exact hu.mul_right_eq_zero.mp e.symm
end

def Cyc (X Y : M n R) (i : V n R) :=
  ∀ S : Submodule R (V n R), i ∈ S →
    (∀ v ∈ S, X *ᵥ v ∈ S) → (∀ v ∈ S, Y *ᵥ v ∈ S) → ∀ v, v ∈ S

theorem red (f : A →+* B) (X : M n A) (v : V n A) :
    f ∘ (X *ᵥ v) = X.map f *ᵥ (f ∘ v) := by
  ext a
  simp [mulVec, dotProduct]

theorem full [IsLocalRing A] [Nontrivial B] (f : A →+* B) (hf : Function.Surjective f)
    (S : Submodule A (V n A)) (hs : ∀ v : V n B, ∃ u ∈ S, f ∘ u = v) :
    ∀ v, v ∈ S := by
  have := IsLocalHom.of_surjective f hf
  choose u hu he using fun a : Fin n => hs (Pi.single a 1)
  let N : M n A := Matrix.of fun a b => u b a
  have hn : f.mapMatrix N = 1 := by
    ext a b
    change f (u b a) = _
    rw [show f (u b a) = _ from congrFun (he b) a]
    simp [Pi.single_apply, Matrix.one_apply]
  have hunit : IsUnit N.det := isUnit_of_map_unit f _ (by rw [RingHom.map_det, hn, det_one]; exact isUnit_one)
  intro v
  let w := N⁻¹ *ᵥ v
  have ev : v = ∑ b, w b • u b := by
    calc
      v = N *ᵥ w := by simp [w, mulVec_mulVec, Matrix.mul_nonsing_inv N hunit]
      _ = _ := by ext a; simp [mulVec, dotProduct, N, Finset.sum_apply, mul_comm]
  rw [ev]
  exact S.sum_mem fun b _ => S.smul_mem _ (hu b)

theorem liftC [IsLocalRing A] [Nontrivial B] (f : A →+* B) (hf : Function.Surjective f)
    (X Y : M n A) (i : V n A) (h : Cyc (X.map f) (Y.map f) (f ∘ i)) : Cyc X Y i := by
  intro S hi hx hy
  let T : Submodule B (V n B) := {
    carrier := {v | ∃ u ∈ S, f ∘ u = v}
    zero_mem' := ⟨0, S.zero_mem, by ext; simp⟩
    add_mem' := by
      rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
      exact ⟨_, S.add_mem hu hv, by ext; simp⟩
    smul_mem' := by
      rintro b _ ⟨u,hu,rfl⟩
      obtain ⟨a,rfl⟩ := hf b
      exact ⟨_, S.smul_mem a hu, by ext; simp⟩ }
  apply full f hf S
  apply h T ⟨i,hi,rfl⟩
  · rintro _ ⟨u,hu,rfl⟩; exact ⟨_,hx u hu,red f X u⟩
  · rintro _ ⟨u,hu,rfl⟩; exact ⟨_,hy u hu,red f Y u⟩

theorem kill [Algebra ℚ R] (X Y : M n R) (i j : V n R)
    (h : Cyc X Y i) (e : X * Y - Y * X + vecMulVec i j = 0) : X * Y = Y * X := by
  let S : Submodule R (V n R) := {
    carrier := {v | ∀ w, j ⬝ᵥ (wd X Y w *ᵥ v) = 0}
    zero_mem' := by intro w; simp
    add_mem' := by intro u v hu hv w; rw [mulVec_add, dotProduct_add, hu w, hv w, add_zero]
    smul_mem' := by intro a u hu w; rw [mulVec_smul, dotProduct_smul, hu w, smul_zero] }
  have hs : ∀ v, v ∈ S := by
    apply h S (gz X Y i j e)
    · intro v hv w; simpa [wd_append, wd, mulVec_mulVec] using hv (w ++ [true])
    · intro v hv w; simpa [wd_append, wd, mulVec_mulVec] using hv (w ++ [false])
  have hj : j = 0 := by
    ext a
    simpa [wd, col, Matrix.one_apply, dotProduct] using hs (Pi.single a 1) []
  apply sub_eq_zero.mp
  simpa [hj] using e

def D (X Y : M n R) (i : V n R) (U W : M n R) (z : V n R) :=
  U * Y - Y * U + (X * W - W * X) + vecMulVec i z

theorem da (X Y : M n R) (i : V n R) (U W : M n R) (z : V n R)
    (U' W' : M n R) (z' : V n R) :
    D X Y i (U + U') (W + W') (z + z') = D X Y i U W z + D X Y i U' W' z' := by
  simp only [D, Matrix.add_mul, Matrix.mul_add, vecMulVec_add]; abel

theorem ds (X Y : M n R) (i : V n R) (U W : M n R) (z : V n R) (r : R) :
    D X Y i (r • U) (r • W) (r • z) = r • D X Y i U W z := by
  simp [D, vecMulVec_smul, smul_add, smul_sub]

theorem outer (X Y : M n R) (i : V n R) (h : Cyc X Y i) (v j : V n R) :
    ∃ U W z, D X Y i U W z = vecMulVec v j := by
  let S : Submodule R (V n R) := {
    carrier := {u | ∀ t, ∃ U W z, D X Y i U W z = vecMulVec u t}
    zero_mem' := by intro t; exact ⟨0,0,0,by simp [D]⟩
    add_mem' := by
      intro u w hu hw t
      obtain ⟨a,b,c,e⟩ := hu t
      obtain ⟨d,g,k,f⟩ := hw t
      exact ⟨a+d,b+g,c+k,by rw [da,e,f,add_vecMulVec]⟩
    smul_mem' := by
      intro r u hu t
      obtain ⟨a,b,c,e⟩ := hu t
      exact ⟨r • a,r • b,r • c,by rw [ds,e,smul_vecMulVec]⟩ }
  suffices v ∈ S from this j
  apply h S
  · intro t; exact ⟨0,0,t,by simp [D]⟩
  · intro u hu t
    obtain ⟨a,b,c,e⟩ := hu (t ᵥ* X)
    refine ⟨a,b + vecMulVec u t,c,?_⟩
    rw [← mul_vecMulVec, show D X Y i a (b + vecMulVec u t) c =
      D X Y i a b c + (X * vecMulVec u t - vecMulVec u t * X) by
        unfold D; noncomm_ring, e, vecMulVec_mul]; abel
  · intro u hu t
    obtain ⟨a,b,c,e⟩ := hu (t ᵥ* Y)
    refine ⟨a - vecMulVec u t,b,c,?_⟩
    rw [← mul_vecMulVec, show D X Y i (a - vecMulVec u t) b c =
      D X Y i a b c + (Y * vecMulVec u t - vecMulVec u t * Y) by
        unfold D; noncomm_ring, e, vecMulVec_mul]; abel

def small (I : Ideal R) (U : M n R) := ∀ a b, U a b ∈ I

theorem correct (X Y : M n R) (i : V n R) (h : Cyc X Y i) (I : Ideal R)
    (E : M n R) (he : small I E) :
    ∃ U W z, small I U ∧ small I W ∧ D X Y i U W z = E := by
  let S : Submodule R (M n R) := {
    carrier := {e | ∃ U W z, small I U ∧ small I W ∧ D X Y i U W z = e}
    zero_mem' := ⟨0,0,0,by intro a b; simp,by intro a b; simp,by simp [D]⟩
    add_mem' := by
      rintro _ _ ⟨a,b,c,ha,hb,rfl⟩ ⟨d,g,k,hd,hg,rfl⟩
      exact ⟨a+d,b+g,c+k,fun x y => I.add_mem (ha x y) (hd x y),
        fun x y => I.add_mem (hb x y) (hg x y),da ..⟩
    smul_mem' := by
      rintro r _ ⟨a,b,c,ha,hb,rfl⟩
      exact ⟨r • a,r • b,r • c,fun x y => I.smul_mem r (ha x y),
        fun x y => I.smul_mem r (hb x y),ds ..⟩ }
  change E ∈ S
  rw [matrix_eq_sum_single E]
  refine S.sum_mem fun a _ => S.sum_mem fun b _ => ?_
  obtain ⟨U,W,z,e⟩ := outer X Y i h (Pi.single a 1) (Pi.single b 1)
  refine ⟨E a b • U,E a b • W,E a b • z,fun x y => I.mul_mem_right _ (he a b),
    fun x y => I.mul_mem_right _ (he a b),?_⟩
  rw [ds,e]
  ext x y
  simp [Pi.single_apply, single_apply, vecMulVec_apply, eq_comm, ite_and, mul_ite]
  split_ifs <;> rfl

theorem deform [IsLocalRing A] [Nontrivial B] [Algebra ℚ A]
    (f : A →+* B) (hf : Function.Surjective f) (hn : IsNilpotent (IsLocalRing.maximalIdeal A))
    (X Y : M n B) (i : V n A) (hc : Cyc X Y (f ∘ i)) (he : X * Y = Y * X) :
    ∃ U W : M n A, U.map f = X ∧ W.map f = Y ∧ U * W = W * U := by
  let I := RingHom.ker f
  have step (k : ℕ) : ∃ U W : M n A, ∃ z, U.map f = X ∧ W.map f = Y ∧
      small (I ^ (k+1)) (U * W - W * U + vecMulVec i z) := by
    induction k with
    | zero =>
      choose g hg using hf
      refine ⟨X.map g,Y.map g,0,by ext; simp [hg],by ext; simp [hg],?_⟩
      simp only [zero_add, pow_one, vecMulVec_zero, add_zero]
      have h : f.mapMatrix (X.map g * Y.map g - Y.map g * X.map g) = 0 := by
        rw [map_sub,map_mul,map_mul,show f.mapMatrix (X.map g) = X by ext; simp [hg],
          show f.mapMatrix (Y.map g) = Y by ext; simp [hg],he,sub_self]
      exact fun a b => RingHom.mem_ker.mpr (congrArg (fun N : M n B => N a b) h)
    | succ k ih =>
      obtain ⟨U,W,z,hu,hw,hz⟩ := ih
      have c := liftC f hf U W i (by rwa [hu,hw])
      obtain ⟨P,Q,t,hp,hq,eq⟩ := correct U W i c _ _ hz
      have le : I ^ (k+1) ≤ I := by
        simpa using (Ideal.pow_le_pow_right (I := I) (show 1 ≤ k+1 by omega))
      have sub (L N : M n A) (h : small (I ^ (k+1)) N) : (L-N).map f = L.map f := by
        ext a b
        simp [RingHom.mem_ker.mp (le (h a b))]
      refine ⟨U-P,W-Q,z-t,(sub _ _ hp).trans hu,(sub _ _ hq).trans hw,?_⟩
      rw [show (U-P)*(W-Q)-(W-Q)*(U-P)+vecMulVec i (z-t) =
        (U*W-W*U+vecMulVec i z) - D U W i P Q t + (P*Q-Q*P) by
          rw [sub_eq_add_neg z, vecMulVec_add, vecMulVec_neg]; unfold D; noncomm_ring,
        eq,sub_self,zero_add,pow_succ]
      have mul (L N : M n A) (hl : small (I^(k+1)) L) (hm : small (I^(k+1)) N) :
          small (I^(k+1)*I) (L*N) := by
        intro a b
        rw [mul_apply]
        exact Ideal.sum_mem _ fun x _ => Ideal.mul_mem_mul (hl a x) (le (hm x b))
      exact fun a b => Ideal.sub_mem _ (mul P Q hp hq a b) (mul Q P hq hp a b)
  obtain ⟨m,hm⟩ := hn
  obtain ⟨U,W,z,hu,hw,hz⟩ := step m
  refine ⟨U,W,hu,hw,kill U W i z (liftC f hf U W i (by rwa [hu,hw])) ?_⟩
  have le : I^(m+1) ≤ (⊥ : Ideal A) := calc
    _ ≤ I^m := Ideal.pow_le_pow_right (by omega)
    _ ≤ (IsLocalRing.maximalIdeal A)^m :=
      pow_le_pow_left' (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top f)) _
    _ = ⊥ := hm
  ext a b
  exact Ideal.mem_bot.mp (le (hz a b))

theorem representation (J : Ideal (P R)) (h : IsFamily n J) :
    ∃ (F : P R →ₐ[R] M n R) (i : V n R),
      Function.Surjective (fun p => F p *ᵥ i) ∧ ∀ p, F p *ᵥ i = 0 ↔ p ∈ J := by
  obtain ⟨e⟩ := h
  let F : P R →ₐ[R] M n R := LinearMap.toMatrixAlgEquiv'.toAlgHom.comp
    ((e.conjAlgEquiv R).toAlgHom.comp ((Algebra.lmul R _).comp (Ideal.Quotient.mkₐ R J)))
  have ev (p : P R) : F p *ᵥ e 1 = e (Ideal.Quotient.mk J p) := by
    change LinearMap.toMatrix' (e.conj (Algebra.lmul R _ (Ideal.Quotient.mk J p))) *ᵥ e 1 = _
    rw [LinearMap.toMatrix'_mulVec]
    simp
  refine ⟨F,e 1,?_,?_⟩
  · intro v
    obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective (e.symm v)
    exact ⟨p,by dsimp only; rw [ev,hp,e.apply_symm_apply]⟩
  · intro p
    rw [ev, map_eq_zero_iff e e.injective, Ideal.Quotient.eq_zero_iff_mem]

theorem cyclic (F : P R →ₐ[R] M n R) (i : V n R)
    (h : Function.Surjective (fun p => F p *ᵥ i)) : Cyc (F (X 0)) (F (X 1)) i := by
  intro S hi hx hy v
  obtain ⟨p,rfl⟩ := h v
  dsimp only
  induction p using MvPolynomial.induction_on with
  | C a =>
    change F (algebraMap R (P R) a) *ᵥ i ∈ S
    rw [F.commutes, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
    exact S.smul_mem a hi
  | add p q hp hq => rw [map_add,add_mulVec]; exact S.add_mem hp hq
  | mul_X p a hp =>
    rw [mul_comm, map_mul, ← mulVec_mulVec]
    fin_cases a
    · exact hx _ hp
    · exact hy _ hp

theorem make (U W : M n R) (h : U * W = W * U) :
    ∃ F : P R →ₐ[R] M n R, F (X 0) = U ∧ F (X 1) = W := by
  let g : Fin 2 → M n R := ![U,W]
  have hc : ∀ a ∈ Set.range g, ∀ b ∈ Set.range g, a * b = b * a := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    fin_cases a <;> fin_cases b <;> simp [g,h]
  let S := Algebra.adjoin R (Set.range g)
  let _ : IsMulCommutative S := Algebra.isMulCommutative_adjoin R hc
  let _ : CommRing S := { (inferInstance : Ring S) with mul_comm := fun a b => by exact mul_comm' a b }
  let t : Fin 2 → S := fun a => ⟨g a, Algebra.subset_adjoin (Set.mem_range_self a)⟩
  refine ⟨S.val.comp (aeval t),?_,?_⟩ <;> rw [AlgHom.comp_apply,aeval_X] <;> rfl

theorem compat (f : A →+* B) (F : P B →ₐ[B] M n B) (G : P A →ₐ[A] M n A)
    (i : V n A) (h : ∀ a, (G (X a)).map f = F (X a)) (p : P A) :
    f ∘ (G p *ᵥ i) = F (MvPolynomial.map f p) *ᵥ (f ∘ i) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [map_C]
    change f ∘ (G (algebraMap A (P A) a) *ᵥ i) =
      F (algebraMap B (P B) (f a)) *ᵥ (f ∘ i)
    rw [G.commutes,F.commutes,Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one,smul_mulVec,smul_mulVec,one_mulVec,one_mulVec]
    ext; simp
  | add p q hp hq =>
    rw [map_add,map_add,map_add,add_mulVec,add_mulVec,← hp,← hq]
    ext; simp
  | mul_X p a hp =>
    rw [mul_comm,map_mul,map_mul,map_mul,map_X,← mulVec_mulVec,← mulVec_mulVec,
      red,h,hp]

theorem family (G : P R →ₐ[R] M n R) (i : V n R)
    (h : Cyc (G (X 0)) (G (X 1)) i) :
    ∃ J : Ideal (P R), IsFamily n J ∧ (∀ p, p ∈ J ↔ G p *ᵥ i = 0) ∧
      Function.Surjective (fun p => G p *ᵥ i) := by
  let L : P R →ₗ[R] V n R := {
    toFun := fun p => G p *ᵥ i
    map_add' := by intro p q; rw [map_add,add_mulVec]
    map_smul' := by intro r p; rw [map_smul,smul_mulVec]; rfl }
  have hs : Function.Surjective L := by
    apply h (LinearMap.range L)
    · exact ⟨1,by change G 1 *ᵥ i = i; rw [map_one,one_mulVec]⟩
    · rintro _ ⟨p,rfl⟩
      exact ⟨X 0 * p, by change G _ *ᵥ i = _; rw [map_mul,← mulVec_mulVec]; rfl⟩
    · rintro _ ⟨p,rfl⟩
      exact ⟨X 1 * p, by change G _ *ᵥ i = _; rw [map_mul,← mulVec_mulVec]; rfl⟩
  let J : Ideal (P R) := {
    carrier := (LinearMap.ker L : Set (P R))
    add_mem' := fun a b => (LinearMap.ker L).add_mem a b
    zero_mem' := (LinearMap.ker L).zero_mem
    smul_mem' := by
      intro r p hp
      change G (r*p) *ᵥ i = 0
      change G p *ᵥ i = 0 at hp
      rw [map_mul,← mulVec_mulVec,hp,mulVec_zero] }
  exact ⟨J,⟨L.quotKerEquivOfSurjective hs⟩,fun p => Iff.rfl,hs⟩

theorem adjust (f : A →+* B) (G : P A →ₐ[A] M n A) (i : V n A)
    (hs : Function.Surjective (fun p => G p *ᵥ i)) (p : P A)
    (hp : f ∘ (G p *ᵥ i) = 0) :
    ∃ q, G q *ᵥ i = 0 ∧ MvPolynomial.map f q = MvPolynomial.map f p := by
  choose t ht using fun a : Fin n => hs (Pi.single a 1)
  let v := G p *ᵥ i
  have hv (a : Fin n) : f (v a) = 0 := congrFun hp a
  refine ⟨p - ∑ a, C (v a) * t a,?_,?_⟩
  · rw [map_sub,sub_mulVec,sub_eq_zero,map_sum,Matrix.sum_mulVec]
    have eq (a : Fin n) : G (C (v a) * t a) *ᵥ i = v a • Pi.single a 1 := by
      change G (algebraMap A (P A) (v a) * t a) *ᵥ i = _
      rw [map_mul,G.commutes,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,smul_mulVec]
      exact congrArg (v a • ·) (ht a)
    simp_rw [eq]
    ext a
    simp [Finset.sum_apply,Pi.single_apply,v]
  · simp [map_sum,hv]

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_415132.main := by
  intro n A B _ _ _ _ _ f hf hn J hJ
  obtain ⟨F,v,hs,hk⟩ := representation J hJ
  choose i hi using fun a => hf (v a)
  have ei : f ∘ i = v := funext hi
  have hc : Cyc (F (X 0)) (F (X 1)) (f ∘ i) := by
    rw [ei]; exact cyclic F v hs
  obtain ⟨U,W,hu,hw,he⟩ := deform f hf hn _ _ i hc (by rw [← map_mul,mul_comm,map_mul])
  obtain ⟨G,gu,gw⟩ := make U W he
  have hg (a : Fin 2) : (G (X a)).map f = F (X a) := by
    fin_cases a
    · exact (congrArg (fun N : M n A => N.map f) gu).trans hu
    · exact (congrArg (fun N : M n A => N.map f) gw).trans hw
  obtain ⟨K,hK,ek,sk⟩ := family G i (liftC f hf _ _ _ (by rw [hg,hg]; exact hc))
  refine ⟨K,hK,?_⟩
  have eq (p : P A) : MvPolynomial.map f p ∈ J ↔ f ∘ (G p *ᵥ i) = 0 := by
    rw [compat f F G i hg,ei,hk]
  ext b
  rw [Ideal.mem_map_iff_of_surjective _ (MvPolynomial.map_surjective f hf)]
  constructor
  · rintro ⟨p,hp,rfl⟩
    rw [eq,(ek p).mp hp]
    ext; simp
  · obtain ⟨p,rfl⟩ := MvPolynomial.map_surjective f hf b
    intro hp
    obtain ⟨q,hq,em⟩ := adjust f G i sk p ((eq p).mp hp)
    exact ⟨q,(ek q).mpr hq,em⟩
