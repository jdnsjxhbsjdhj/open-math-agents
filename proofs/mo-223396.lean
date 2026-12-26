import OMAStatements.S_mo_223396
import Mathlib

-- ID: mo-223396
-- UTC: 2026-12-25T07:30:16Z
-- SHA: 9f9ace53b5682c1b4b9f617769620cda4e1f8822
-- Local statement commit: dbf15bbbd2baa330f81e8df65a3faa156dd6748c
-- Model: GPT-6

open OMA.S_mo_223396

set_option maxHeartbeats 8000000 in
theorem OMA.solution : type_of% @OMA.S_mo_223396.main := by
  classical
  constructor
  · have h (x : ℝ) : HasDerivAt (fun t : ℝ => 3*t^2-2*t^3) (3*(2*x)-2*(3*x^2)) x := by
      convert (((hasDerivAt_id' x).pow 2).const_mul 3).sub (((hasDerivAt_id' x).pow 3).const_mul 2) using 1
      all_goals first | rfl | norm_num
    exact ⟨fun t : ℝ => 3*t^2-2*t^3, by fun_prop, by norm_num, by norm_num, by rw [(h 0).deriv]; norm_num, by rw [(h 1).deriv]; norm_num⟩
  rintro φ ⟨hc,h0,h1,d0,d1⟩
  let z := fun t => Complex.I * Real.pi * (φ t : ℂ)
  let r := fun t => Complex.I * Real.pi * ((deriv φ t : ℝ) : ℂ)
  have dz (t) : HasDerivAt z (r t) t :=
    ((hc.differentiable (by simp) t).hasDerivAt.ofReal_comp.const_mul _)
  have z0 : z 0 = 0 := by simp [z,h0]
  have z1 : Complex.exp (z 1) = -1 := by simp [z,h1,mul_comm Complex.I,Complex.exp_pi_mul_I]
  have flow (a : ℂ) (ha : a^3 = 1) :
      (∀ v, IsUnderpassSolution φ a v → reflect a (v 0) = v 0 → ∀ t, v t = v 0) ∧
      (∀ v, IsUnderpassSolution φ a v → reflect a (v 0) = -v 0 →
        ∀ t, v t = Complex.exp (z t) • v 0) ∧
      (∀ x, ∃ v, IsUnderpassSolution φ a v ∧ v 0 = x ∧ v 1 = reflect a x ∧
        deriv v 0 = 0 ∧ deriv v 1 = 0 ∧ ∀ w, IsUnderpassSolution φ a w → w 0 = x → w = v) := by
    let L : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) :=
      { toFun := gen a
        map_add' := by intros; ext <;> simp [gen,reflect] <;> ring
        map_smul' := by intros; ext <;> simp [gen,reflect] <;> ring }
    have LL (x) : L (L x) = L x := by
      change gen a (gen a x) = gen a x
      ext <;> simp [gen,reflect]
      all_goals ring_nf; rw [ha]; ring
    have formula (v) (hv : IsUnderpassSolution φ a v) (t : ℝ) :
        v t = v 0 - L (v 0) + Complex.exp (z t) • L (v 0) := by
      have aux (s) : HasDerivAt (fun u => L (v u)) (r s • L (v s)) s := by
        have H := (L.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hv s)
        change HasDerivAt (fun u => L (v u)) (L (r s • L (v s))) s at H
        rwa [map_smul, LL] at H
      have const (f : ℝ → ℂ × ℂ) (hf : ∀ s, HasDerivAt f 0 s) : f t = f 0 :=
        is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) t 0
      have A := const (fun u => v u - L (v u)) (fun s => by
        simpa only [sub_self] using! (show HasDerivAt v (r s • L (v s)) s from hv s).sub (aux s))
      have B := const (fun u => Complex.exp (-z u) • L (v u)) (fun s => by
        simpa only [smul_smul,mul_neg,neg_smul,neg_add_cancel,add_neg_cancel] using!
          (dz s).neg.cexp.smul (aux s))
      simp only [z0,neg_zero,Complex.exp_zero,one_smul] at B
      rw [← A, ← B, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,one_smul]
      abel
    refine ⟨?_,?_,?_⟩
    · intro v hv h t
      have E : L (v 0) = 0 := by change gen a _ = _; simp [gen,h]
      simpa [E] using formula v hv t
    · intro v hv h t
      have E : L (v 0) = v 0 := by
        change gen a _ = _
        rw [gen,h]; module
      simpa [E] using formula v hv t
    · intro x
      let v := fun t => x - L x + Complex.exp (z t) • L x
      have hv : IsUnderpassSolution φ a v := by
        intro t
        change HasDerivAt v (r t • L (x - L x + Complex.exp (z t) • L x)) t
        rw [map_add,map_sub,map_smul,LL,sub_self,zero_add,smul_smul,mul_comm]
        exact ((dz t).cexp.smul_const (L x)).const_add _
      refine ⟨v,hv,by simp [v,z0],?_,?_,?_,?_⟩
      · change x - gen a x + Complex.exp (z 1) • gen a x = _
        rw [z1,gen]; module
      · simp [(hv 0).deriv,d0]
      · simp [(hv 1).deriv,d1]
      · intro w hw he; funext t; rw [formula w hw t,he]
  refine ⟨flow,?_⟩
  have prim : IsPrimitiveRoot omega 3 := by
    convert Complex.isPrimitiveRoot_exp 3 (by decide) using 1
    unfold omega; norm_num; ring_nf
  have inj : Function.Injective encode := by
    intro i j h
    exact ZMod.val_injective 3 (prim.pow_inj (ZMod.val_lt i) (ZMod.val_lt j) (congrArg Prod.fst h))
  have trans (a b : ZMod 3) (y) :
      SolvesUnderpassODE φ (encode a).1 (encode b) y ↔ y = encode (2*a-b) := by
    have ha : (encode a).1 ^ 3 = 1 := by
      change (omega ^ a.val)^3 = _
      rw [← pow_mul,mul_comm,pow_mul,prim.pow_eq_one,one_pow]
    have eq : reflect (encode a).1 (encode b) = encode (2*a-b) := by
      have red (n : ℕ) : omega ^ n = omega ^ (n % 3) := by
        conv => lhs; rw [← Nat.mod_add_div n 3,pow_add,pow_mul,prim.pow_eq_one,one_pow,mul_one]
      ext1
      · change (omega ^ a.val)^2 * omega ^ (-b).val = omega ^ (2*a-b).val
        rw [← pow_mul,← pow_add,red]; congr 1; exact (by decide : ∀ i j : ZMod 3, (i.val * 2 + (-j).val) % 3 = (2*i-j).val) a b
      · change omega ^ a.val * omega ^ b.val = omega ^ (-(2*a-b)).val
        rw [← pow_add,red]; congr 1; exact (by decide : ∀ i j : ZMod 3, (i.val + j.val) % 3 = (-(2*i-j)).val) a b
    obtain ⟨v,hv,h0',h1',_,_,un⟩ := (flow _ ha).2.2 (encode b)
    constructor
    · rintro ⟨w,hw,hw0,rfl⟩
      rw [un w hw hw0,h1',eq]
    · rintro rfl; exact ⟨v,hv,h0',h1'.trans eq⟩
  refine ⟨⟨prim.pow_eq_one,prim.ne_one (by decide),inj,trans⟩,?_⟩
  let good := fun (D : KnotDiagram) (f : Fin D.numArcs → ZMod 3) =>
    ∀ x ∈ D.crossings, f x.underOut = 2*f x.over - f x.underIn
  let C := fun D => {f // good D f}
  let S := fun D => {s // IsConsistentState φ D s}
  have enc (D) (f : Fin D.numArcs → ZMod 3) :
      IsConsistentState φ D (fun i => encode (f i)) ↔ good D f := by
    simp only [IsConsistentState,trans,inj.eq_iff,good]
    exact and_iff_right (fun i => ⟨_,rfl⟩)
  let E (D) : C D ≃ S D := Equiv.ofBijective
    (fun f => ⟨fun i => encode (f.val i),(enc D _).2 f.property⟩) (by
      constructor
      · intro f g h
        exact Subtype.ext (funext fun i => inj (congrFun (congrArg Subtype.val h) i))
      · rintro ⟨s,hs⟩
        choose f hf using hs.1
        have eq := funext hf
        subst s
        exact ⟨⟨f,(enc D f).1 hs⟩,rfl⟩)
  constructor
  · constructor
    · rw [← Nat.card_congr (E unknot)]
      let e : (Fin 1 → ZMod 3) ≃ C unknot :=
        ⟨fun f => ⟨f,by simp [good,unknot]⟩,fun f => f.val,fun _ => rfl,fun _ => rfl⟩
      rw [← Nat.card_congr e,Nat.card_eq_fintype_card]; decide
    · rw [← Nat.card_congr (E trefoil)]
      let e : (ZMod 3 × ZMod 3) ≃ C trefoil :=
        { toFun := fun p => ⟨![p.1,p.2,2*p.1-p.2],by
            simp [good,trefoil,Matrix.cons_val] <;> try ring_nf
            all_goals revert p; decide⟩
          invFun := fun f => (f.val (0 : Fin 3),f.val (1 : Fin 3))
          left_inv := fun _ => rfl
          right_inv := by
            intro f
            have h := f.property
            simp [good,trefoil] at h
            apply Subtype.ext
            change ![f.val (0 : Fin 3),f.val (1 : Fin 3),2*f.val (0 : Fin 3)-f.val (1 : Fin 3)] = f.val
            funext i; fin_cases i
            · rfl
            · rfl
            · exact h.1.symm }
      rw [← Nat.card_congr e,Nat.card_eq_fintype_card]; decide
  intro D a b c
  let append {n : ℕ} (f : Fin n → ZMod 3) (x : ZMod 3) : Fin (n+1) → ZMod 3 :=
    Fin.snoc (α := fun _ => ZMod 3) f x
  let eaddR1 : C D ≃ C (addR1 D a) :=
    { toFun := fun f => ⟨(append f.val (f.val a)), by
        have h := f.property
        simp only [good] at h
        simp [good,addR1,append] <;> first | exact h | exact ⟨by ring,h⟩ | (refine ⟨?_,?_,h⟩ <;> ring)⟩
      invFun := fun g => ⟨fun i => g.val i.castSucc, by
        have h := g.property
        simp [good,addR1] at h
        exact h.2⟩
      left_inv := by
        intro f; apply Subtype.ext; funext i
        simp [append]
      right_inv := by
        intro g
        have h := g.property
        simp [good,addR1] at h
        obtain ⟨h0,_⟩ := h
        apply Subtype.ext
        funext i
        refine Fin.lastCases ?_ (fun j0 => ?_) i
        · simp [append,h0] <;> ring
        simp [append] }
  let eaddR2 : C D ≃ C (addR2 D a b) :=
    { toFun := fun f => ⟨(append (append f.val (2*f.val a-f.val b)) (f.val b)), by
        have h := f.property
        simp only [good] at h
        simp [good,addR2,append] <;> first | exact h | exact ⟨by ring,h⟩ | (refine ⟨?_,?_,h⟩ <;> ring)⟩
      invFun := fun g => ⟨fun i => g.val i.castSucc.castSucc, by
        have h := g.property
        simp [good,addR2] at h
        exact h.2.2⟩
      left_inv := by
        intro f; apply Subtype.ext; funext i
        simp [append]
      right_inv := by
        intro g
        have h := g.property
        simp [good,addR2] at h
        obtain ⟨h0,h1,_⟩ := h
        apply Subtype.ext
        funext i
        refine Fin.lastCases ?_ (fun j0 => ?_) i
        · simp [append,h0,h1] <;> ring
        refine Fin.lastCases ?_ (fun j1 => ?_) j0
        · simp [append,h0,h1] <;> ring
        simp [append] }
  let eaddR3LHS : C D ≃ C (addR3LHS D a b c) :=
    { toFun := fun f => ⟨(append (append (append f.val (2*f.val b-f.val c)) (2*f.val a-f.val b)) (2*f.val a-(2*f.val b-f.val c))), by
        have h := f.property
        simp only [good] at h
        simp [good,addR3LHS,append] <;> first | exact h | exact ⟨by ring,h⟩ | (refine ⟨?_,?_,h⟩ <;> ring)⟩
      invFun := fun g => ⟨fun i => g.val i.castSucc.castSucc.castSucc, by
        have h := g.property
        simp [good,addR3LHS] at h
        exact h.2.2.2⟩
      left_inv := by
        intro f; apply Subtype.ext; funext i
        simp [append]
      right_inv := by
        intro g
        have h := g.property
        simp [good,addR3LHS] at h
        obtain ⟨h0,h1,h2,_⟩ := h
        apply Subtype.ext
        funext i
        refine Fin.lastCases ?_ (fun j0 => ?_) i
        · simp [append,h0,h1,h2] <;> ring
        refine Fin.lastCases ?_ (fun j1 => ?_) j0
        · simp [append,h0,h1,h2] <;> ring
        refine Fin.lastCases ?_ (fun j2 => ?_) j1
        · simp [append,h0,h1,h2] <;> ring
        simp [append] }
  let eaddR3RHS : C D ≃ C (addR3RHS D a b c) :=
    { toFun := fun f => ⟨(append (append (append f.val (2*f.val a-f.val c)) (2*f.val a-f.val b)) (2*f.val a-(2*f.val b-f.val c))), by
        have h := f.property
        simp only [good] at h
        simp [good,addR3RHS,append] <;> first | exact h | exact ⟨by ring,h⟩ | (refine ⟨?_,?_,h⟩ <;> ring)⟩
      invFun := fun g => ⟨fun i => g.val i.castSucc.castSucc.castSucc, by
        have h := g.property
        simp [good,addR3RHS] at h
        exact h.2.2.2⟩
      left_inv := by
        intro f; apply Subtype.ext; funext i
        simp [append]
      right_inv := by
        intro g
        have h := g.property
        simp [good,addR3RHS] at h
        obtain ⟨h0,h1,h2,_⟩ := h
        apply Subtype.ext
        funext i
        refine Fin.lastCases ?_ (fun j0 => ?_) i
        · simp [append,h0,h1,h2] <;> ring
        refine Fin.lastCases ?_ (fun j1 => ?_) j0
        · simp [append,h0,h1,h2] <;> ring
        refine Fin.lastCases ?_ (fun j2 => ?_) j1
        · simp [append,h0,h1,h2] <;> ring
        simp [append] }
  refine ⟨⟨(E D).symm.trans (eaddR1.trans (E _))⟩,
    ⟨⟨(E D).symm.trans (eaddR2.trans (E _))⟩,?_⟩,
    ⟨((eaddR3LHS.trans (E _)).symm.trans (eaddR3RHS.trans (E _))),?_⟩⟩
  · intro s hs
    obtain ⟨f,h⟩ := (eaddR2.trans (E _)).surjective ⟨s,hs⟩
    have eq := congrArg Subtype.val h
    change _ = s at eq
    subst s
    simp [Equiv.trans_apply,E,Equiv.ofBijective,eaddR2,append]
  · intro s
    obtain ⟨f,rfl⟩ := (eaddR3LHS.trans (E _)).surjective s
    rw [Equiv.trans_apply,Equiv.symm_apply_apply]
    simp [Equiv.trans_apply,E,Equiv.ofBijective,eaddR3LHS,eaddR3RHS,append]
