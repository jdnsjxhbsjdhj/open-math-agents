import OMAStatements.S_mo_495194
import Mathlib

-- ID: mo-495194
-- UTC: 2026-12-25T12:31:01Z
-- SHA: 71147c8bbd8d1b234c870283efabab2055a52701
-- Upstream: b0da84ab4dac0fd037b332a33e65f62ebc91a00d
-- Model: GPT-6

open OMA.S_mo_495194 Complex

set_option maxHeartbeats 6000000 in
theorem OMA.solution : type_of% @OMA.S_mo_495194.main := by
  -- Glue two Gaussian lattices by requiring their real parts to agree modulo 2.
  let L : AddSubgroup V2 := {
    carrier := {v | ∃ a b c d : ℤ, v.1.re = 2*a + c ∧ v.1.im = b ∧ v.2.re = c ∧ v.2.im = d}
    zero_mem' := by exact ⟨0,0,0,0, by simp⟩
    add_mem' := by
      rintro x y ⟨a,b,c,d,h,j,k,l⟩ ⟨e,f,g,i,r,s,t,u⟩
      refine ⟨a+e,b+f,c+g,d+i, ?_⟩
      simp [h,j,k,l,r,s,t,u]
      ring
    neg_mem' := by
      rintro x ⟨a,b,c,d,h,j,k,l⟩
      refine ⟨-a,-b,-c,-d, ?_⟩
      simp [h,j,k,l]
      ring }
  let S : V2 ≃ₗ[ℂ] V2 := {
    toFun := fun v => (v.1,-v.2)
    invFun := fun v => (v.1,-v.2)
    left_inv := by intro v; simp
    right_inv := by intro v; simp
    map_add' := by intros; simp [add_comm]
    map_smul' := by intros; simp }
  let J : ℂ →ₗ[ℂ] V2 := LinearMap.inl ℂ ℂ ℂ
  have inj : Function.Injective J := fun _ _ h => congrArg Prod.fst h
  have fixS : ∀ v, S v = v ↔ ∃ z, v = J z := by
    rintro ⟨x,y⟩
    change (x,-y) = (x,y) ↔ ∃ z : ℂ, (x,y) = (z,0)
    simp
    constructor
    · intro h; linear_combination -h / 2
    · rintro rfl; simp
  have coords (n : ℕ) (M : Type) [AddCommGroup M] [Module ℝ M]
      (e : M ≃ₗ[ℝ] (Fin n → ℝ)) (v : M) (c : Fin n → ℤ) :
      (v = ∑ i, (c i : ℝ) • Module.Basis.ofEquivFun e i) ↔
      ∀ i, e v i = (c i : ℝ) := by
    let x : Fin n → ℝ := fun i => c i
    change (v = ∑ i, x i • Module.Basis.ofEquivFun e i) ↔ _
    rw [← Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_ofEquivFun,
      e.eq_symm_apply]
    exact funext_iff
  have full : IsFullLattice L := by
    let e : V2 ≃ₗ[ℝ] (Fin 4 → ℝ) := {
      toFun := fun v => ![(v.1.re-v.2.re)/2,v.1.im,v.2.re,v.2.im]
      invFun := fun f => (⟨2*f 0+f 2,f 1⟩,⟨f 2,f 3⟩)
      left_inv := by intro v; apply Prod.ext <;> apply Complex.ext <;> simp; ring
      right_inv := by intro f; funext i; fin_cases i <;> simp
      map_add' := by intros; funext i; fin_cases i <;> simp; ring
      map_smul' := by intros; funext i; fin_cases i <;> simp; ring }
    refine ⟨Module.Basis.ofEquivFun e, fun v => ?_⟩
    simp_rw [coords]
    constructor
    · rintro ⟨a,b,c,d,h,j,k,l⟩
      refine ⟨![a,b,c,d], fun i => ?_⟩
      fin_cases i <;> simp [e,h,j,k,l]
    · rintro ⟨f,h⟩
      refine ⟨f 0,f 1,f 2,f 3,?_,h 1,h 2,h 3⟩
      have h0 : (v.1.re-v.2.re)/2 = f 0 := h 0
      have h2 : v.2.re = f 2 := h 2
      linarith
  have pol : HasStdRiemannForm L := by
    refine ⟨1,by decide,?_⟩
    rintro x ⟨a,b,c,d,h,j,k,l⟩ y ⟨e,f,g,i,r,s,t,u⟩
    refine ⟨b*(2*e+g)-(2*a+c)*f+d*g-c*i,?_⟩
    simp [pairing,h,j,k,l,r,s,t,u]
    ring
  have stable : ∀ v ∈ L, S v ∈ L := by
    rintro v ⟨a,b,c,d,h,j,k,l⟩
    refine ⟨a+c,b,-c,-d,?_⟩
    simp [S,h,j,k,l]
    ring
  -- On the fixed axis the intersection has real period 2, but the projection
  -- has period 1. Dualizing the projection gives the square lattice B.
  let A := fixedLattice L J
  let B := fixedLattice (dualLattice L) J
  have ha (z : ℂ) : z ∈ A ↔ ∃ a b : ℤ, z.re = 2*a ∧ z.im = b := by
    change (z,(0 : ℂ)) ∈ L ↔ _
    constructor
    · rintro ⟨a,b,c,d,h,j,k,l⟩
      change z.re = 2*a + (c : ℝ) at h
      change (0 : ℝ) = c at k
      exact ⟨a,b,by linarith,j⟩
    · rintro ⟨a,b,h,j⟩
      exact ⟨a,b,0,0,by simp [h,j]⟩
  have hb (z : ℂ) : z ∈ B ↔ ∃ a b : ℤ, z.re = a ∧ z.im = b := by
    change (∀ v ∈ L, ∃ n : ℤ, pairing (z,0) v = n) ↔ _
    constructor
    · intro h
      obtain ⟨a,ha'⟩ := h (I,0) ⟨0,1,0,0,by simp⟩
      obtain ⟨b,hb'⟩ := h (1,1) ⟨0,0,1,0,by simp⟩
      simp [pairing] at ha' hb'
      exact ⟨-a,b,by push_cast; linarith,hb'⟩
    · rintro ⟨m,n,r,s⟩ v ⟨a,b,c,d,h,j,k,l⟩
      refine ⟨n*(2*a+c)-m*b,?_⟩
      simp [pairing,r,s,h,j]
      ring
  have rect (T : AddSubgroup ℂ) (t : ℝ) (ht : t ≠ 0)
      (hm : ∀ z : ℂ, z ∈ T ↔ ∃ a b : ℤ, z.re = t*a ∧ z.im = b) :
      IsFullLattice1 T := by
    let e : ℂ ≃ₗ[ℝ] (Fin 2 → ℝ) := {
      toFun := fun z => ![z.re/t,z.im]
      invFun := fun f => ⟨t*f 0,f 1⟩
      left_inv := by intro z; apply Complex.ext <;> simp; field_simp
      right_inv := by intro f; funext i; fin_cases i <;> simp [ht]
      map_add' := by intros; funext i; fin_cases i <;> simp [add_div]
      map_smul' := by intros; funext i; fin_cases i <;> simp; ring }
    refine ⟨Module.Basis.ofEquivFun e, fun v => ?_⟩
    simp_rw [coords,hm]
    constructor
    · rintro ⟨a,b,h,j⟩
      refine ⟨![a,b], fun i => ?_⟩
      fin_cases i <;> simp [e,h,j,ht]
    · rintro ⟨f,h⟩
      have hh : v.re/t = f 0 := h 0
      exact ⟨f 0,f 1,by rw [mul_comm]; exact (div_eq_iff ht).mp hh,h 1⟩
  have hd (z : ℂ) : z ∈ dualLattice1 A ↔ ∃ a b : ℤ, z.re = a ∧ 2*z.im = b := by
    change (∀ v ∈ A, ∃ n : ℤ, pairing1 z v = n) ↔ _
    constructor
    · intro h
      obtain ⟨a,r⟩ := h I ((ha _).mpr ⟨0,1,by simp⟩)
      obtain ⟨b,s⟩ := h 2 ((ha _).mpr ⟨1,0,by simp⟩)
      simp [pairing1] at r s
      exact ⟨-a,b,by push_cast; linarith,by linarith⟩
    · rintro ⟨a,b,r,s⟩ v hv
      obtain ⟨c,d,h,j⟩ := (ha v).mp hv
      refine ⟨b*c-a*d,?_⟩
      simp [pairing1,r,h,j]
      rw [← s]
      ring
  refine ⟨L,S,S,J,J,full,pol,?_,?_,stable,inj,fixS,inj,fixS,
    rect A 2 (by norm_num) ha,rect B 1 one_ne_zero (by simpa using hb),?_,?_⟩
  · apply LinearEquiv.ext
    intro v
    simp [S]
  · intro w z
    simp [S,pairing]
  · refine ⟨2,by norm_num,fun z hz => (hb _).mpr ?_⟩
    -- Multiplication by 2 clears the half-period of the dual of A.
    obtain ⟨a,b,r,s⟩ := (hd _).mp hz
    exact ⟨2*a,b,by simp [r,s]⟩
  · rintro ⟨u,hu,h⟩
    have rot (z : ℂ) (hz : z ∈ B) : I*z ∈ B := by
      obtain ⟨a,b,r,s⟩ := (hb _).mp hz
      exact (hb _).mpr ⟨-b,a,by simp [r,s]⟩
    -- A scalar isomorphism would transfer stability under I back to the dual of A.
    let w : ℂ := ⟨0,1/2⟩
    have hw : w ∈ dualLattice1 A := (hd _).mpr ⟨0,1,by norm_num [w]⟩
    have hwu : u*w ∈ B := (h _).mpr ⟨w,hw,rfl⟩
    obtain ⟨v,hv,eq⟩ := (h _).mp (rot _ hwu)
    have ev : v = I*w := mul_left_cancel₀ hu (by rw [← eq]; ring)
    rw [ev] at hv
    obtain ⟨a,b,r,s⟩ := (hd _).mp hv
    norm_num [w] at r
    have bad : 2*a = -1 := by
      exact_mod_cast (show 2*(a : ℝ) = -1 by linarith)
    omega
