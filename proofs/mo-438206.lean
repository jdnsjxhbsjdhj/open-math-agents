import OMAStatements.S_mo_438206

/-!
Source: https://mathoverflow.net/questions/438206
Credit: @Cameron-Lyons (Codex)

We check the Hodge signs with a square completion and a maximal
isotropic subspace. For the obstruction, a rational form would give
semilinear transports for every field automorphism of ℂ. The square-zero
lines single out x,y up to exchange, and their products determine the
remaining axes. The invariant (1+2t)²/t recovers t up to 1/(4t).
No conjugate of √2 other than itself can have the same invariant.

The fixed-field argument reuses the author's descent proof for
MO 406665 (https://lefttosolve.com/r/98651), applied to the algebraic
number √2.
-/

namespace OMA.S_mo_438206
noncomputable section

variable {K : Type} [CommRing K]

private theorem laws (t : K) : GradedLaws t := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intros <;> (try ext) <;>
    simp [times,cup,pair,dot3,dot4,X,Y,U,V] <;> ring

private theorem pd : Duality K := by
  constructor <;> intro a h
  · have := h X; have := h Y; have := h U; have := h V
    simp [dot4,X,Y,U,V] at *
    ext <;> simp [*]
  · have := h (cup 0 X Y); have := h (cup 0 X U); have := h (cup 0 Y U)
    have := h (cup 0 U V); have := h (cup 0 Y V); have := h (cup 0 X V)
    simp [pair,dot3,cup,X,Y,U,V] at *
    ext <;> simp [*]

private theorem qX (t : ℝ) (a : D ℝ) :
    q t a X = 4*a.2.1+6*a.2.2.1+(12+2*t)*a.2.2.2 := by
  simp [q,pair,dot3,cup,L,X]
  ring

private theorem qLX (t : ℝ) : q t L X = 36+2*t := by rw [qX]; unfold L; ring

private theorem qshift (t : ℝ) (a b y : D ℝ) (r : ℝ) :
    q t (a - r • b) y = q t a y - r * q t b y := by
  simp [q,pair,dot3,cup,L]
  ring

private theorem qsymm (t : ℝ) (a b : D ℝ) : q t a b = q t b a :=
  (laws t).2.2.2.1 _ _

private theorem volume {t : ℝ} (ht : 1 < t) : 0 < q t L L := by
  simp [q,pair,dot3,cup,L]
  linarith

/-- On the orthogonal hyperplane of the isotropic class x the form
is negative semidefinite, with radical exactly the line of x. -/
private theorem hyperplane {t : ℝ} (ht : 1 < t) (h2 : t < 2)
    (a : D ℝ) (hx : q t a X = 0) (ha : 0 ≤ q t a a) :
    a = a.1 • X ∧ q t a a = 0 := by
  have hp : 0 < 460+(2-t)*(118+t) := by nlinarith
  have h : 14 * q t a a + (14*a.2.2.1+(16+t)*a.2.2.2)^2 +
      (460+(2-t)*(118+t))*a.2.2.2^2 = 14*(2*a.1+3*a.2.2.1+7*a.2.2.2)*q t a X := by
    rw [qX]
    simp [q,pair,dot3,cup,L]
    ring
  rw [hx,mul_zero] at h
  have hd : a.2.2.2 = 0 := by
    by_contra hn
    have := mul_pos hp (sq_pos_of_ne_zero hn)
    linarith [sq_nonneg (14*a.2.2.1+(16+t)*a.2.2.2)]
  rw [hd] at h
  have hc : a.2.2.1 = 0 := by nlinarith [sq_nonneg a.2.2.1]
  rw [qX,hd,hc] at hx
  have hb : a.2.1 = 0 := by linarith
  constructor
  · ext <;> simp [X,hb,hc,hd]
  · rw [hc] at h
    linarith

private theorem negative {t : ℝ} (ht : 1 < t) (h2 : t < 2)
    (a : D ℝ) (hl : q t a L = 0) (hn : a ≠ 0) : q t a a < 0 := by
  by_contra! h
  have hp : q t L X ≠ 0 := by rw [qLX];linarith
  let r := q t a X / q t L X
  have hx : q t (a - r • L) X = 0 := by
    unfold r; rw [qshift,div_mul_cancel₀ _ hp,sub_self]
  have e : q t (a - r • L) (a - r • L) = q t a a + r^2*q t L L := by
    rw [qshift,qsymm t a (a - r • L),qshift,qsymm t L (a - r • L),qshift,
      hl,qsymm t L a,hl]
    ring
  obtain ⟨ha,he⟩ := hyperplane ht h2 _ hx (by
    rw [e]
    exact add_nonneg h (mul_nonneg (sq_nonneg _) (volume ht).le))
  rw [e] at he
  have hr : r = 0 := by
    by_contra hr
    linarith [mul_pos (sq_pos_of_ne_zero hr) (volume ht)]
  rw [hr,zero_smul,sub_zero] at ha
  have hh : a.1 * q t L X = 0 := by
    have he' : q t (a.1 • X) L = a.1 * q t L X := by
      rw [← qsymm t X L]
      simp [q,pair,dot3,cup,L,X]
      ring
    rw [← he',← ha,hl]
  exact hn (ha.trans (by rw [(mul_eq_zero.mp hh).resolve_right hp,zero_smul]))

/-- The lower three coordinates of L times this vector vanish. -/
private def k0 : D ℝ := (-3,-3,-2,1)

private theorem qk (t : ℝ) : q t k0 L = -216+20*t := by
  simp [k0,q,pair,cup,dot3,L]
  ring

private theorem sameTail {t : ℝ} (h2 : t < 2) (z : E ℝ) :
    ∃ a : D ℝ, (cup t L a).2 = z.2 ∧ q t a L = 0 := by
  let b : D ℝ := (z.2.2.2,z.2.2.1,z.2.1,0)
  let r := q t b L / q t k0 L
  refine ⟨b - r • k0,?_,?_⟩
  · ext <;> simp [cup,L,b,k0] <;> ring
  · have hk : q t k0 L ≠ 0 := by rw [qk]; linarith
    unfold r
    rw [qshift,div_mul_cancel₀ _ hk,sub_self]

private theorem middle {t : ℝ} (ht : 1 < t) (h2 : t < 2)
    (z : E ℝ) (h : ∀ a, pair z (cup t L a) = 0) (hz : z ≠ 0) :
    0 < pair z z := by
  obtain ⟨a,ha,he⟩ := sameTail h2 z
  have eq : pair z z + q t a a = 2*pair z (cup t L a) := by
    unfold q pair
    rw [ha]
    unfold dot3
    ring
  rw [h,mul_zero] at eq
  have hn : a ≠ 0 := by
    intro e
    subst a
    have h₁ := h U
    have h₂ := h Y
    have h₃ := h X
    simp [cup,L] at ha
    simp [pair,← ha,dot3,cup,L,X,Y,U] at h₁ h₂ h₃
    apply hz
    ext <;> simp [← ha,h₁,h₂,h₃]
  linarith [negative ht h2 a he hn]

/-- The comparison forced by a rational multiplication table. No
restrictions are imposed on how either basis is changed. -/
private structure Transport (t : ℂ) (σ : ℂ ≃+* ℂ) where
  f : D ℂ → D ℂ
  g : E ℂ → E ℂ
  onto : Function.Surjective f
  z : g 0 = 0
  add₁ : ∀ a b, f (a+b) = f a + f b
  smul₁ : ∀ r a, f (r • a) = σ r • f a
  add₂ : ∀ a b, g (a+b) = g a + g b
  smul₂ : ∀ r a, g (r • a) = σ r • g a
  prod : ∀ a b, cup t (f a) (f b) = g (cup t a b)

private theorem transport {t : ℂ} (ht : RationalTable t) (σ : ℂ ≃+* ℂ) :
    Nonempty (Transport t σ) := by
  obtain ⟨e,h,c,hc⟩ := ht
  refine ⟨⟨fun x => e.symm (fun i => σ (e x i)),fun x => h.symm (fun i => σ (h x i)),
    fun a => ⟨e.symm (fun i => σ.symm (e a i)),?_⟩,?_,?_,?_,?_,?_,?_⟩⟩ <;> intros <;>
    (first | apply e.injective | apply h.injective) <;> funext i <;> simp [hc]

private theorem decomp (a : D ℂ) :
    a = a.1 • X + a.2.1 • Y + a.2.2.1 • U + a.2.2.2 • V := by
  ext <;> simp [X,Y,U,V]

private theorem pureV {t : ℂ} {a : D ℂ} (h : (cup t a a).2 = 0) (hn : a.2.2.2 ≠ 0) :
    a = (0,0,0,a.2.2.2) := by
  obtain ⟨a,b,c,d⟩ := a
  simp_all [cup,mul_comm]

private theorem pureLastZero {t : ℂ} {a : D ℂ}
    (h : (cup t a a).2 = 0) (he : (cup t a a).1.2.1 = 0) : a.2.2.2 = 0 := by
  by_contra hn
  rw [pureV h hn] at he
  simp [cup,hn] at he

private theorem squareZero {t : ℂ} {a : D ℂ} (h : cup t a a = 0) :
    a.2.2.2 = 0 ∧ a.2.2.1 = 0 ∧ a.1 * a.2.1 = 0 := by
  have hv := pureLastZero (a:=a) (t:=t) (by rw [h];rfl) (by rw [h];rfl)
  obtain ⟨a,b,c,d⟩ := a
  simp at hv
  subst hv
  simp [cup,mul_comm] at h ⊢
  obtain ⟨h1,h2,h3⟩ := h
  by_cases hc : c = 0 <;> simp_all

/-- Surjectivity keeps the last generator outside the first three axes
when these have already been preserved as a subspace. -/
private theorem outOfPlane {t : ℂ} {σ : ℂ ≃+* ℂ} (F : Transport t σ)
    (hX : (F.f X).2.2.2 = 0) (hY : (F.f Y).2.2.2 = 0)
    (hU : (F.f U).2.2.2 = 0) : (F.f V).2.2.2 ≠ 0 := by
  intro hV
  obtain ⟨a,ha⟩ := F.onto (0,0,0,1)
  rw [decomp a,F.add₁,F.add₁,F.add₁,F.smul₁,F.smul₁,F.smul₁,F.smul₁] at ha
  simpa [hX,hY,hU,hV] using congrArg (·.2.2.2) ha

private theorem full {t : ℂ} {σ : ℂ ≃+* ℂ} (F : Transport t σ)
    (hX : (F.f X).2.2.1 = 0) (hY : (F.f Y).2.2.1 = 0)
    (vX : (F.f X).2.2.2 = 0) (vY : (F.f Y).2.2.2 = 0)
    (vU : (F.f U).2.2.2 = 0) : (F.f U).2.2.1 ≠ 0 := by
  intro hU
  have hV := outOfPlane F vX vY vU
  obtain ⟨a,ha⟩ := F.onto (0,0,1,0)
  rw [decomp a,F.add₁,F.add₁,F.add₁,F.smul₁,F.smul₁,F.smul₁,F.smul₁] at ha
  have h1 := congrArg (·.2.2.2) ha
  have h2 := congrArg (·.2.2.1) ha
  simp [vX,vY,vU,hV] at h1
  simp [hX,hY,hU,h1] at h2

private theorem relU {t : ℂ} {σ : ℂ ≃+* ℂ} (F : Transport t σ) :
    cup t (F.f U) (F.f U) = cup t (F.f X) (F.f Y) := by
  rw [F.prod,F.prod]
  congr 1
  ext <;> simp [cup,U,X,Y]

private theorem relV {t : ℂ} {σ : ℂ ≃+* ℂ} (F : Transport t σ) :
    cup t (F.f V) (F.f V) = (1+2*σ t) • cup t (F.f X) (F.f Y) +
      (2:ℂ) • cup t (F.f X) (F.f U) + (2*σ t) • cup t (F.f Y) (F.f U) := by
  have h : cup t V V = (1+2*t) • cup t X Y +
      (2:ℂ) • cup t X U + (2*t) • cup t Y U := by
    ext <;> simp [cup,V,X,Y,U]
  rw [F.prod,F.prod,F.prod,F.prod,h,F.add₂,F.add₂,F.smul₂,F.smul₂,F.smul₂,
    map_add,map_one,map_mul,map_ofNat]

private theorem axes {t : ℂ} {σ : ℂ ≃+* ℂ} (F : Transport t σ) :
    ∃ a b p q c d : ℂ, a*b = 0 ∧ p*q = 0 ∧ c ≠ 0 ∧
      F.f X = (a,b,0,0) ∧ F.f Y = (p,q,0,0) ∧ F.f U = (0,0,c,0) ∧ F.f V = (0,0,0,d) := by
  have hxx : cup t (F.f X) (F.f X) = 0 := by rw [F.prod,show cup t X X = 0 by ext <;> simp [cup,X],F.z]
  have hyy : cup t (F.f Y) (F.f Y) = 0 := by rw [F.prod,show cup t Y Y = 0 by ext <;> simp [cup,Y],F.z]
  obtain ⟨vx,ux,hx⟩ := squareZero hxx
  obtain ⟨vy,uy,hy⟩ := squareZero hyy
  have vu : (F.f U).2.2.2 = 0 := by
    apply pureLastZero (t:=t)
    · rw [relU F]
      ext <;> simp [cup,vx,vy]
    · rw [relU F]
      simp [cup,vx,vy,ux,uy]
  have hv := outOfPlane F vx vy vu
  have hu := full F ux uy vx vy vu
  have e₁ := congrArg (·.1.2.1) (relU F)
  have e₂ := congrArg (·.1.2.2) (relU F)
  simp [cup,vx,vy,ux,uy,vu,mul_comm,hu] at e₁ e₂
  refine ⟨_,_,_,_,_,_,hx,hy,hu,?_,?_,?_,pureV (t:=t) ?_ hv⟩
  · ext <;> simp [ux,vx]
  · ext <;> simp [uy,vy]
  · ext <;> simp [e₁,e₂,vu]
  · rw [relV F]
    ext <;> simp [cup,vx,vy,vu]

/-- An invariant of the cup table. Scaling each axis cancels in
(1+2t)²/t, and swapping the two square-zero axes does not affect it. -/
private theorem invariant {t : ℂ} {σ : ℂ ≃+* ℂ} (F : Transport t σ) :
    (σ t - t) * (1 - 4*t*σ t) = 0 := by
  obtain ⟨a,b,p,q,c,d,h1,h2,hc,HX,HY,HU,HV⟩ := axes F
  have he := congrArg (·.1.1) (relU F)
  have e0 := congrArg (·.1.1) (relV F)
  have e1 := congrArg (·.1.2.1) (relV F)
  have e2 := congrArg (·.1.2.2) (relV F)
  simp [cup,HX,HY,HU,HV] at he e0 e1 e2
  refine (mul_eq_zero.mp ?_).resolve_right (pow_ne_zero 4 hc)
  linear_combination t*((1+2*t)*d^2+(1+2*σ t)*c^2)*(e0-(1+2*σ t)*he) -
    (1+2*t)^2*(d^2*e2/2+(b+σ t*q)*c*e1/2+c^2*(h1+σ t^2*h2-σ t*he))

section

open MvPolynomial

/-- Extend a change of coordinates on the pure transcendental algebra to ℂ. -/
lemma extendPolynomial {K : Type} [Field K] [Algebra K ℂ] {ι : Type} {v : ι → ℂ}
    (h : IsTranscendenceBasis K v) (σ : MvPolynomial ι K ≃+* MvPolynomial ι K) :
    ∃ τ : ℂ ≃+* ℂ, ∀ p : MvPolynomial ι K, τ (aeval v p) = aeval v (σ p) := by
  let S := Algebra.adjoin K (Set.range v)
  let _ : IsAlgClosure S ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis v h
  let e := h.1.aevalEquiv.toRingEquiv
  let f := (e.symm.trans σ).trans e
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ f,fun p => ?_⟩
  have hm (q : MvPolynomial ι K) : algebraMap S ℂ (e q) = aeval v q :=
    h.1.algebraMap_aevalEquiv q
  rw [← hm,IsAlgClosure.equivOfEquiv_algebraMap]
  simp only [f,RingEquiv.trans_apply,RingEquiv.symm_apply_apply]
  exact hm _

lemma extendSubfield (K : Type) [Field K] [Algebra K ℂ] (σ : K ≃+* K) :
    ∃ τ : ℂ ≃+* ℂ, ∀ x : K, τ (algebraMap K ℂ x) = algebraMap K ℂ (σ x) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K ℂ
  obtain ⟨τ,hτ⟩ := extendPolynomial hs (MvPolynomial.mapEquiv s σ)
  refine ⟨τ,fun x => ?_⟩
  simpa only [mapEquiv_apply,map_C,aeval_C,RingEquiv.coe_toRingHom] using hτ (C x)

/-- An algebraic number fixed by every automorphism of ℂ lies in the base field. -/
lemma subfield_fixed {F : Type} [Field F] [CharZero F] [Algebra F ℂ] (z : ℂ)
    (hz : IsAlgebraic F z) (h : ∀ σ : ℂ ≃+* ℂ, σ z = z) : ∃ r : F, algebraMap F ℂ r = z := by
  let K := algebraicClosure F ℂ
  let x : K := ⟨z,mem_algebraicClosure_iff.mpr hz⟩
  have hx : ∀ σ : K ≃ₐ[F] K, σ x = x := fun σ => by
    obtain ⟨τ,hτ⟩ := extendSubfield K σ.toRingEquiv
    exact (algebraMap K ℂ).injective ((hτ x).symm.trans (h τ))
  let _ := IsAlgClosure.isGalois F K
  obtain ⟨r,hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr hx
  refine ⟨r,?_⟩
  have he := congrArg (algebraMap K ℂ) hr
  rw [← IsScalarTower.algebraMap_apply F K ℂ] at he
  exact he
end

/-- From (σt-t)(1-4tσt) = 0 and t² = (σt)² = 2 we get σt = t. -/
private theorem noQ : ¬RationalTable ((Real.sqrt 2 : ℝ) : ℂ) := by
  intro ht
  let t : ℂ := Real.sqrt 2
  have h2 : t^2 = 2 := by unfold t; exact_mod_cast Real.sq_sqrt zero_le_two
  obtain ⟨r,hr⟩ := subfield_fixed (F := ℚ) t (.of_pow two_pos (by rw [h2]; exact isAlgebraic_natCast 2))
    fun σ => by
      obtain ⟨F⟩ := transport (t:=t) ht σ
      have hσ : σ t^2 = 2 := by rw [← map_pow,h2,map_ofNat]
      linear_combination (-(1+4*t*σ t)*invariant F-16*(σ t-t)*σ t^2*h2-32*(σ t-t)*hσ)/63
  exact irrational_sqrt_two ⟨r,Complex.ofReal_injective (by rw [Complex.ofReal_ratCast]; exact hr)⟩

private theorem widthsPos {t : ℝ} (ht : 1 < t) (h2 : t < 2)
    {p : D ℝ} (hp : 0 ≤ p.2.2.1) (hs : 0 ≤ p.2.2.2) :
    0 < (widths t p).1 ∧ 0 < (widths t p).2.1 ∧ 0 < (widths t p).2.2.1 ∧
    0 < (widths t p).2.2.2 := by
  have h := mul_nonneg (sub_nonneg.mpr ht.le) hs
  unfold widths
  refine ⟨?_,?_,?_,?_⟩ <;> dsimp <;> linarith

private theorem chartEq (t : ℝ) (z : D ℝ) : chart t z = z * widths t (chart t z) := by
  ext <;> simp [widths,chart]

private theorem productInjective {t : ℝ} (ht : 1 < t) (h2 : t < 2)
    {p : D ℝ} (hp : p ∈ body t) {a b : D ℝ}
    (he : a * widths t p = b * widths t p) : a = b := by
  obtain ⟨h1,h2',h3,h4⟩ := widthsPos (p:=p) ht h2 hp.1.2.2.1 hp.1.2.2.2
  exact Prod.ext (mul_right_cancel₀ h1.ne' (congrArg Prod.fst he))
    (Prod.ext (mul_right_cancel₀ h2'.ne' (congrArg (fun c => c.2.1) he))
    (Prod.ext (mul_right_cancel₀ h3.ne' (congrArg (fun c => c.2.2.1) he))
      (mul_right_cancel₀ h4.ne' (congrArg (fun c => c.2.2.2) he))))

private theorem covers {t : ℝ} (ht : 1 < t) (h2 : t < 2)
    {p : D ℝ} (hp : p ∈ body t) : ∃! z ∈ Set.Icc (0:D ℝ) 1, chart t z = p := by
  let z := p / widths t p
  obtain ⟨h1,h2',h3,h4⟩ := widthsPos (p:=p) ht h2 hp.1.2.2.1 hp.1.2.2.2
  have he : z * widths t p = p :=
    Prod.ext (div_mul_cancel₀ _ h1.ne') (Prod.ext (div_mul_cancel₀ _ h2'.ne')
      (Prod.ext (div_mul_cancel₀ _ h3.ne') (div_mul_cancel₀ _ h4.ne')))
  refine ⟨z,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · exact ⟨div_nonneg hp.1.1 h1.le, div_nonneg hp.1.2.1 h2'.le,
        div_nonneg hp.1.2.2.1 h3.le,div_nonneg hp.1.2.2.2 h4.le⟩
  · exact ⟨(div_le_one h1).mpr hp.2.1,(div_le_one h2').mpr hp.2.2.1,
        (div_le_one h3).mpr hp.2.2.2.1,(div_le_one h4).mpr hp.2.2.2.2⟩
  · have hs : z.2.2.2 = p.2.2.2 := by simp [z,widths]
    have hr : z.2.2.1*(1+2*p.2.2.2) = p.2.2.1 := congrArg (fun c => c.2.2.1) he
    unfold chart
    rw [hs]
    dsimp only
    rw [hr]
    have e1 := congrArg Prod.fst he
    have e2 := congrArg (fun c => c.2.1) he
    exact Prod.ext e1 (Prod.ext e2 rfl)
  · rintro y ⟨_,hy⟩
    apply productInjective ht h2 hp
    rw [he,← hy,← chartEq]

private theorem facets {t : ℝ} (ht : 1 < t) (h2 : t < 2) : Facets t := by
  refine ⟨fun p hp b he => productInjective ht h2 hp (by rw [zero_mul,he]),?_,
    fun _ hp => covers ht h2 hp,?_,?_,?_,?_,?_⟩
  · intro z hz
    have hr : 0 ≤ (chart t z).2.2.1 :=
      mul_nonneg hz.1.2.2.1 (add_nonneg zero_le_one
        (mul_nonneg (by norm_num) hz.1.2.2.2))
    obtain ⟨h1,h2',h3,h4⟩ := widthsPos (p:=chart t z) ht h2 hr hz.1.2.2.2
    refine ⟨?_,chartEq t z⟩
    change 0 ≤ chart t z ∧ chart t z ≤ widths t (chart t z)
    constructor
    · rw [chartEq]
      exact ⟨mul_nonneg hz.1.1 h1.le,mul_nonneg hz.1.2.1 h2'.le,
        mul_nonneg hz.1.2.2.1 h3.le,mul_nonneg hz.1.2.2.2 h4.le⟩
    · have h := chartEq t z
      apply le_trans h.le
      exact ⟨mul_le_of_le_one_left h1.le hz.2.1,mul_le_of_le_one_left h2'.le hz.2.2.1,
        mul_le_of_le_one_left h3.le hz.2.2.2.1,mul_le_of_le_one_left h4.le hz.2.2.2.2⟩
  all_goals ext <;> simp [cup,Rtop,Stop,X,Y,U,V,L] <;> ring

end
end OMA.S_mo_438206

section
open OMA.S_mo_438206

theorem OMA.solution : type_of% @OMA.S_mo_438206.main := by
  have h1 := Real.one_lt_sqrt_two
  have h2 : √2 < 2 := by simp
  exact ⟨_,rfl,h1,h2,facets h1 h2,laws _,pd,laws _,pd,⟨(volume h1).ne',fun a h =>
    Not.imp_symm (negative h1 h2 a (h L)) (h a).not_lt⟩,⟨volume h1,negative h1 h2,middle h1 h2⟩,noQ⟩

end
