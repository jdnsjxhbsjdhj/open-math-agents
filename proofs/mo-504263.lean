import OMAStatements.S_mo_504263

namespace OMA.S_mo_504263
open Complex Set
noncomputable section
open scoped Classical
variable {u : ℂ}

def seed (u : ℂ) (p : V) : Prop :=
  ∃ r : ℂ, (p=(0,1,r) ∧ r^2 = -1) ∨ (p=(1,0,r) ∧ r^2 = -u) ∨
    (p=(1,r,0) ∧ r^2 = -1)

lemma fromBase (hu : u^3=1) {p : V} (hp : normal p) (hz : sextic u p=0)
    (e : p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2 = 0) : seed u p := by
  rcases p with ⟨a,b,c⟩
  change a=0 ∨ b=0 ∨ c=0 at e
  have form (a c : ℂ) : sextic u (a,0,c) = (c^2+u*a^2)^3 := by
    unfold sextic;dsimp; linear_combination -a^6*hu
  rcases e with e|e|e
  · subst a
    have eq : (b^2+c^2)^3=0 := by simpa [sextic] using hz
    have t := (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp eq
    simp only [normal] at hp
    rcases hp with l|⟨_,rfl⟩|⟨_,rfl,rfl⟩
    · exact (zero_ne_one l).elim
    · exact ⟨c,Or.inl ⟨rfl,by linear_combination t⟩⟩
    · norm_num at t
  · subst b
    rw [form] at hz
    have t := (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp hz
    simp only [normal] at hp
    rcases hp with rfl|⟨_,l⟩|⟨rfl,_,rfl⟩
    · exact ⟨c,Or.inr (Or.inl ⟨rfl,by linear_combination t⟩)⟩
    · exact (zero_ne_one l).elim
    · norm_num at t
  · subst c
    have eq : (a^2+b^2)^3=0 := by simpa [sextic] using hz
    have t := (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp eq
    simp only [normal] at hp
    rcases hp with rfl|⟨rfl,rfl⟩|⟨_,_,l⟩
    · exact ⟨b,Or.inr (Or.inr ⟨rfl,by linear_combination t⟩)⟩
    · norm_num at t
    · exact (zero_ne_one l).elim

lemma gradient (u a b c l m n : ℂ) :
    derivLine (sextic u) (a,b,c) (l,m,n) =
      6*a*((a^2+b^2+c^2)^2+(u-1)*c^4+2*(u^2-1)*a^2*c^2)*l +
      6*b*(a^2+b^2+c^2)^2*m +
      6*c*((a^2+b^2+c^2)^2+2*(u-1)*a^2*c^2+(u^2-1)*a^4)*n := by
  have term (z w : ℂ) : HasDerivAt (fun t : ℂ => z+t*w) w 0 := by
    simpa using (hasDerivAt_const (0:ℂ) z).fun_add ((hasDerivAt_id' _).mul_const w)
  have x := term a l
  have y := term b m
  have z := term c n
  have f := ((((x.fun_pow 2).fun_add (y.fun_pow 2)).fun_add (z.fun_pow 2)).fun_pow 3).fun_add
    (((x.fun_pow 2).const_mul (3*(u-1))).fun_mul (z.fun_pow 4))
  have e := f.fun_add (((x.fun_pow 4).const_mul (3*(u^2-1))).fun_mul (z.fun_pow 2))
  unfold derivLine
  convert! e.deriv using 1
  norm_num
  ring

lemma seedVan (hu : u^3=1) {p : V} (h : seed u p) :
    normal p ∧ sextic u p=0 ∧ ∀ t, derivLine (sextic u) p t = 0 := by
  obtain ⟨r,⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩⟩ := h
  · refine ⟨Or.inr (Or.inl ⟨rfl,rfl⟩),by simp [sextic,e],?_⟩
    rintro ⟨a,b,c⟩
    rw [gradient];simp [e]
  · refine ⟨Or.inl rfl,?_,?_⟩
    · simp only [sextic,show r^4=(r^2)^2 by ring,e]
      linear_combination -hu
    · rintro ⟨a,b,c⟩
      rw [gradient,show r^4=(r^2)^2 by ring,e]
      linear_combination -6*a*hu
  · refine ⟨Or.inl rfl,by simp [sextic,e],?_⟩
    rintro ⟨a,b,c⟩
    rw [gradient];simp [e]

lemma singularOnly (hu : u^3=1) (ne : u≠1) {p : V} (hp : normal p)
    (onF : sextic u p=0) (z : ∀ t, derivLine (sextic u) p t = 0) : seed u p := by
  apply fromBase hu hp onF
  rcases p with ⟨x,y,w⟩
  change x=0 ∨ y=0 ∨ w=0
  by_contra! hs
  obtain ⟨nx,ny,nw⟩ := hs
  have ex := z (1,0,0)
  have ey := z (0,1,0)
  have ew := z (0,0,1)
  rw [gradient] at ex ey ew
  simp only [mul_zero,zero_add,add_zero,mul_one] at ex ey ew
  replace ex := (mul_eq_zero.mp ex).resolve_left (mul_ne_zero (by norm_num) nx)
  replace ey := (mul_eq_zero.mp ey).resolve_left (mul_ne_zero (by norm_num) ny)
  replace ew := (mul_eq_zero.mp ew).resolve_left (mul_ne_zero (by norm_num) nw)
  have bad : (3:ℂ)*(u-1)*w^4*x^2 = 0 := by
    linear_combination -x^2*ex + (x^2-2*w^2)*ey + 2*w^2*ew
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr ne))
    (pow_ne_zero _ nw)) (pow_ne_zero _ nx)) bad
end
end OMA.S_mo_504263

namespace OMA.S_mo_504263
open Complex Set Topology Filter
noncomputable section
open scoped Classical

lemma rootChart {d : ℕ} (hd : 0<d) {w : ℂ} (hw : w≠0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (w^d) ∧
      (∀ᶠ z in 𝓝 w, g (z^d) = z) ∧ ∀ᶠ t in 𝓝 (w^d), (g t)^d = t := by
  have a : AnalyticAt ℂ (fun z : ℂ => z^d) w := analyticAt_id.fun_pow _
  have b : deriv (fun z : ℂ => z^d) w ≠ 0 := by
    rw [((hasDerivAt_id' w).fun_pow d).deriv]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hd.ne') (pow_ne_zero _ hw)) one_ne_zero
  exact ⟨_,a.analyticAt_localInverse b,a.hasStrictDerivAt.eventually_left_inverse b,
    a.hasStrictDerivAt.eventually_right_inverse b⟩

lemma sqUnit (U : Plane → ℂ) (a : AnalyticAt ℂ U 0) (nz : U 0≠0) :
    ∃ V : Plane → ℂ, AnalyticAt ℂ V 0 ∧ V 0≠0 ∧ ∀ z, V z ^2 = U z := by
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (U 0) (by decide : 0 < 2)
  let g := fun z => (U z/U 0)^((↑(2:ℕ):ℂ)⁻¹)
  have ag : AnalyticAt ℂ g 0 := by
    have r : AnalyticAt ℂ (fun z => U z/U 0) 0 := a.div analyticAt_const nz
    exact r.cpow analyticAt_const (by simp [div_self nz])
  have hs (z : Plane) : (b * g z)^2 = U z := by
    rw [mul_pow,hb]
    unfold g
    rw [cpow_nat_inv_pow _ (by decide),mul_div_cancel₀ _ nz]
  exact ⟨fun z => b*g z,analyticAt_const.fun_mul ag,
    fun he => nz (by dsimp only at he;rw [← hs 0,he];simp),hs⟩

lemma coordinates (r : ℂ) (hr : r ≠ 0) (U : Plane → ℂ)
    (a : AnalyticAt ℂ U 0) (nz : U 0≠0) :
    ∃ f : Plane → Plane, AnalyticAt ℂ f 0 ∧ f 0 = 0 ∧ Function.Bijective (fderiv ℂ f 0) ∧
    ∀ z : Plane, z.1^2 * U z + (z.2 * (2*r+z.2))^3 = (f z).1^2 + (f z).2^3 := by
  obtain ⟨V,hV,v0,sqV⟩ := sqUnit U a nz
  let f := fun z : Plane => (z.1*V z,z.2*(2*r+z.2))
  have ag : AnalyticAt ℂ (fun z : Plane => 2*r+z.2) 0 := analyticAt_const.fun_add analyticAt_snd
  have ad : AnalyticAt ℂ f 0 := (analyticAt_fst.fun_mul hV).prod (analyticAt_snd.fun_mul ag)
  have e (z : Plane) : fderiv ℂ f 0 z = (V 0 * z.1,2*r*z.2) := by
    have hf := ((hasFDerivAt_fst (𝕜:=ℂ) (p:= (0:Plane))).fun_mul hV.hasStrictFDerivAt.hasFDerivAt).prodMk
      ((hasFDerivAt_snd (𝕜:=ℂ) (p:= (0:Plane))).fun_mul ag.hasStrictFDerivAt.hasFDerivAt)
    unfold f
    rw [hf.fderiv]
    simp
  refine ⟨f,ad,by simp [f],?_,?_⟩
  · have ne := mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hr
    constructor
    · intro x y h
      rw [e,e] at h
      exact Prod.ext (mul_left_cancel₀ v0 (congrArg Prod.fst h))
        (mul_left_cancel₀ ne (congrArg Prod.snd h))
    · intro y
      exact ⟨(y.1/V 0,y.2/(2*r)),by rw [e];simp [mul_div_cancel₀ _ v0,mul_div_cancel₀ _ ne]⟩
  · intro z
    simp only [f,mul_pow,sqV]
end
end OMA.S_mo_504263

namespace OMA.S_mo_504263
open Complex Set Topology Filter
noncomputable section
open scoped Classical
variable {u : ℂ}

def common (r : ℂ) (z : Plane) :=
  3*(1+(r+z.2)^2)^2 + 3*(1+(r+z.2)^2)*z.1^2 + z.1^4

lemma ac (r : ℂ) : AnalyticAt ℂ (common r) 0 := by
  unfold common
  repeat' first | exact analyticAt_const | exact analyticAt_fst | exact analyticAt_snd |
    apply AnalyticAt.fun_add | apply AnalyticAt.fun_mul

lemma un (hu : u^3=1) : u ≠ 0 := by intro h; simp [h] at hu
lemma squareNe (hu : u^3=1) (ne : u≠1) : u^2 ≠ 1 := by
  intro h
  rw [show u^3 = u^2*u by ring,h,one_mul] at hu
  exact ne hu

lemma normalForms (hu : u^3=1) (ne : u≠1) {p : V} (h : seed u p) :
    ∃ (i : Fin 3) (r : ℂ) (U : Plane → ℂ), patch i r 0 = p ∧ r≠0 ∧
      AnalyticAt ℂ U 0 ∧ U 0≠0 ∧ ∀ z : Plane, sextic u (patch i r z) =
        z.1^2 * U z + (z.2*(2*r+z.2))^3 := by
  obtain ⟨r,⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩⟩ := h
  · let U (z : Plane) := common r z + 3*(u-1)*(r+z.2)^4 +
      3*(u^2-1)*z.1^2*(r+z.2)^2
    refine ⟨0,r,U,by simp [patch],by intro t; simp [t] at e,?_,?_,?_⟩
    · unfold U
      repeat' first | exact ac r | exact analyticAt_const | exact analyticAt_fst |
        exact analyticAt_snd | apply AnalyticAt.fun_add | apply AnalyticAt.fun_mul
    · simp [U,common,e,show r^4=1 by rw [show r^4=(r^2)^2 by ring,e];norm_num,ne,sub_ne_zero]
    · intro z
      have he : 1+(r+z.2)^2 = z.2*(2*r+z.2) := by linear_combination e
      simp [patch,sextic,U,common]
      rw [←he];ring
  · refine ⟨1,r,common r,by simp [patch],?_,ac r,?_,?_⟩
    · intro z
      rw [z] at e
      exact un hu (by simpa using e.symm)
    · simp [common,e];intro h;apply ne;linear_combination -h
    · intro z
      have he : u+(r+z.2)^2 = z.2*(2*r+z.2) := by linear_combination e
      simp [patch,sextic,common]
      rw [←he]
      linear_combination -hu
  · let U (z : Plane) := common r z + 3*(u-1)*z.1^2 + 3*(u^2-1)
    refine ⟨2,r,U,by simp [patch],by intro t; simp [t] at e,?_,?_,?_⟩
    · unfold U
      repeat' first | exact ac r | exact analyticAt_const | exact analyticAt_fst |
        exact analyticAt_snd | apply AnalyticAt.fun_add | apply AnalyticAt.fun_mul
    · simp [U,common,e,squareNe hu ne,sub_ne_zero]
    · intro z
      have he : 1+(r+z.2)^2 = z.2*(2*r+z.2) := by linear_combination e
      simp [patch,sextic,U,common]
      rw [←he];ring

lemma actual (hu : u^3=1) (ne : u≠1) {p : V} (h : seed u p)
    {d : ℕ} (hd : 0<d) {w : ℂ} (hw : w≠0) : ordinary (sextic u) d (p,w) := by
  obtain ⟨i,r,U,hp,nr,hU,nU,form⟩ := normalForms hu ne h
  obtain ⟨f,a,z,b,e⟩ := coordinates r nr U hU nU
  exact ⟨rootChart hd hw,i,r,f,hp,a,z,b,fun t => (form t).trans (e t)⟩
end
end OMA.S_mo_504263

namespace OMA.S_mo_504263
open Complex Set Polynomial
noncomputable section
open scoped Classical
variable {u : ℂ}

def six (r : ℂ) : Finset V :=
  {(0,1,I),(0,1,-I),(1,0,r),(1,0,-r),(1,I,0),(1,-I,0)}

lemma sixSize {r : ℂ} (nr : r≠0) : (six r).card = 6 := by
  have a : I ≠ -I := by intro h;have := congrArg Complex.im h;norm_num at this
  have b : r ≠ -r := by intro h;apply nr;linear_combination h/2
  simp [six,Finset.card_insert_of_notMem,a,b,I_ne_zero,nr]

lemma memSix {p : V} {r : ℂ} (hr : r^2 = -u) : p ∈ six r ↔ seed u p := by
  simp only [six,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl)
    · exact ⟨I,Or.inl ⟨rfl,I_sq⟩⟩
    · exact ⟨-I,Or.inl ⟨rfl,by rw [neg_sq,I_sq]⟩⟩
    · exact ⟨r,Or.inr (Or.inl ⟨rfl,hr⟩)⟩
    · exact ⟨-r,Or.inr (Or.inl ⟨rfl,by rw [neg_sq,hr]⟩)⟩
    · exact ⟨I,Or.inr (Or.inr ⟨rfl,I_sq⟩)⟩
    · exact ⟨-I,Or.inr (Or.inr ⟨rfl,by rw [neg_sq,I_sq]⟩)⟩
  · rintro ⟨v,⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩⟩
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (e.trans I_sq.symm) with rfl|rfl <;> simp
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (e.trans hr.symm) with rfl|rfl <;> simp
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (e.trans I_sq.symm) with rfl|rfl <;> simp

lemma countRoots {d : ℕ} (hd : 0<d) {x : ℂ} (hx : x ≠ 0) :
    (nthRootsFinset d x).card = d := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq x hd
  have nr : r≠0 := by intro h;rw [h,zero_pow hd.ne'] at hr;exact hx hr.symm
  have e : nthRootsFinset d x = (nthRootsFinset d (1:ℂ)).image (fun u => u*r) := by
    ext z
    rw [mem_nthRootsFinset hd,Finset.mem_image]
    constructor
    · intro hz
      exact ⟨z/r,(mem_nthRootsFinset hd _).mpr (by rw [div_pow,hz,hr,div_self hx]),
        div_mul_cancel₀ _ nr⟩
    · rintro ⟨v,hv,rfl⟩
      rw [mul_pow,(mem_nthRootsFinset hd _).mp hv,hr,one_mul]
  rw [e,Finset.card_image_of_injective _ (fun _ _ h => mul_right_cancel₀ nr h)]
  exact (isPrimitiveRoot_exp d hd.ne').card_nthRootsFinset

variable (B : V → ℂ) (d : ℕ)
def fibre (p : V) : Finset Point := (nthRootsFinset d (B p)).image (fun z => (p,z))
def pts (r : ℂ) : Finset Point := (six r).biUnion (fibre B d)

lemma enumerate (hd : 0<d) {r : ℂ} (hr : r^2= -u) (p : V) (z : ℂ) :
    (p,z) ∈ pts B d r ↔ seed u p ∧ z^d=B p := by
  simp [pts,fibre,memSix hr,mem_nthRootsFinset hd]

lemma avoids (hu : u^3=1) (tr : transverse B (sextic u)) (p : V) (h : seed u p) :
    B p ≠ 0 := by
  obtain ⟨n,e,z⟩ := seedVan hu h
  intro t
  obtain ⟨v,_,a⟩ := tr p n t e
  exact a (z v)

lemma countAll (hu : u^3=1) (tr : transverse B (sextic u)) (hd : 0<d)
    {r : ℂ} (hr : r^2= -u) (nr : r≠0) : (pts B d r).card=6*d := by
  have pd : (↑(six r) : Set V).PairwiseDisjoint (fibre B d) := by
    intro a _ b _ ne
    rw [Function.onFun,Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨w,_,he⟩ := Finset.mem_image.mp h2
    exact ne (congrArg Prod.fst he.symm)
  rw [pts,Finset.card_biUnion pd]
  have k (p) (hp : p ∈ six r) : (fibre B d p).card = d := by
    unfold fibre
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
    exact countRoots hd (avoids B hu tr p ((memSix hr).mp hp))
  rw [Finset.sum_congr rfl k,Finset.sum_const,sixSize nr,smul_eq_mul]

end
end OMA.S_mo_504263

namespace OMA.S_mo_504263
open Complex Polynomial
noncomputable section
open scoped Classical

lemma three {d : ℕ} (hd : 3≤d) {k : ℂ} (nz : k≠0) (a b c : ℂ)
    (h : ∀ z : ℂ, z^d=k → a+b*z+c*z^2=0) : a=0 ∧ b=0 ∧ c=0 := by
  have cd := countRoots (d:=d) (by omega) nz
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := Finset.two_lt_card.mp
    (by omega : 2 < (nthRootsFinset d k).card)
  have eq (w : ℂ) (hw : w ∈ nthRootsFinset d k) : a+b*w+c*w^2=0 :=
    h w ((mem_nthRootsFinset (by omega : 0<d) k).mp hw)
  have pair (w : ℂ) (hw : w ∈ nthRootsFinset d k) (n : x ≠ w) :
      b + c*(x+w)=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr n)
    linear_combination eq x hx - eq w hw
  have cz : c=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr yz)
    linear_combination pair y hy xy - pair z hz xz
  have bz : b=0 := by simpa [cz] using pair y hy xy
  exact ⟨by simpa [cz,bz] using eq x hx,bz,cz⟩

lemma solveSigns {x y r : ℂ} (hr : r≠0) (p : x+y*r=0) (n : x-y*r=0) : x=0 ∧ y=0 := by
  refine ⟨by linear_combination p/2+n/2,?_⟩
  apply mul_right_cancel₀ hr
  linear_combination p/2-n/2

set_option maxHeartbeats 700000 in
lemma avoidAll {u r : ℂ} (hu : u^3=1) (ne : u≠1) (hr : r^2= -u) (nr : r≠0)
    {B : V → ℂ} (tr : transverse B (sextic u)) {d : ℕ} (hd : 3≤d)
    (q : Fin 10 → ℂ) (all : ∀ p ∈ pts B d r, quad q p = 0) : q=0 := by
  have triple (x y z : ℂ) (h : (x,y,z) ∈ six r) :
      q 0*x^2 + q 1*y^2 + q 2*z^2 + q 3*x*y + q 4*x*z + q 5*y*z = 0 ∧
      q 6*x+q 7*y+q 8*z=0 ∧ q 9=0 := by
    have onp := (memSix hr).mp h
    apply three hd (avoids B hu tr _ onp)
    exact fun w e => all ((x,y,z),w) ((enumerate B d (by omega) hr (x,y,z) w).mpr ⟨onp,e⟩)
  have a := triple 0 1 I (by simp [six])
  have b := triple 0 1 (-I) (by simp [six])
  have c := triple 1 0 r (by simp [six])
  have f := triple 1 0 (-r) (by simp [six])
  have g := triple 1 I 0 (by simp [six])
  have j := triple 1 (-I) 0 (by simp [six])
  simp only [zero_pow (by decide : 2≠0),one_pow,mul_zero,zero_mul,mul_one,zero_add,add_zero,sub_zero,
    neg_sq,I_sq,hr,mul_neg,mul_one,← sub_eq_add_neg] at a b c f g j
  obtain ⟨e12,q5⟩ := solveSigns I_ne_zero a.1 b.1
  obtain ⟨e02,q4⟩ := solveSigns nr c.1 f.1
  obtain ⟨e01,q3⟩ := solveSigns I_ne_zero g.1 j.1
  obtain ⟨q7,q8⟩ := solveSigns I_ne_zero a.2.1 b.2.1
  have q6 := (solveSigns nr c.2.1 f.2.1).1
  have q9 := a.2.2
  have q2 : q 2=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination e12+e01-e02
  have q1 : q 1=0 := by linear_combination e12+q2
  have q0 : q 0=0 := by linear_combination e01+q1
  funext i
  fin_cases i <;> simp [q0,q1,q2,q3,q4,q5,q6,q7,q8,q9]
end
end OMA.S_mo_504263

open OMA.S_mo_504263 Complex
open scoped Classical

theorem OMA.solution : type_of% @OMA.S_mo_504263.main := by
  constructor
  · have h := isPrimitiveRoot_exp 3 (by decide)
    exact ⟨_,h.pow_eq_one,h.ne_one (by decide)⟩
  intro u hu ne
  constructor
  · rintro ⟨x,y,z⟩ c
    simp [sextic]
    ring
  intro d hd B _ _ _ tr
  have pd : 0<d := by omega
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (-u) (by decide : 0 < 2)
  have nr : r≠0 := by
    intro h
    rw [h] at hr
    exact un hu (by simpa using hr.symm)
  refine ⟨pts B d r,countAll B d hu tr pd hr nr,?_,?_,avoidAll hu ne hr nr tr hd⟩
  · rintro ⟨p,w⟩
    rw [enumerate B d pd hr]
    constructor
    · rintro ⟨s,e⟩
      obtain ⟨n,z,h⟩ := seedVan hu s
      exact ⟨n,e,z,fun t _ _ => h t⟩
    · rintro ⟨n,e,z,sing⟩
      have nz : w ≠ 0 := by
        intro he
        change w^d = B p at e
        rw [he,zero_pow pd.ne'] at e
        obtain ⟨l,hl,hf⟩ := tr _ n e.symm z
        exact hf (sing l 0 (by rw [mul_zero,hl]))
      have nw : (d:ℂ)*w^(d-1) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast pd.ne') (pow_ne_zero _ nz)
      exact ⟨singularOnly hu ne n z (fun t =>
        sing t _ (mul_div_cancel₀ (derivLine B p t) nw)),e⟩
  · rintro ⟨p,w⟩ h
    obtain ⟨s,e⟩ := (enumerate B d pd hr p w).mp h
    apply actual hu ne s pd
    intro hw
    exact avoids B hu tr p s (by rw [←e,hw,zero_pow pd.ne'])
