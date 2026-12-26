import OMAStatements.S_wpc_mortality_2x2

/-!
# Undecidability of mortality for 2 x 2 integer matrices

Source: https://en.wikipedia.org/wiki/Matrix_mortality_problem
Proof architecture adapted from pure-math arguments in:
- T. Quartz, I. O. Shevchenko, H. De Sterck, and J. Liu,
  'Mortality is undecidable for 2x2 integer matrices', arXiv:2611.06562v1 (2026).
- Astra 6.3 (elicited by Evgeny Naumov),
  'Mortality of four 2x2 integer matrices', hexagon:2612.08015 (2026).

Self-contained original Lean 4.33.1 formalization (zero external Lean code used).
We disprove `ComputablePred OMA.S_wpc_mortality_2x2.Mortal` by a computable many-one
reduction from `ComputablePred.halting_problem 0`:
1. `Nat.Partrec.Code` -> multi-register Minsky machine (`RM`)
2. `RM` -> two-counter machine (`2CM`) via prime-power encoding
3. `2CM` -> reversed one-counter arithmetic program (`1CP`)
4. `1CP` -> finite family of nonsingular 2 x 2 integer matrices plus one rank-one
   matrix `S = c * r`, via `p`-adic periodic unary encoding `z_n = p^n / (1 - p^(n+1))`.
-/

namespace Mort2x2
open Function Relation
abbrev Mat4:=ℤ × ℤ × ℤ × ℤ
def toMat (q:Mat4):Matrix (Fin 2) (Fin 2) ℤ:=
 !![q.1,q.2.1;q.2.2.1,q.2.2.2]
def mul4 (a b:Mat4):Mat4:=
 (a.1*b.1+a.2.1*b.2.2.1,
  a.1*b.2.1+a.2.1*b.2.2.2,
  a.2.2.1*b.1+a.2.2.2*b.2.2.1,
  a.2.2.1*b.2.1+a.2.2.2*b.2.2.2)
lemma z3m (a b:Mat4):toMat (mul4 a b)=toMat a*toMat b:=by
 ext i j
 fin_cases i <;> fin_cases j <;> simp [toMat,mul4,Matrix.mul_apply,Fin.sum_univ_two]
def det4 (a:Mat4):ℤ:=a.1*a.2.2.2 - a.2.1*a.2.2.1
lemma z21 (a:Mat4):(toMat a).det=det4 a:=by
 simp [toMat,det4,Matrix.det_fin_two]
inductive P1:Type
 | pt (z:ℚ)
 | inf
 deriving DecidableEq
def act (M:Matrix (Fin 2) (Fin 2) ℤ):P1 → P1
 | .pt z =>
  let d:ℚ:=(M 1 0:ℚ)*z+(M 1 1:ℚ)
  if d=0 then .inf else .pt (((M 0 0:ℚ)*z+(M 0 1:ℚ))/d)
 | .inf =>
  if M 1 0=0 then .inf else .pt ((M 0 0:ℚ)/(M 1 0:ℚ))
def proj (v:Fin 2 → ℚ):P1:=
 if v 1=0 then .inf else .pt (v 0/v 1)
lemma proj_smul {c:ℚ} (hc:c ≠ 0) (v:Fin 2 → ℚ):proj (c • v)=proj v:=by
 simp only[proj,Pi.smul_apply,smul_eq_mul,mul_eq_zero,hc,false_or]
 split_ifs with h
 · rfl
 · congr 1;field_simp
lemma z2V (M:Matrix (Fin 2) (Fin 2) ℤ) (v:Fin 2 → ℚ) (hv:v ≠ 0) :
 proj (fun i=>∑ j:Fin 2,(M i j:ℚ)*v j)=act M (proj v):=by
 have hv':v 0 ≠ 0 ∨ v 1 ≠ 0:=by
  by_contra h;push Not at h;apply hv;ext i;fin_cases i <;> tauto
 by_cases h1:v 1=0
 · have h0:v 0 ≠ 0:=hv'.resolve_right (not_not.mpr h1)
   simp only[proj,h1,↓reduceIte,act,Fin.sum_univ_two,mul_zero,add_zero]
   by_cases m10:M 1 0=0
   · simp [m10]
   · have m10q:(M 1 0:ℚ) ≠ 0:=by exact_mod_cast m10
     have hm:(M 1 0:ℚ)*v 0 ≠ 0:=mul_ne_zero m10q h0
     simp only[m10,hm,↓reduceIte]
     congr 1;field_simp
 · simp only[proj,h1,↓reduceIte,act,Fin.sum_univ_two]
   have hd:(M 1 0:ℚ)*v 0+(M 1 1:ℚ)*v 1 =
    ((M 1 0:ℚ)*(v 0/v 1)+(M 1 1:ℚ))*v 1:=by field_simp
   have hn:(M 0 0:ℚ)*v 0+(M 0 1:ℚ)*v 1 =
    ((M 0 0:ℚ)*(v 0/v 1)+(M 0 1:ℚ))*v 1:=by field_simp
   rw [hd,hn]
   simp only[mul_eq_zero,h1,or_false]
   split_ifs with h
   · rfl
   · congr 1;field_simp
lemma z1T (M N:Matrix (Fin 2) (Fin 2) ℤ) (hN:N.det ≠ 0) (x:P1) :
 act (M*N) x=act M (act N x):=by
 obtain ⟨v,hv,rfl⟩:∃ v:Fin 2 → ℚ,v ≠ 0 ∧ proj v=x:=by
  cases x with
  | inf=>exact ⟨![1,0],by intro h;have:=congr_fun h 0;norm_num at this,by simp [proj]⟩
  | pt z=>exact ⟨![z,1],by intro h;have:=congr_fun h 1;norm_num at this,by simp [proj]⟩
 let w:Fin 2 → ℚ:=fun i=>∑ j:Fin 2,(N i j:ℚ)*v j
 have hw:w ≠ 0:=by
  intro h
  have hd:(N.map (Int.cast:ℤ → ℚ)).det ≠ 0:=by
   rw [show (N.map (Int.cast:ℤ → ℚ)).det=(N.det:ℚ) by
    simp [Matrix.det_fin_two]]
   exact_mod_cast hN
  have hmul:Matrix.mulVec (N.map (Int.cast:ℤ → ℚ)) v=0:=by
   ext i;simpa [w,Matrix.mulVec,dotProduct] using congr_fun h i
  have hinv:=congr_arg (Matrix.mulVec (N.map (Int.cast:ℤ → ℚ))⁻¹) hmul
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
   Matrix.one_mulVec,Matrix.mulVec_zero] at hinv
  exact hv hinv
 rw [← z2V (M*N) v hv,← z2V N v hv,← z2V M w hw]
 congr 1;ext i
 simp only[w,Matrix.mul_apply,Int.cast_add,Int.cast_mul,Fin.sum_univ_two]
 ring
lemma z39 (x:P1):act (1:Matrix (Fin 2) (Fin 2) ℤ) x=x:=by
 cases x <;> simp [act]
def intAt (p:ℕ) (z:ℚ):Prop:=¬ p ∣ z.den
def res (p:ℕ) (z:ℚ):ZMod p:=(z.num:ZMod p)*(z.den:ZMod p)⁻¹
section Padic
variable {p:ℕ} [hp:Fact p.Prime]
omit hp in
lemma zC (z:ℚ):intAt p z ↔ ¬ (p:ℤ) ∣ (z.den:ℤ):=by
 simp [intAt,Int.natCast_dvd_natCast]
omit hp in
lemma z1g {a b:ℤ} (hb:¬ (p:ℤ) ∣ b):intAt p ((a:ℚ)/(b:ℚ)):=by
 intro hd
 have hb0:b ≠ 0:=fun h=>hb (h ▸ dvd_zero _)
 have hden_dvd:(((a:ℚ)/(b:ℚ)).den:ℤ) ∣ b:=by
  have h:=Rat.den_dvd a b
  have heq:(a:ℚ)/(b:ℚ)=Rat.divInt a b:=by rw [Rat.divInt_eq_div]
  rw [heq];exact h
 exact hb ((Int.natCast_dvd_natCast.mpr hd).trans hden_dvd)
lemma z2U {a b:ℤ} (hb:¬ (p:ℤ) ∣ b) :
 res p ((a:ℚ)/(b:ℚ))=(a:ZMod p)*(b:ZMod p)⁻¹:=by
 have hb0:b ≠ 0:=fun h=>hb (h ▸ dvd_zero _)
 have hbz:(b:ZMod p) ≠ 0:=by rwa [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
 set z:ℚ:=(a:ℚ)/(b:ℚ)
 have hz_int:intAt p z:=z1g hb
 have hdz:(z.den:ZMod p) ≠ 0:=by
  rw [ne_eq,ZMod.natCast_eq_zero_iff];exact hz_int
 have hmul:(z.num:ℚ)*(b:ℚ)=(a:ℚ)*(z.den:ℚ):=by
  have hzd:(z.den:ℚ) ≠ 0:=by exact_mod_cast z.den_pos.ne'
  have hbq:(b:ℚ) ≠ 0:=by exact_mod_cast hb0
  have hnd:=z.num_div_den
  change z.num/z.den=(a:ℚ)/(b:ℚ) at hnd
  have:=(div_eq_div_iff hzd hbq).mp hnd
  linarith
 have hmuli:z.num*b=a*z.den:=by exact_mod_cast hmul
 have hmod:(z.num:ZMod p)*(b:ZMod p)=(a:ZMod p)*(z.den:ZMod p):=by
  have:=congr_arg (Int.cast:ℤ → ZMod p) hmuli
  simpa [Int.cast_mul,Int.cast_natCast] using this
 simp only[res]
 field_simp [hdz,hbz]
 simpa [mul_comm] using hmod
lemma z0r:intAt p 0:=by
 simp [intAt,hp.out.ne_one]
lemma zn:intAt p 1:=by
 simp [intAt,hp.out.ne_one]
lemma zf (a:ℤ):intAt p (a:ℚ):=by
 have:=z1g (p:=p) (a:=a) (b:=1) (by
  rw [show ((1:ℤ))=((1:ℕ):ℤ) by rfl,Int.natCast_dvd_natCast]
  exact hp.out.not_dvd_one)
 simpa using this
lemma z2 (n:ℕ):intAt p (n:ℚ):=by
 simpa using zf (p:=p) (n:ℤ)
@[simp] lemma res_intCast (a:ℤ):res p (a:ℚ)=(a:ZMod p):=by
 have h:=z2U (p:=p) (a:=a) (b:=1) (by
  rw [show ((1:ℤ))=((1:ℕ):ℤ) by rfl,Int.natCast_dvd_natCast]
  exact hp.out.not_dvd_one)
 simpa using h
@[simp] lemma res_natCast (n:ℕ):res p (n:ℚ)=(n:ZMod p):=by
 simpa using res_intCast (p:=p) (n:ℤ)
@[simp] lemma res_zero:res p 0=0:=by simpa using res_intCast (p:=p) 0
@[simp] lemma res_one:res p 1=1:=by simpa using res_intCast (p:=p) 1
omit hp in
lemma z18 {z:ℚ} (hz:intAt p z):intAt p (-z):=by
 simpa [intAt] using hz
private lemma z0c (z:ℚ):z*(z.den:ℚ)=(z.num:ℚ):=by
 have h:(z.den:ℚ) ≠ 0:=by exact_mod_cast z.den_pos.ne'
 rw [← eq_div_iff h];exact z.num_div_den.symm
lemma zL {z w:ℚ} (hz:intAt p z) (hw:intAt p w):intAt p (z+w):=by
 have hzd:¬ (p:ℤ) ∣ (z.den:ℤ):=by rwa [← zC]
 have hwd:¬ (p:ℤ) ∣ (w.den:ℤ):=by rwa [← zC]
 have hprod:¬ (p:ℤ) ∣ ((z.den:ℤ)*(w.den:ℤ)):=fun h =>
  (Int.Prime.dvd_mul' hp.out h).elim hzd hwd
 have heq:z+w=((z.num*w.den+w.num*z.den:ℤ):ℚ)/(((z.den:ℤ)*w.den:ℤ):ℚ):=by
  have hz0:(z.den:ℚ) ≠ 0:=by exact_mod_cast z.den_pos.ne'
  have hw0:(w.den:ℚ) ≠ 0:=by exact_mod_cast w.den_pos.ne'
  push_cast;field_simp [hz0,hw0]
  linear_combination (w.den:ℚ)*z0c z+(z.den:ℚ)*z0c w
 rw [heq];exact z1g hprod
lemma z03 {z w:ℚ} (hz:intAt p z) (hw:intAt p w):intAt p (z - w):=by
 rw [sub_eq_add_neg];exact zL hz (z18 hw)
lemma zr {z w:ℚ} (hz:intAt p z) (hw:intAt p w):intAt p (z*w):=by
 have hzd:¬ (p:ℤ) ∣ (z.den:ℤ):=by rwa [← zC]
 have hwd:¬ (p:ℤ) ∣ (w.den:ℤ):=by rwa [← zC]
 have hprod:¬ (p:ℤ) ∣ ((z.den:ℤ)*(w.den:ℤ)):=fun h =>
  (Int.Prime.dvd_mul' hp.out h).elim hzd hwd
 have heq:z*w=((z.num*w.num:ℤ):ℚ)/(((z.den:ℤ)*w.den:ℤ):ℚ):=by
  have hz0:(z.den:ℚ) ≠ 0:=by exact_mod_cast z.den_pos.ne'
  have hw0:(w.den:ℚ) ≠ 0:=by exact_mod_cast w.den_pos.ne'
  push_cast;field_simp [hz0,hw0]
  rw [show z*w*(z.den:ℚ)*(w.den:ℚ)=(z*z.den)*(w*w.den) by ring,
   z0c z,z0c w]
 rw [heq];exact z1g hprod
lemma zF {z:ℚ} (hz:intAt p z):∀ k:ℕ,intAt p (z^k)
 | 0=>by simpa using zn (p:=p)
 | k+1=>by rw [pow_succ];exact zr (zF hz k) hz
lemma z17 {z w:ℚ} (hz:intAt p z) (hw:intAt p w) (hrw:res p w ≠ 0) :
 intAt p (z/w):=by
 have hwn:¬ (p:ℤ) ∣ w.num:=by
  intro hd
  apply hrw
  simp only[res,(ZMod.intCast_zmod_eq_zero_iff_dvd w.num p).mpr hd,zero_mul]
 have hzd:¬ (p:ℤ) ∣ (z.den:ℤ):=by rwa [← zC]
 have hprod:¬ (p:ℤ) ∣ ((z.den:ℤ)*w.num):=fun h =>
  (Int.Prime.dvd_mul' hp.out h).elim hzd hwn
 have hw0:w ≠ 0:=by
  intro h;rw [h,res_zero] at hrw;exact hrw rfl
 have hwn0:(w.num:ℚ) ≠ 0:=by
  intro h;apply hw0;rw [← w.num_div_den,h,zero_div]
 have hwd0:(w.den:ℚ) ≠ 0:=by exact_mod_cast w.den_pos.ne'
 have hzd0:(z.den:ℚ) ≠ 0:=by exact_mod_cast z.den_pos.ne'
 have heq:z/w=((z.num*w.den:ℤ):ℚ)/(((z.den:ℤ)*w.num:ℤ):ℚ):=by
  push_cast;field_simp [hzd0,hwn0,hw0]
  linear_combination (w.num:ℚ)*z0c z - (z.num:ℚ)*z0c w
 rw [heq];exact z1g hprod
lemma z38 {z:ℚ}:res p (-z) = -res p z:=by
 simp [res]
lemma z0g {z w:ℚ} (hz:intAt p z) (hw:intAt p w) :
 res p (z+w)=res p z+res p w:=by
 have hzd:¬ (p:ℤ) ∣ (z.den:ℤ):=by rwa [← zC]
 have hwd:¬ (p:ℤ) ∣ (w.den:ℤ):=by rwa [← zC]
 have hdz:(z.den:ZMod p) ≠ 0:=by rw [ne_eq,ZMod.natCast_eq_zero_iff];exact hz
 have hdw:(w.den:ZMod p) ≠ 0:=by rw [ne_eq,ZMod.natCast_eq_zero_iff];exact hw
 have hprod:¬ (p:ℤ) ∣ ((z.den:ℤ)*(w.den:ℤ)):=fun h =>
  (Int.Prime.dvd_mul' hp.out h).elim hzd hwd
 have heq:z+w=((z.num*w.den+w.num*z.den:ℤ):ℚ)/(((z.den:ℤ)*w.den:ℤ):ℚ):=by
  have hz0:(z.den:ℚ) ≠ 0:=by exact_mod_cast z.den_pos.ne'
  have hw0:(w.den:ℚ) ≠ 0:=by exact_mod_cast w.den_pos.ne'
  push_cast;field_simp [hz0,hw0]
  linear_combination (w.den:ℚ)*z0c z+(z.den:ℚ)*z0c w
 rw [heq,z2U hprod]
 simp only[res,Int.cast_add,Int.cast_mul,Int.cast_natCast]
 field_simp [hdz,hdw]
lemma z0D {z w:ℚ} (hz:intAt p z) (hw:intAt p w) :
 res p (z - w)=res p z - res p w:=by
 rw [sub_eq_add_neg,z0g hz (z18 hw),z38,sub_eq_add_neg]
lemma z0j {z w:ℚ} (hz:intAt p z) (hw:intAt p w) :
 res p (z*w)=res p z*res p w:=by
 have hzd:¬ (p:ℤ) ∣ (z.den:ℤ):=by rwa [← zC]
 have hwd:¬ (p:ℤ) ∣ (w.den:ℤ):=by rwa [← zC]
 have hprod:¬ (p:ℤ) ∣ ((z.den:ℤ)*(w.den:ℤ)):=fun h =>
  (Int.Prime.dvd_mul' hp.out h).elim hzd hwd
 have heq:z*w=((z.num*w.num:ℤ):ℚ)/(((z.den:ℤ)*w.den:ℤ):ℚ):=by
  have hz0:(z.den:ℚ) ≠ 0:=by exact_mod_cast z.den_pos.ne'
  have hw0:(w.den:ℚ) ≠ 0:=by exact_mod_cast w.den_pos.ne'
  push_cast;field_simp [hz0,hw0]
  rw [show z*w*(z.den:ℚ)*(w.den:ℚ)=(z*z.den)*(w*w.den) by ring,
   z0c z,z0c w]
 rw [heq,z2U hprod]
 simp only[res,Int.cast_mul,Int.cast_natCast,mul_inv];ring
lemma res_pow {z:ℚ} (hz:intAt p z):∀ k:ℕ,res p (z^k)=(res p z)^k
 | 0=>by simp
 | k+1=>by rw [pow_succ,z0j (zF hz k) hz,res_pow hz k,pow_succ]
lemma z1X {z w:ℚ} (hz:intAt p z) (hw:intAt p w) (hrw:res p w ≠ 0) :
 res p (z/w)=res p z*(res p w)⁻¹:=by
 have hwn:¬ (p:ℤ) ∣ w.num:=fun hd=>hrw (by
  simp only[res,(ZMod.intCast_zmod_eq_zero_iff_dvd w.num p).mpr hd,zero_mul])
 have hzd:¬ (p:ℤ) ∣ (z.den:ℤ):=by rwa [← zC]
 have hdz:(z.den:ZMod p) ≠ 0:=by rw [ne_eq,ZMod.natCast_eq_zero_iff];exact hz
 have hdw:(w.den:ZMod p) ≠ 0:=by rw [ne_eq,ZMod.natCast_eq_zero_iff];exact hw
 have hnw:(w.num:ZMod p) ≠ 0:=by rwa [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
 have hprod:¬ (p:ℤ) ∣ ((z.den:ℤ)*w.num):=fun h =>
  (Int.Prime.dvd_mul' hp.out h).elim hzd hwn
 have hw0:w ≠ 0:=fun h=>hrw (by rw [h,res_zero])
 have hwn0:(w.num:ℚ) ≠ 0:=fun h=>hw0 (by rw [← w.num_div_den,h,zero_div])
 have hwd0:(w.den:ℚ) ≠ 0:=by exact_mod_cast w.den_pos.ne'
 have hzd0:(z.den:ℚ) ≠ 0:=by exact_mod_cast z.den_pos.ne'
 have heq:z/w=((z.num*w.den:ℤ):ℚ)/(((z.den:ℤ)*w.num:ℤ):ℚ):=by
  push_cast;field_simp [hzd0,hwn0,hw0]
  linear_combination (w.num:ℚ)*z0c z - (z.num:ℚ)*z0c w
 rw [heq,z2U hprod]
 simp only[res,Int.cast_mul,Int.cast_natCast]
 field_simp [hdz,hdw,hnw]
lemma z2C {z:ℚ} (hz:intAt p z):res p z=0 ↔ (p:ℤ) ∣ z.num:=by
 have hdz:(z.den:ZMod p) ≠ 0:=by rw [ne_eq,ZMod.natCast_eq_zero_iff];exact hz
 simp only[res,mul_eq_zero,inv_eq_zero,hdz,or_false,ZMod.intCast_zmod_eq_zero_iff_dvd]
lemma z2S {z:ℚ} (hz:intAt p z) (h:(p:ℤ) ∣ z.num) :
 ∃ u:ℚ,intAt p u ∧ z=(p:ℚ)*u:=by
 rcases h with ⟨k,hk⟩
 refine ⟨(k:ℚ)/(z.den:ℚ),z1g (by rwa [← zC]),?_⟩
 have hz0:(z.den:ℚ) ≠ 0:=by exact_mod_cast z.den_pos.ne'
 have hkq:(z.num:ℚ)=(p:ℚ)*(k:ℚ):=by exact_mod_cast hk
 field_simp [hz0];linear_combination z0c z+hkq
def dvdPow (p k:ℕ) (z:ℚ):Prop:=
 ∃ u:ℚ,intAt p u ∧ z=(p:ℚ)^k*u
lemma dvdPow_zero {z:ℚ}:dvdPow p 0 z ↔ intAt p z:=by
 simp [dvdPow]
lemma zW {k:ℕ} {z:ℚ} (h:dvdPow p k z):intAt p z:=by
 rcases h with ⟨u,hu,rfl⟩
 exact zr (zF (z2 p) k) hu
lemma dvdPow_mono {j k:ℕ} (hjk:j ≤ k) {z:ℚ} (h:dvdPow p k z):dvdPow p j z:=by
 rcases h with ⟨u,hu,rfl⟩
 refine ⟨(p:ℚ)^(k - j)*u,zr (zF (z2 p) _) hu,?_⟩
 rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hjk]
lemma zv (k:ℕ):dvdPow p k ((p:ℚ)^k):=
 ⟨1,zn,by ring⟩
lemma z3 {j k:ℕ} (hjk:k ≤ j):dvdPow p k ((p:ℚ)^j):=
 dvdPow_mono hjk (zv j)
lemma z0z {k:ℕ} {z:ℚ} (h:dvdPow p k z):dvdPow p k (-z):=by
 rcases h with ⟨u,hu,rfl⟩
 exact ⟨-u,z18 hu,by ring⟩
lemma zh {k:ℕ} {z w:ℚ} (hz:dvdPow p k z) (hw:dvdPow p k w) :
 dvdPow p k (z+w):=by
 rcases hz with ⟨u,hu,rfl⟩;rcases hw with ⟨v,hv,rfl⟩
 exact ⟨u+v,zL hu hv,by ring⟩
lemma zE {k:ℕ} {z w:ℚ} (hz:dvdPow p k z) (hw:dvdPow p k w) :
 dvdPow p k (z - w):=by
 rw [sub_eq_add_neg];exact zh hz (z0z hw)
lemma zj {k:ℕ} {z w:ℚ} (hz:dvdPow p k z) (hw:intAt p w) :
 dvdPow p k (z*w):=by
 rcases hz with ⟨u,hu,rfl⟩
 exact ⟨u*w,zr hu hw,by ring⟩
lemma z08 {j k:ℕ} {z w:ℚ} (hz:dvdPow p j z) (hw:dvdPow p k w) :
 dvdPow p (j+k) (z*w):=by
 rcases hz with ⟨u,hu,rfl⟩;rcases hw with ⟨v,hv,rfl⟩
 exact ⟨u*v,zr hu hv,by rw [pow_add];ring⟩
lemma zI {k:ℕ} {z w:ℚ} (hz:dvdPow p k z) (hw:intAt p w) (hrw:res p w ≠ 0) :
 dvdPow p k (z/w):=by
 rcases hz with ⟨u,hu,rfl⟩
 exact ⟨u/w,z17 hu hw hrw,by ring⟩
lemma zi {k:ℕ} (hk:1 ≤ k) {z:ℚ} (hz:dvdPow p k z):res p z=0:=by
 rcases dvdPow_mono hk hz with ⟨u,hu,rfl⟩
 rw [pow_one,z0j (z2 p) hu,res_natCast,ZMod.natCast_self,zero_mul]
lemma z1o {z:ℚ} (hz:intAt p z) (hr:res p z=0):dvdPow p 1 z:=by
 obtain ⟨u,hu,heq⟩:=z2S hz ((z2C hz).mp hr)
 exact ⟨u,hu,by simpa using heq⟩
lemma z3j {j k:ℕ} {z:ℚ} (h:dvdPow p (j+k) ((p:ℚ)^j*z)) :
 dvdPow p k z:=by
 rcases h with ⟨u,hu,heq⟩
 have hp0:(p:ℚ)^j ≠ 0:=pow_ne_zero j (by exact_mod_cast hp.out.ne_zero)
 refine ⟨u,hu,?_⟩
 apply mul_left_cancel₀ hp0
 rw [heq,pow_add];ring
def zw (p k:ℕ) (r:ZMod p) (z:ℚ):Prop:=
 ∃ u:ℚ,intAt p u ∧ res p u=r ∧ r ≠ 0 ∧ z=(p:ℚ)^k*u
lemma z3E {k:ℕ} {r:ZMod p} {z:ℚ} (h:zw p k r z):z ≠ 0:=by
 rcases h with ⟨u,_,hr,hr0,rfl⟩
 apply mul_ne_zero (pow_ne_zero k (by exact_mod_cast hp.out.ne_zero))
 intro hu0;rw [hu0,res_zero] at hr;exact hr0 hr.symm
lemma z1P {k:ℕ} {r:ZMod p} {z:ℚ} (h:zw p k r z):dvdPow p k z:=by
 rcases h with ⟨u,hu,_,_,rfl⟩;exact ⟨u,hu,rfl⟩
lemma zb {k:ℕ} {r:ZMod p} {z:ℚ} (h:zw p k r z):intAt p z:=
 zW (z1P h)
lemma z8 {k:ℕ} (hk:1 ≤ k) {r:ZMod p} {z:ℚ} (h:zw p k r z) :
 res p z=0:=zi hk (z1P h)
lemma zc {r:ZMod p} {z:ℚ} (h:zw p 0 r z):res p z=r:=by
 rcases h with ⟨u,_,hr,_,rfl⟩;simpa using hr
lemma zZ {k:ℕ} {r:ZMod p} {z w:ℚ}
 (hz:zw p k r z) (hw:dvdPow p (k+1) w):zw p k r (z+w):=by
 rcases hz with ⟨u,hu,hr,hr0,rfl⟩
 rcases hw with ⟨v,hv,rfl⟩
 refine ⟨u+(p:ℚ)*v,zL hu (zr (z2 p) hv),?_,hr0,by
  rw [pow_succ];ring⟩
 rw [z0g hu (zr (z2 p) hv),z0j (z2 p) hv,
  res_natCast,ZMod.natCast_self,zero_mul,add_zero,hr]
lemma z3a {k:ℕ} {r:ZMod p} {z w:ℚ}
 (hz:zw p k r z) (hw:dvdPow p (k+1) w):zw p k r (z - w):=by
 rw [sub_eq_add_neg];exact zZ hz (z0z hw)
lemma z2L {k1 k2:ℕ} {r1 r2:ZMod p} {z:ℚ}
 (h1:zw p k1 r1 z) (h2:zw p k2 r2 z):k1=k2 ∧ r1=r2:=by
 rcases h1 with ⟨u1,hu1,hr1,hr10,heq1⟩
 rcases h2 with ⟨u2,hu2,hr2,hr20,heq2⟩
 have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
 rcases lt_trichotomy k1 k2 with hlt | rfl | hgt
 · exfalso
   have hmul:(p:ℚ)^k1*u1=(p:ℚ)^k1*((p:ℚ)^(k2 - k1)*u2):=by
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hlt.le,← heq2,heq1]
   have heq:=mul_left_cancel₀ (pow_ne_zero k1 hp0) hmul
   have hd:dvdPow p 1 u1:=dvdPow_mono (Nat.sub_pos_of_lt hlt) ⟨u2,hu2,heq⟩
   have:=zi le_rfl hd
   rw [hr1] at this;exact hr10 this
 · refine ⟨rfl,?_⟩
   have heq:=mul_left_cancel₀ (pow_ne_zero k1 hp0) (heq1.symm.trans heq2)
   rw [← hr1,← hr2,heq]
 · exfalso
   have hmul:(p:ℚ)^k2*u2=(p:ℚ)^k2*((p:ℚ)^(k1 - k2)*u1):=by
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hgt.le,← heq1,heq2]
   have heq:=mul_left_cancel₀ (pow_ne_zero k2 hp0) hmul
   have hd:dvdPow p 1 u2:=dvdPow_mono (Nat.sub_pos_of_lt hgt) ⟨u1,hu1,heq⟩
   have:=zi le_rfl hd
   rw [hr2] at this;exact hr20 this
lemma z2o {k:ℕ} {r:ZMod p} {z w:ℚ}
 (hz:zw p k r z) (hw:intAt p w) (hrw:res p w ≠ 0) :
 zw p k (r*res p w) (z*w):=by
 rcases hz with ⟨u,hu,hr,hr0,rfl⟩
 exact ⟨u*w,zr hu hw,by rw [z0j hu hw,hr],mul_ne_zero hr0 hrw,by ring⟩
lemma zA {k:ℕ} {r:ZMod p} {z w:ℚ}
 (hz:zw p k r z) (hw:intAt p w) (hrw:res p w ≠ 0) :
 zw p k (r*(res p w)⁻¹) (z/w):=by
 rcases hz with ⟨u,hu,hr,hr0,rfl⟩
 refine ⟨u/w,z17 hu hw hrw,by rw [z1X hu hw hrw,hr],
  mul_ne_zero hr0 (inv_ne_zero hrw),by ring⟩
lemma z2A {k:ℕ} {r:ZMod p} {z:ℚ} (hz:zw p k r z) :
 zw p k (-r) (-z):=by
 rcases hz with ⟨u,hu,hr,hr0,rfl⟩
 exact ⟨-u,z18 hu,by rw [z38,hr],neg_ne_zero.mpr hr0,by ring⟩
lemma zq {k:ℕ} {e:ℤ} (he:(e:ZMod p) ≠ 0) :
 zw p k (e:ZMod p) ((p:ℚ)^k*(e:ℚ)):=
 ⟨(e:ℚ),zf e,res_intCast e,he,rfl⟩
lemma z0E {j k:ℕ} {r:ZMod p} {z:ℚ}
 (hz:zw p (j+k) r z):zw p k r (z/(p:ℚ)^j):=by
 rcases hz with ⟨u,hu,hr,hr0,rfl⟩
 have hp0:(p:ℚ)^j ≠ 0:=pow_ne_zero j (by exact_mod_cast hp.out.ne_zero)
 exact ⟨u,hu,hr,hr0,by rw [pow_add];field_simp [hp0]⟩
lemma z3C {j k:ℕ} {r:ZMod p} {z:ℚ}
 (hz:zw p k r z):zw p (j+k) r ((p:ℚ)^j*z):=by
 rcases hz with ⟨u,hu,hr,hr0,rfl⟩
 exact ⟨u,hu,hr,hr0,by rw [pow_add];ring⟩
def isV (p:ℕ):P1 → Prop
 | .inf=>False
 | .pt z=>intAt p z
def isE (p:ℕ) (x:P1):Prop:=¬ isV p x
def Cmat (s:ℤ):Mat4:=(1,s,0,1)
def Cinv (s:ℤ):Mat4:=(1,-s,0,1)
def Dmat (p:ℕ) (e:ℤ):Mat4:=(1,-e,0,(p:ℤ))
def Mmat (p:ℕ) (a c:ℤ):Mat4:=(a,0,c*(p:ℤ),1)
def genMat (p:ℕ) (src dst e a c:ℤ):Mat4:=
 mul4 (Cmat dst) (mul4 (Mmat p a c) (mul4 (Dmat p e) (Cinv src)))
lemma z3o (src dst e a c:ℤ) :
 det4 (genMat p src dst e a c)=a*(p:ℤ):=by
 simp [genMat,mul4,Cmat,Cinv,Dmat,Mmat,det4];ring
lemma z06 (src dst e:ℤ) {a:ℤ} (ha:a=1 ∨ a = -1) (c:ℤ) :
 (toMat (genMat p src dst e a c)).det ≠ 0:=by
 rw [z21,z3o]
 have hp0:(p:ℤ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
 rcases ha with rfl | rfl <;> omega
lemma z2Q (s:ℤ) (x:P1) :
 act (toMat (Cmat s)) x=match x with | .inf=>.inf | .pt z=>.pt (z+s):=by
 cases x <;> simp [act,toMat,Cmat]
lemma z2w (s:ℤ) (x:P1) :
 act (toMat (Cinv s)) x=match x with | .inf=>.inf | .pt z=>.pt (z - s):=by
 cases x <;> simp [act,toMat,Cinv,sub_eq_add_neg]
lemma z14 (s:ℤ) {x:P1} (hx:isE p x) :
 isE p (act (toMat (Cmat s)) x):=by
 cases x with
 | inf=>simp [z2Q,isE,isV]
 | pt z =>
  simp only[z2Q,isE,isV] at hx ⊢
  intro h
  have:=z03 h (zf (p:=p) s)
  simp only[add_sub_cancel_right] at this
  exact hx this
lemma z1K (s:ℤ) {x:P1} (hx:isE p x) :
 isE p (act (toMat (Cinv s)) x):=by
 cases x with
 | inf=>simp [z2w,isE,isV]
 | pt z =>
  simp only[z2w,isE,isV] at hx ⊢
  intro h
  have:=zL h (zf (p:=p) s)
  simp only[sub_add_cancel] at this
  exact hx this
def dStep (p:ℕ) (e:ℤ) (z:ℚ):ℚ:=(z - (e:ℚ))/(p:ℚ)
def mStep (p:ℕ) (a c:ℤ) (z:ℚ):ℚ:=((a:ℚ)*z)/((c:ℚ)*(p:ℚ)*z+1)
lemma z2u (e:ℤ) (x:P1) :
 act (toMat (Dmat p e)) x=match x with | .inf=>.inf | .pt z=>.pt (dStep p e z):=by
 have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
 cases x with
 | inf=>simp [act,toMat,Dmat,hp0]
 | pt z =>
  simp only[act,toMat,Dmat,dStep,Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_zero,
   Matrix.cons_val_one,Matrix.head_cons,Int.cast_one,Int.cast_zero,Int.cast_neg,
   Int.cast_natCast,zero_mul,zero_add,hp0,↓reduceIte,one_mul,sub_eq_add_neg]
lemma z1N (e:ℤ) {x:P1} (hx:isE p x) :
 isE p (act (toMat (Dmat p e)) x):=by
 cases x with
 | inf=>simp [z2u,isE,isV]
 | pt z =>
  simp only[z2u,isE,isV,dStep] at hx ⊢
  intro hd
  have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
  have hmul:intAt p (z - (e:ℚ)):=by
   have:=zr (z2 (p:=p) p) hd
   have heq:(p:ℚ)*((z - (e:ℚ))/(p:ℚ))=z - (e:ℚ):=by field_simp [hp0]
   rwa [heq] at this
  have hpd:p ∣ z.den:=by simpa [intAt] using hx
  have hpn:¬ p ∣ z.num.natAbs:=fun h =>
   hp.out.not_dvd_one (by simpa [z.reduced] using Nat.dvd_gcd h hpd)
  have hpn':¬ (p:ℤ) ∣ z.num:=by
   intro h;apply hpn;exact Int.natCast_dvd_natCast.mp (by simpa [Int.natAbs_dvd_natAbs] using h)
  set w:ℚ:=(z - (e:ℚ))/(p:ℚ)
  have hwd:(w.den:ℚ) ≠ 0:=by exact_mod_cast w.den_pos.ne'
  have hzd:(z.den:ℚ) ≠ 0:=by exact_mod_cast z.den_pos.ne'
  have heq:w.num*(p:ℤ)*z.den=(z.num - e*z.den)*w.den:=by
   have hq:(w.num:ℚ)*((p:ℚ)*z.den)=(z.num - (e:ℚ)*z.den)*w.den:=by
    have hw:=w.num_div_den
    have hz:=z.num_div_den
    change w.num/w.den=(z - e)/p at hw
    rw [← hz] at hw
    have:w.num/w.den=(z.num - (e:ℚ)*z.den)/((p:ℚ)*z.den):=by
     rw [hw];field_simp [hzd,hp0]
    exact (div_eq_div_iff hwd (mul_ne_zero hp0 hzd)).mp this
   exact_mod_cast (by linarith:(w.num:ℚ)*(p:ℚ)*z.den=(z.num - (e:ℚ)*z.den)*w.den)
  have hdiv:(p:ℤ) ∣ (z.num - e*z.den)*w.den:=⟨w.num*z.den,by linarith⟩
  rcases Int.Prime.dvd_mul' hp.out hdiv with h1 | h2
  · have:(p:ℤ) ∣ z.num:=by
     have hd2:(p:ℤ) ∣ e*z.den:=dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpd) e
     have:=dvd_add h1 hd2
     simpa using this
    exact hpn' this
  · exact hd (Int.natCast_dvd_natCast.mp h2)
lemma z1f (e:ℤ) {z:ℚ} (hz:intAt p z) :
 intAt p (dStep p e z) ↔ res p z=(e:ZMod p):=by
 constructor
 · intro hd
   have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
   have heq:z - (e:ℚ)=(p:ℚ)*dStep p e z:=by simp only[dStep];field_simp [hp0]
   have hsub:dvdPow p 1 (z - (e:ℚ)):=⟨dStep p e z,hd,by simpa using heq⟩
   have hr:=zi le_rfl hsub
   rw [z0D hz (zf e),res_intCast,sub_eq_zero] at hr
   exact hr
 · intro hr
   have hsub:dvdPow p 1 (z - (e:ℚ)):=
    z1o (z03 hz (zf e))
     (by rw [z0D hz (zf e),res_intCast,hr,sub_self])
   rcases hsub with ⟨u,hu,heq⟩
   have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
   have:dStep p e z=u:=by simp only[dStep,heq,pow_one];field_simp [hp0]
   rwa [this]
lemma z15 {a:ℤ} (ha:a=1 ∨ a = -1) (c:ℤ) {x:P1} (hx:isE p x) :
 isE p (act (toMat (Mmat p a c)) x):=by
 cases x with
 | inf =>
  simp only[act,toMat,Mmat,Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_zero,
   Matrix.cons_val_one,Matrix.head_cons,Int.cast_mul,Int.cast_natCast,isE,isV]
  by_cases hc0:c=0
  · simp [hc0]
  · have hcp:c*(p:ℤ) ≠ 0:=mul_ne_zero hc0 (by exact_mod_cast hp.out.ne_zero)
    simp only[hcp,↓reduceIte]
    intro hd
    set w:ℚ:=(a:ℚ)/((c:ℚ)*(p:ℚ))
    have hwd:(w.den:ℚ) ≠ 0:=by exact_mod_cast w.den_pos.ne'
    have hcpq:(c:ℚ)*(p:ℚ) ≠ 0:=by exact_mod_cast hcp
    have heq:w.num*(c*(p:ℤ))=a*w.den:=by
     have hw:=w.num_div_den
     change w.num/w.den=(a:ℚ)/((c:ℚ)*(p:ℚ)) at hw
     exact_mod_cast (div_eq_div_iff hwd hcpq).mp hw
    have hdiv:(p:ℤ) ∣ a*w.den:=⟨w.num*c,by linarith⟩
    rcases Int.Prime.dvd_mul' hp.out hdiv with h1 | h2
    · rcases ha with rfl | rfl <;>
       exact hp.out.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using Int.dvd_natAbs.mpr h1))
    · exact hd (Int.natCast_dvd_natCast.mp h2)
 | pt z =>
  simp only[act,toMat,Mmat,Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_zero,
   Matrix.cons_val_one,Matrix.head_cons,Int.cast_mul,Int.cast_natCast,Int.cast_zero,
   Int.cast_one,add_zero,isE,isV] at hx ⊢
  split_ifs with h0
  · simp
  · intro hd
    have hpd:p ∣ z.den:=by simpa [intAt] using hx
    have hpn':¬ (p:ℤ) ∣ z.num:=fun h =>
     hp.out.not_dvd_one (by
      have hna:p ∣ z.num.natAbs:=Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)
      simpa [z.reduced] using Nat.dvd_gcd hna hpd)
    set w:ℚ:=(a:ℚ)*z/((c:ℚ)*(p:ℚ)*z+1)
    have hwd:(w.den:ℚ) ≠ 0:=by exact_mod_cast w.den_pos.ne'
    have hzd:(z.den:ℚ) ≠ 0:=by exact_mod_cast z.den_pos.ne'
    have hd0:(c:ℚ)*(p:ℚ)*z.num+z.den ≠ 0:=by
     intro hz;apply h0;rw [← z.num_div_den];field_simp [hzd];linarith
    have heq:w.num*(c*(p:ℤ)*z.num+z.den)=a*z.num*w.den:=by
     have hw:=w.num_div_den
     change w.num/w.den=(a:ℚ)*z/((c:ℚ)*(p:ℚ)*z+1) at hw
     rw [← z.num_div_den] at hw
     have:w.num/w.den=((a:ℚ)*z.num)/((c:ℚ)*(p:ℚ)*z.num+z.den):=by
      rw [hw];field_simp [hzd]
     exact_mod_cast (div_eq_div_iff hwd hd0).mp this
    have hpden:(p:ℤ) ∣ c*(p:ℤ)*z.num+z.den:=
     dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (Int.natCast_dvd_natCast.mpr hpd)
    have hdiv:(p:ℤ) ∣ a*z.num*w.den:=dvd_trans hpden ⟨w.num,by linarith⟩
    rcases Int.Prime.dvd_mul' hp.out hdiv with h1 | h2
    · rcases Int.Prime.dvd_mul' hp.out h1 with h1a | h1n
      · rcases ha with rfl | rfl <;>
         exact hp.out.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using Int.dvd_natAbs.mpr h1a))
      · exact hpn' h1n
    · exact hd (Int.natCast_dvd_natCast.mp h2)
lemma z1j (a c:ℤ) {z:ℚ} (hz:intAt p z):intAt p (mStep p a c z):=by
 apply z17 (zr (zf a) hz)
  (zL (zr (zr (zf c) (z2 p)) hz) zn)
 rw [z0g (zr (zr (zf c) (z2 p)) hz) zn,
  z0j (zr (zf c) (z2 p)) hz,
  z0j (zf c) (z2 p),res_natCast,ZMod.natCast_self,
  mul_zero,zero_mul,zero_add,res_one]
 exact one_ne_zero
lemma z2z (a c:ℤ) {z:ℚ} (hz:intAt p z) :
 res p (mStep p a c z)=(a:ZMod p)*res p z:=by
 have hd:intAt p ((c:ℚ)*(p:ℚ)*z+1):=
  zL (zr (zr (zf c) (z2 p)) hz) zn
 have hdr:res p ((c:ℚ)*(p:ℚ)*z+1)=1:=by
  rw [z0g (zr (zr (zf c) (z2 p)) hz) zn,
   z0j (zr (zf c) (z2 p)) hz,
   z0j (zf c) (z2 p),res_natCast,ZMod.natCast_self,
   mul_zero,zero_mul,zero_add,res_one]
 rw [mStep,z1X (zr (zf a) hz) hd (by rw [hdr];exact one_ne_zero),
  z0j (zf a) hz,res_intCast,hdr,inv_one,mul_one]
lemma z29 {a c:ℤ} {k:ℕ} {r:ZMod p} {z:ℚ}
 (ha:(a:ZMod p) ≠ 0) (hz:zw p k r z) :
 zw p k ((a:ZMod p)*r) (mStep p a c z):=by
 have hzi:intAt p z:=zb hz
 have hd:intAt p ((c:ℚ)*(p:ℚ)*z+1):=
  zL (zr (zr (zf c) (z2 p)) hzi) zn
 have hdr:res p ((c:ℚ)*(p:ℚ)*z+1)=1:=by
  rw [z0g (zr (zr (zf c) (z2 p)) hzi) zn,
   z0j (zr (zf c) (z2 p)) hzi,
   z0j (zf c) (z2 p),res_natCast,ZMod.natCast_self,
   mul_zero,zero_mul,zero_add,res_one]
 rcases hz with ⟨u,hu,hr,hr0,rfl⟩
 refine ⟨(a:ℚ)*u/((c:ℚ)*(p:ℚ)*((p:ℚ)^k*u)+1),
  z17 (zr (zf a) hu) hd (by rw [hdr];exact one_ne_zero),
  ?_,mul_ne_zero ha hr0,by simp only[mStep];ring⟩
 rw [z1X (zr (zf a) hu) hd (by rw [hdr];exact one_ne_zero),
  z0j (zf a) hu,res_intCast,hr,hdr,inv_one,mul_one]
lemma z36 (a c:ℤ) {z:ℚ} (hz:intAt p z) :
 act (toMat (Mmat p a c)) (.pt z)=.pt (mStep p a c z):=by
 have hd0:(c:ℚ)*(p:ℚ)*z+1 ≠ 0:=by
  intro h
  have hd:intAt p ((c:ℚ)*(p:ℚ)*z+1):=
   zL (zr (zr (zf c) (z2 p)) hz) zn
  have hdr:res p ((c:ℚ)*(p:ℚ)*z+1)=1:=by
   rw [z0g (zr (zr (zf c) (z2 p)) hz) zn,
    z0j (zr (zf c) (z2 p)) hz,
    z0j (zf c) (z2 p),res_natCast,ZMod.natCast_self,
    mul_zero,zero_mul,zero_add,res_one]
  rw [h,res_zero] at hdr;exact zero_ne_one hdr
 simp [act,toMat,Mmat,mStep,hd0]
lemma z1i (src dst e:ℤ) {a:ℤ} (ha:a=1 ∨ a = -1) (c:ℤ) (x:P1) :
 act (toMat (genMat p src dst e a c)) x =
  act (toMat (Cmat dst)) (act (toMat (Mmat p a c))
   (act (toMat (Dmat p e)) (act (toMat (Cinv src)) x))):=by
 have hp0:(p:ℤ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
 have hdC:(toMat (Cinv src)).det ≠ 0:=by simp [z21,Cinv,det4]
 have hdD:(toMat (Dmat p e)).det ≠ 0:=by simp [z21,Dmat,det4,hp.out.ne_zero]
 have hdM:(toMat (Mmat p a c)).det ≠ 0:=by
  simp only[z21,Mmat,det4,mul_one,zero_mul,sub_zero]
  rcases ha with rfl | rfl <;> norm_num
 simp only[genMat,z3m]
 rw [z1T _ _ (by rw [Matrix.det_mul,Matrix.det_mul];exact mul_ne_zero hdM (mul_ne_zero hdD hdC)),
  z1T _ _ (by rw [Matrix.det_mul];exact mul_ne_zero hdD hdC),
  z1T _ _ hdC]
lemma z0X (src dst e:ℤ) {a:ℤ} (ha:a=1 ∨ a = -1) (c:ℤ)
 {x:P1} (hx:isE p x):isE p (act (toMat (genMat p src dst e a c)) x):=by
 rw [z1i src dst e ha c x]
 exact z14 dst (z15 ha c
  (z1N e (z1K src hx)))
lemma z22 (src dst e:ℤ) {a:ℤ} (ha:a=1 ∨ a = -1) (c:ℤ)
 {z:ℚ} (hz:intAt p z) (hres:res p (z - src)=(e:ZMod p)) :
 act (toMat (genMat p src dst e a c)) (.pt z) =
  .pt (mStep p a c (dStep p e (z - src))+dst):=by
 have hdV:intAt p (dStep p e (z - src)):=
  (z1f e (z03 hz (zf src))).mpr hres
 rw [z1i src dst e ha c,z2w,z2u,z36 a c hdV,z2Q]
lemma z1b (src dst e:ℤ) {a:ℤ} (ha:a=1 ∨ a = -1) (c:ℤ)
 {x:P1} (hv:isV p (act (toMat (genMat p src dst e a c)) x)) :
 ∃ z:ℚ,x=.pt z ∧ intAt p z ∧ res p (z - src)=(e:ZMod p) ∧
  act (toMat (genMat p src dst e a c)) x =
   .pt (mStep p a c (dStep p e (z - src))+dst):=by
 have hxV:isV p x:=by
  by_contra hE;exact z0X src dst e ha c hE hv
 cases x with
 | inf=>exact hxV.elim
 | pt z =>
  have hdV:intAt p (dStep p e (z - src)):=by
   by_contra hE
   have h1:isE p (act (toMat (Dmat p e)) (act (toMat (Cinv src)) (.pt z))):=by
    simpa [z2w,z2u,isE,isV] using hE
   rw [z1i src dst e ha c] at hv
   exact z14 dst (z15 ha c h1) hv
  have hr:=(z1f e (z03 hxV (zf src))).mp hdV
  exact ⟨z,rfl,hxV,hr,z22 src dst e ha c hxV hr⟩
def zCode (p n:ℕ):ℚ:=(p:ℚ)^n/(1 - (p:ℚ)^(n+1))
def XCode (p c d:ℕ):ℚ:=
 (p:ℚ)^c*(1 - (p:ℚ)^(d+1))/(1 - (p:ℚ)^(c+d+2))
lemma zQ {k:ℕ} (hk:1 ≤ k) :
 intAt p (1 - (p:ℚ)^k) ∧ res p (1 - (p:ℚ)^k)=1:=by
 have hi:intAt p (1 - (p:ℚ)^k):=
  z03 zn (zF (z2 p) k)
 refine ⟨hi,?_⟩
 rw [z0D zn (zF (z2 p) k),res_one,
  zi hk (zv k),sub_zero]
lemma z0s (n:ℕ):zw p n 1 (zCode p n):=by
 obtain ⟨hi,hr⟩:=zQ (p:=p) (k:=n+1) (Nat.succ_pos n)
 have h:=zA (zq (p:=p) (k:=n) (e:=1) (by simp))
  hi (by rw [hr];exact one_ne_zero)
 simpa [zCode,hr] using h
lemma z0k (n:ℕ):intAt p (zCode p n):=zb (z0s n)
lemma z05 (n:ℕ):res p (zCode p n)=if n=0 then 1 else 0:=by
 split_ifs with h
 · subst h;exact zc (z0s 0)
 · exact z8 (Nat.pos_of_ne_zero h) (z0s n)
lemma zCode_res_mem (n:ℕ):res p (zCode p n)=0 ∨ res p (zCode p n)=1:=by
 rw [z05];split_ifs <;> simp
lemma z3D {m n:ℕ} (h:zCode p m=zCode p n):m=n:=by
 have h1:=z0s (p:=p) m
 have h2:=z0s (p:=p) n
 rw [h] at h1
 exact (z2L h1 h2).1
lemma z2O (c d:ℕ):zw p c 1 (XCode p c d):=by
 obtain ⟨hi1,hr1⟩:=zQ (p:=p) (k:=d+1) (Nat.succ_pos d)
 obtain ⟨hi2,hr2⟩:=zQ (p:=p) (k:=c+d+2) (by omega)
 have hnum:=z2o (zq (p:=p) (k:=c) (e:=1) (by simp))
  hi1 (by rw [hr1];exact one_ne_zero)
 have h:=zA hnum hi2 (by rw [hr2];exact one_ne_zero)
 simpa [XCode,hr1,hr2] using h
lemma z20 (c d:ℕ):intAt p (XCode p c d):=zb (z2O c d)
lemma z24 (z:ℚ):dStep p 0 z=z/(p:ℚ):=by
 simp [dStep]
lemma zX (z:ℚ):∀ k:ℕ,(dStep p 0)^[k] z=z/(p:ℚ)^k
 | 0=>by simp
 | k+1=>by
  rw [Function.iterate_succ_apply',zX z k,z24,pow_succ]
  ring
lemma zd {k s:ℕ} {r:ZMod p} {z:ℚ}
 (hz:zw p k r z) (hs:s ≤ k) :
 zw p (k - s) r ((dStep p 0)^[s] z):=by
 rw [zX]
 have h:k=s+(k - s):=by omega
 rw [h] at hz
 exact z0E hz
lemma z1U {k:ℕ} {r:ZMod p} {z:ℚ} (e:ℤ) (he:(e:ZMod p) ≠ 0)
 (hz:zw p k r z) (s:ℕ) :
 (intAt p ((dStep p 0)^[s] z) ∧ res p ((dStep p 0)^[s] z)=(e:ZMod p) ∧
  (∀ j < s,intAt p ((dStep p 0)^[j] z) ∧ res p ((dStep p 0)^[j] z)=0)) ↔
 (s=k ∧ r=(e:ZMod p)):=by
 constructor
 · rintro ⟨hi,hr,hprev⟩
   have hsk:s ≤ k:=by
    by_contra hgt;push_neg at hgt
    have h0:=(hprev k hgt).2
    have hk:=zd hz le_rfl
    rw [Nat.sub_self] at hk
    rw [zc hk] at h0
    rcases hz with ⟨_,_,_,hr0,_⟩;exact hr0 h0
   have hs:=zd hz hsk
   by_cases hEq:s=k
   · subst hEq;rw [Nat.sub_self] at hs;rw [zc hs] at hr;exact ⟨rfl,hr⟩
   · exfalso
     have hpos:1 ≤ k - s:=by omega
     have h0:=z8 hpos hs
     rw [h0] at hr;exact he hr.symm
 · rintro ⟨rfl,rfl⟩
   refine ⟨zb (by simpa using zd hz le_rfl),
    zc (by simpa using zd hz le_rfl),fun j hj=>?_⟩
   have h:=zd hz hj.le
   exact ⟨zb h,z8 (by omega) h⟩
lemma z0G (a m:ℕ) (hm:1 ≤ m) :
 mStep p 1 (-1) (XCode p a (m*(a+1) - 1)) =
  ∑ j ∈ Finset.range m,(p:ℚ)^((j+1)*(a+1) - 1):=by
 set Q:=a+1
 have hQ:1 ≤ Q:=Nat.succ_pos a
 have hmQ:1 ≤ m*Q:=Nat.mul_pos hm hQ
 have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
 have hp1:(p:ℚ)^Q - 1 ≠ 0:=by
  have:(1:ℚ) < (p:ℚ)^Q:=one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by omega)
  linarith
 have hd1:1 - (p:ℚ)^(a+(m*Q - 1)+2) ≠ 0:=by
  have:(1:ℚ) < (p:ℚ)^(a+(m*Q - 1)+2):=
   one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by omega)
  linarith
 have hd2:1 - (p:ℚ)^(m*Q) ≠ 0:=by
  have:(1:ℚ) < (p:ℚ)^(m*Q):=one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by omega)
  linarith
 have hsum:∑ j ∈ Finset.range m,(p:ℚ)^((j+1)*Q - 1) =
  (p:ℚ)^a*((1 - (p:ℚ)^(m*Q))/(1 - (p:ℚ)^Q)):=by
  have hgeom:(∑ j ∈ Finset.range m,((p:ℚ)^Q)^j)*((p:ℚ)^Q - 1) =
   ((p:ℚ)^Q)^m - 1:=geom_sum_mul ((p:ℚ)^Q) m
  have hrew:∑ j ∈ Finset.range m,(p:ℚ)^((j+1)*Q - 1) =
   (p:ℚ)^a*∑ j ∈ Finset.range m,((p:ℚ)^Q)^j:=by
   rw [Finset.mul_sum];refine Finset.sum_congr rfl fun j _=>?_
   rw [← pow_mul,← pow_add];congr 1
   change (j+1)*(a+1) - 1=a+(a+1)*j;ring_nf;omega
  rw [hrew]
  have hmul:(∑ j ∈ Finset.range m,((p:ℚ)^Q)^j)*(1 - (p:ℚ)^Q) =
   1 - (p:ℚ)^(m*Q):=by
   have:((p:ℚ)^Q)^m=(p:ℚ)^(m*Q):=by rw [← pow_mul,mul_comm]
   linear_combination -hgeom+this
  have hq_ne:1 - (p:ℚ)^Q ≠ 0:=by
   have:(1:ℚ) < (p:ℚ)^Q:=one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by omega)
   linarith
  congr 1;rw [eq_div_iff hq_ne];exact hmul
 rw [hsum]
 have h1:m*Q - 1+1=m*Q:=Nat.sub_add_cancel hmQ
 have h2:a+(m*Q - 1)+2=(m+1)*Q:=by
  have:a+(m*Q - 1)+2=(a+1)+(m*Q - 1+1):=by omega
  rw [this,h1];change Q+m*Q=(m+1)*Q;ring
 simp only[mStep,XCode,Int.cast_one,Int.cast_neg,one_mul,neg_mul]
 rw [h1,h2]
 have hdenom_eq:1 - (p:ℚ)^((m+1)*Q) - (p:ℚ)*((p:ℚ)^a*(1 - (p:ℚ)^(m*Q))) =
  1 - (p:ℚ)^Q:=by
  have ha1:(p:ℚ)*(p:ℚ)^a=(p:ℚ)^Q:=by rw [← pow_succ']
  have hmq:(p:ℚ)^Q*(p:ℚ)^(m*Q)=(p:ℚ)^((m+1)*Q):=by
   rw [← pow_add];congr 1;ring
  linear_combination -hmq - ha1*(1 - (p:ℚ)^(m*Q))
 have hdenom_ne:1 - (p:ℚ)^((m+1)*Q) ≠ 0:=by rwa [h2] at hd1
 have hq1:1 - (p:ℚ)^Q ≠ 0:=by
  have:(1:ℚ) < (p:ℚ)^Q:=one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by omega)
  linarith
 have hcalc:(p:ℚ)^a*(1 - (p:ℚ)^(m*Q))/(1 - (p:ℚ)^((m+1)*Q)) /
  (-((p:ℚ)*((p:ℚ)^a*(1 - (p:ℚ)^(m*Q))/(1 - (p:ℚ)^((m+1)*Q))))+1) =
  (p:ℚ)^a*(1 - (p:ℚ)^(m*Q)) /
   (1 - (p:ℚ)^((m+1)*Q) - (p:ℚ)*((p:ℚ)^a*(1 - (p:ℚ)^(m*Q)))):=by
  field_simp [hdenom_ne]
  ring
 rw [hcalc,hdenom_eq,mul_div_assoc]
omit hp in
lemma mStep_T_pow (a:ℕ):mStep p 1 (-1) ((p:ℚ)^a)=zCode p a:=by
 simp only[mStep,zCode,Int.cast_one,Int.cast_neg,one_mul,neg_mul]
 congr 1;rw [← pow_succ'];ring
lemma mStep_S_zCode (n:ℕ) :
 mStep p 1 (1 - (p:ℤ)) (zCode p n)=(p:ℚ)^n/(1 - (p:ℚ)^(n+2)):=by
 have h1:1 - (p:ℚ)^(n+1) ≠ 0:=by
  have:(1:ℚ) < (p:ℚ)^(n+1):=one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by omega)
  linarith
 have h2:1 - (p:ℚ)^(n+2) ≠ 0:=by
  have:(1:ℚ) < (p:ℚ)^(n+2):=one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by omega)
  linarith
 have hden:(1 - (p:ℚ))*(p:ℚ)*zCode p n+1 =
  (1 - (p:ℚ)^(n+2))/(1 - (p:ℚ)^(n+1)):=by
  rw [zCode];field_simp [h1];ring
 simp only[mStep,Int.cast_one,Int.cast_sub,Int.cast_natCast,one_mul]
 rw [hden,zCode];field_simp [h1,h2]
lemma z1c (Q h:ℕ) (hQ:1 ≤ Q) (hh:1 ≤ h) :
 dvdPow p ((h+3)*Q)
  ((p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^((h+1)*Q)) -
   ((∑ j ∈ Finset.range (h+1),(p:ℚ)^((j+1)*Q))+2*(p:ℚ)^((h+2)*Q))):=by
 set D:ℚ:=1 - (p:ℚ)^Q - (p:ℚ)^((h+1)*Q)
 have hDi:intAt p D:=z03 (z03 zn (zF (z2 p) Q))
  (zF (z2 p) ((h+1)*Q))
 have hDr:res p D=1:=by
  simp only[D]
  rw [z0D (z03 zn (zF (z2 p) Q))
   (zF (z2 p) ((h+1)*Q)),
   z0D zn (zF (z2 p) Q),res_one,
   zi hQ (zv Q),
   zi (by nlinarith) (zv ((h+1)*Q))]
  simp
 have hDne:D ≠ 0:=fun h0=>by rw [h0,res_zero] at hDr;exact zero_ne_one hDr
 set S:ℚ:=∑ j ∈ Finset.range (h+1),(p:ℚ)^((j+1)*Q)
 have hgeom:(1 - (p:ℚ)^Q)*S=(p:ℚ)^Q - (p:ℚ)^((h+2)*Q):=by
  have hg:=geom_sum_mul ((p:ℚ)^Q) (h+1)
  have hS:S=(p:ℚ)^Q*∑ j ∈ Finset.range (h+1),((p:ℚ)^Q)^j:=by
   simp only[S,Finset.mul_sum];refine Finset.sum_congr rfl fun j _=>?_
   rw [← pow_mul,← pow_add];congr 1;ring
  rw [hS]
  calc (1 - (p:ℚ)^Q)*((p:ℚ)^Q*∑ j ∈ Finset.range (h+1),((p:ℚ)^Q)^j)
   = (p:ℚ)^Q*-((∑ j ∈ Finset.range (h+1),((p:ℚ)^Q)^j)*((p:ℚ)^Q - 1)):=by ring
   _=(p:ℚ)^Q*(1 - ((p:ℚ)^Q)^(h+1)):=by rw [hg];ring
   _=(p:ℚ)^Q - (p:ℚ)^((h+2)*Q):=by
    rw [← pow_mul,mul_sub,mul_one,← pow_add];congr 2;ring
 have hS_dvd:dvdPow p (2*Q) ((p:ℚ)^Q*S):=by
  have h1:dvdPow p Q S:=by
   simp only[S]
   refine Finset.sum_induction _ (dvdPow p Q) (fun _ _=>zh) ⟨0,z0r,by ring⟩ ?_
   intro j _;exact z3 (by nlinarith)
  have:=z08 (zv (p:=p) Q) h1
  rwa [show Q+Q=2*Q by ring] at this
 have hnum_eq:(p:ℚ)^Q - D*(S+2*(p:ℚ)^((h+2)*Q)) =
  (p:ℚ)^((h+1)*Q)*S - (p:ℚ)^((h+2)*Q) +
   2*(p:ℚ)^((h+3)*Q)+2*(p:ℚ)^((2*h+3)*Q):=by
  have h1:(p:ℚ)^Q*(p:ℚ)^((h+2)*Q)=(p:ℚ)^((h+3)*Q):=by
   rw [← pow_add];congr 1;ring
  have h2:(p:ℚ)^((h+1)*Q)*(p:ℚ)^((h+2)*Q)=(p:ℚ)^((2*h+3)*Q):=by
   rw [← pow_add];congr 1;ring
  simp only[D];linear_combination -hgeom+2*h1+2*h2
 have hS_sub:S=(p:ℚ)^Q+∑ j ∈ Finset.range h,(p:ℚ)^((j+2)*Q):=by
  simp only[S,Finset.sum_range_succ',Nat.zero_add,one_mul]
  rw [add_comm]
 have htail_dvd:dvdPow p ((h+3)*Q)
  ((p:ℚ)^((h+1)*Q)*S - (p:ℚ)^((h+2)*Q) +
   2*(p:ℚ)^((h+3)*Q)+2*(p:ℚ)^((2*h+3)*Q)):=by
  have hrew:(p:ℚ)^((h+1)*Q)*S - (p:ℚ)^((h+2)*Q) =
   (p:ℚ)^((h+1)*Q)*∑ j ∈ Finset.range h,(p:ℚ)^((j+2)*Q):=by
   rw [hS_sub,mul_add,← pow_add,show (h+1)*Q+Q=(h+2)*Q by ring];ring
  rw [hrew]
  refine zh (zh ?_ ?_) ?_
  · have hsum_d:dvdPow p (2*Q) (∑ j ∈ Finset.range h,(p:ℚ)^((j+2)*Q)):=by
     refine Finset.sum_induction _ (dvdPow p (2*Q)) (fun _ _=>zh)
      ⟨0,z0r,by ring⟩ fun j _=>z3 (by nlinarith)
    have:=z08 (zv (p:=p) ((h+1)*Q)) hsum_d
    rwa [show (h+1)*Q+2*Q=(h+3)*Q by ring] at this
  · rw [mul_comm (2:ℚ)];exact zj (zv ((h+3)*Q)) (z2 2)
  · rw [mul_comm (2:ℚ)];exact zj (z3 (by nlinarith)) (z2 2)
 have hfrac:(p:ℚ)^Q/D - (S+2*(p:ℚ)^((h+2)*Q)) =
  ((p:ℚ)^Q - D*(S+2*(p:ℚ)^((h+2)*Q)))/D:=by
  field_simp [hDne]
 rw [hfrac,hnum_eq]
 exact zI htail_dvd hDi (by rw [hDr];exact one_ne_zero)
lemma z1C (Q h d:ℕ) (hQ:1 ≤ Q) (hd0:1 ≤ d) (hdQ:d < Q) :
 dvdPow p ((h+3)*Q+d+1)
  ((p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^((h+1)*Q+d)) -
   ((∑ j ∈ Finset.range (h+2),(p:ℚ)^((j+1)*Q)) +
    (p:ℚ)^((h+2)*Q+d)+(p:ℚ)^((h+3)*Q) +
    2*(p:ℚ)^((h+3)*Q+d))):=by
 set b:=h*Q+d
 set D:ℚ:=1 - (p:ℚ)^Q - (p:ℚ)^(Q+b)
 have hbQ:(h+1)*Q+d=Q+b:=by simp only[b];ring
 have hDi:intAt p D:=z03 (z03 zn (zF (z2 p) Q))
  (zF (z2 p) (Q+b))
 have hDr:res p D=1:=by
  simp only[D]
  rw [z0D (z03 zn (zF (z2 p) Q))
   (zF (z2 p) (Q+b)),
   z0D zn (zF (z2 p) Q),res_one,
   zi hQ (zv Q),
   zi (by omega) (zv (Q+b))]
  simp
 have hDne:D ≠ 0:=fun h0=>by rw [h0,res_zero] at hDr;exact zero_ne_one hDr
 set S:ℚ:=∑ j ∈ Finset.range (h+3),(p:ℚ)^((j+1)*Q)
 have hS_split:S=(∑ j ∈ Finset.range (h+2),(p:ℚ)^((j+1)*Q)) +
  (p:ℚ)^((h+3)*Q):=Finset.sum_range_succ _ _
 have hgeom:(1 - (p:ℚ)^Q)*S=(p:ℚ)^Q - (p:ℚ)^((h+4)*Q):=by
  have hg:=geom_sum_mul ((p:ℚ)^Q) (h+3)
  have hS:S=(p:ℚ)^Q*∑ j ∈ Finset.range (h+3),((p:ℚ)^Q)^j:=by
   simp only[S,Finset.mul_sum];refine Finset.sum_congr rfl fun j _=>?_
   rw [← pow_mul,← pow_add];congr 1;ring
  rw [hS]
  calc (1 - (p:ℚ)^Q)*((p:ℚ)^Q*∑ j ∈ Finset.range (h+3),((p:ℚ)^Q)^j)
   = (p:ℚ)^Q*-((∑ j ∈ Finset.range (h+3),((p:ℚ)^Q)^j)*((p:ℚ)^Q - 1)):=by ring
   _=(p:ℚ)^Q*(1 - ((p:ℚ)^Q)^(h+3)):=by rw [hg];ring
   _=(p:ℚ)^Q - (p:ℚ)^((h+4)*Q):=by
    rw [← pow_mul,mul_sub,mul_one,← pow_add];congr 2;ring
 have hS_lead2:S=(p:ℚ)^Q+(p:ℚ)^(2*Q) +
  ∑ j ∈ Finset.range (h+1),(p:ℚ)^((j+3)*Q):=by
  have h1:S=(p:ℚ)^Q+∑ j ∈ Finset.range (h+2),(p:ℚ)^((j+2)*Q):=by
   simp only[S,Finset.sum_range_succ',Nat.zero_add,one_mul]
   rw [add_comm]
  rw [h1,Finset.sum_range_succ',Nat.zero_add,add_assoc]
  congr 1;rw [add_comm]
 set T1:ℚ:=(p:ℚ)^((h+2)*Q+d)
 set T2:ℚ:=(p:ℚ)^((h+3)*Q+d)
 have hS_expr:(∑ j ∈ Finset.range (h+2),(p:ℚ)^((j+1)*Q))+T1 +
  (p:ℚ)^((h+3)*Q)+2*T2=S+T1+2*T2:=by rw [hS_split];ring
 rw [hbQ,hS_expr]
 have hnum_eq:(p:ℚ)^Q - D*(S+T1+2*T2) =
  (p:ℚ)^((h+4)*Q) +
  (p:ℚ)^(Q+b)*(∑ j ∈ Finset.range (h+1),(p:ℚ)^((j+3)*Q)) +
  2*(p:ℚ)^((h+4)*Q+d) +
  (p:ℚ)^(Q+b)*(T1+2*T2):=by
  have e1:(p:ℚ)^(Q+b)*(p:ℚ)^Q=T1:=by
   simp only[T1,b,← pow_add];congr 1;ring
  have e2:(p:ℚ)^(Q+b)*(p:ℚ)^(2*Q)=T2:=by
   simp only[T2,b,← pow_add];congr 1;ring
  have e3:(p:ℚ)^Q*T1=T2:=by
   simp only[T1,T2,← pow_add];congr 1;ring
  have e4:(p:ℚ)^Q*T2=(p:ℚ)^((h+4)*Q+d):=by
   simp only[T2,← pow_add];congr 1;ring
  simp only[D]
  have hmulS:(p:ℚ)^(Q+b)*S=T1+T2 +
   (p:ℚ)^(Q+b)*(∑ j ∈ Finset.range (h+1),(p:ℚ)^((j+3)*Q)):=by
   rw [hS_lead2,mul_add,mul_add,e1,e2]
  linear_combination -hgeom+hmulS+e3+2*e4
 have htail:dvdPow p ((h+3)*Q+d+1)
  ((p:ℚ)^((h+4)*Q) +
  (p:ℚ)^(Q+b)*(∑ j ∈ Finset.range (h+1),(p:ℚ)^((j+3)*Q)) +
  2*(p:ℚ)^((h+4)*Q+d) +
  (p:ℚ)^(Q+b)*(T1+2*T2)):=by
  refine zh (zh (zh ?_ ?_) ?_) ?_
  · exact z3 (by nlinarith)
  · have hsum_d:dvdPow p (3*Q) (∑ j ∈ Finset.range (h+1),(p:ℚ)^((j+3)*Q)):=
     Finset.sum_induction _ (dvdPow p (3*Q)) (fun _ _=>zh)
      ⟨0,z0r,by ring⟩ fun j _=>z3 (by nlinarith)
    have hmul:=z08 (zv (p:=p) (Q+b)) hsum_d
    exact dvdPow_mono (by simp only[b];nlinarith) hmul
  · rw [mul_comm (2:ℚ)];exact zj (z3 (by nlinarith)) (z2 2)
  · have h12:dvdPow p ((h+2)*Q+d) (T1+2*T2):=
     zh (zv _)
      (by rw [mul_comm (2:ℚ)];exact zj (z3 (by nlinarith)) (z2 2))
    have hmul:=z08 (zv (p:=p) (Q+b)) h12
    exact dvdPow_mono (by simp only[b];nlinarith) hmul
 have hfrac:(p:ℚ)^Q/D - (S+T1+2*T2) =
  ((p:ℚ)^Q - D*(S+T1+2*T2))/D:=by field_simp [hDne]
 rw [hfrac,hnum_eq]
 exact zI htail hDi (by rw [hDr];exact one_ne_zero)
lemma z3q {z:ℚ} {k:ℕ} {e:ℤ} {rem:ℚ}
 (he:(e:ZMod p) ≠ 0) (hk:1 ≤ k) (hrem:dvdPow p (k+1) rem)
 (hz:p*z=(p:ℚ)^k*(e:ℚ)+rem) (s:ℕ) :
 (intAt p ((dStep p 0)^[s] z) ∧ res p ((dStep p 0)^[s] z)=(e:ZMod p) ∧
  (∀ j < s,intAt p ((dStep p 0)^[j] z) ∧ res p ((dStep p 0)^[j] z)=0)) ↔
 s=k - 1:=by
 have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
 have hlead:zw p (k - 1) (e:ZMod p) z:=by
  rcases hrem with ⟨u,hu,rfl⟩
  refine ⟨(e:ℚ)+(p:ℚ)*u,zL (zf e) (zr (z2 p) hu),
   by rw [z0g (zf e) (zr (z2 p) hu),
    z0j (z2 p) hu,res_intCast,res_natCast,ZMod.natCast_self,
    zero_mul,add_zero],he,?_⟩
  apply mul_left_cancel₀ hp0
  rw [hz,← mul_assoc,← pow_succ',show k - 1+1=k by omega]
  rw [show (p:ℚ)^(k+1)=(p:ℚ)^k*(p:ℚ) by rw [pow_succ]]
  ring
 rw [z1U e he hlead s]
 simp
lemma z2n {z:ℚ} {k:ℕ} {e:ℤ} {rem:ℚ}
 (he:(e:ZMod p) ≠ 0) (hk:1 ≤ k) (hrem:dvdPow p (k+1) rem)
 (hz:p*z=(p:ℚ)^k*(e:ℚ)+rem) (s:ℕ) (hs:s ≤ k - 1) :
 intAt p ((dStep p 0)^[s] z) ∧
  (res p ((dStep p 0)^[s] z)=0 ∨ res p ((dStep p 0)^[s] z)=(e:ZMod p)):=by
 have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
 have hlead:zw p (k - 1) (e:ZMod p) z:=by
  rcases hrem with ⟨u,hu,rfl⟩
  refine ⟨(e:ℚ)+(p:ℚ)*u,zL (zf e) (zr (z2 p) hu),
   by rw [z0g (zf e) (zr (z2 p) hu),
    z0j (z2 p) hu,res_intCast,res_natCast,ZMod.natCast_self,
    zero_mul,add_zero],he,?_⟩
  apply mul_left_cancel₀ hp0
  rw [hz,← mul_assoc,← pow_succ',show k - 1+1=k by omega,pow_succ]
  ring
 have h:=zd hlead hs
 refine ⟨zb h,?_⟩
 by_cases hEq:s=k - 1
 · right;subst hEq;rw [Nat.sub_self] at h;exact zc h
 · left;exact z8 (by omega) h
lemma z0Y {z:ℚ} {k:ℕ} {e:ℤ} (hk:1 ≤ k) :
 (p:ℚ)*dStep p e ((dStep p 0)^[k - 1] z)=((p:ℚ)*z)/(p:ℚ)^k - (e:ℚ):=by
 have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
 rw [zX,dStep]
 have hpow:(p:ℚ)^k=(p:ℚ)^(k - 1)*(p:ℚ):=by
  rw [← pow_succ,show k - 1+1=k by omega]
 rw [hpow];field_simp [hp0]
lemma zS {n:ℕ} (h1:1 ≤ n) (h2:n < p):((n:ℤ):ZMod p) ≠ 0:=by
 rw [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd_natCast]
 exact Nat.not_dvd_of_pos_of_lt h1 h2
lemma z09 {a b:ℤ} (hp7:7 ≤ p) (ha : -1 ≤ a ∧ a ≤ 4) (hb : -1 ≤ b ∧ b ≤ 4)
 (h:(a:ZMod p)=(b:ZMod p)):a=b:=by
 have hd:(p:ℤ) ∣ a - b:=by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,h,sub_self]
 rcases hd with ⟨k,hk⟩
 by_cases hk0:k=0
 · subst hk0;omega
 · have h1:(p:ℤ)*1 ≤ (p:ℤ)*|k|:=
    Int.mul_le_mul_of_nonneg_left (Int.one_le_abs hk0) (by omega)
   have h2:|(p:ℤ)*k|=(p:ℤ)*|k|:=by rw [abs_mul,abs_of_nonneg (by omega)]
   have h3:(p:ℤ) ≤ |a - b|:=by rw [hk,h2];linarith
   have h4:|a - b| ≤ 5:=abs_le.mpr ⟨by omega,by omega⟩
   omega
lemma z1x {n b:ℕ} (hb1:1 ≤ b) (hbn:b ≤ n) :
 (p:ℚ)*mStep p 1 (-1) ((dStep p 0)^[b] (zCode p n)) =
  (p:ℚ)^(n - b+1)/(1 - (p:ℚ)^(n - b+1) - (p:ℚ)^(n+1)):=by
 have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
 rw [zX,zCode]
 have hn:n=b+(n - b):=by omega
 have h1:(p:ℚ)^n/(1 - (p:ℚ)^(n+1))/(p:ℚ)^b =
  (p:ℚ)^(n - b)/(1 - (p:ℚ)^(n+1)):=by
  have hpn:(p:ℚ)^n=(p:ℚ)^b*(p:ℚ)^(n - b):=by
   rw [← pow_add,Nat.add_sub_of_le hbn]
  rw [hpn];field_simp [hp0]
 rw [h1]
 have hd:1 - (p:ℚ)^(n+1) ≠ 0:=by
  have:(1:ℚ) < (p:ℚ)^(n+1):=one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by omega)
  linarith
 have hd2:1 - (p:ℚ)^(n - b+1) - (p:ℚ)^(n+1) ≠ 0:=by
  have hpQ:(1:ℚ) < (p:ℚ)^(n - b+1):=
   one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by omega)
  have hpn:(1:ℚ) < (p:ℚ)^(n+1):=
   one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by omega)
  linarith
 have hpa:(p:ℚ)*(p:ℚ)^(n - b)=(p:ℚ)^(n - b+1):=by rw [← pow_succ']
 have hden : -((p:ℚ)*((p:ℚ)^(n - b)/(1 - (p:ℚ)^(n+1))))+1 =
  (1 - (p:ℚ)^(n - b+1) - (p:ℚ)^(n+1))/(1 - (p:ℚ)^(n+1)):=by
  field_simp [hd];linear_combination -hpa
 simp only[mStep,Int.cast_one,Int.cast_neg,one_mul,neg_mul]
 rw [hden];field_simp [hd,hd2];exact hpa
end Padic
lemma z1M (c r:Fin 2 → ℤ) (hc:c ≠ 0) (hr:r ≠ 0)
 (G:List Mat4) :
 (∃ w:List (Fin (G.length+1)),w ≠ [] ∧
  (w.map fun i=>toMat (((c 0*r 0,c 0*r 1,c 1*r 0,c 1*r 1) :: G).get i)).prod=0) ↔
 (∃ w:List (Fin G.length),
  (∑ i:Fin 2,r i*(∑ j:Fin 2,
   ((w.map fun k=>toMat (G.get k)).prod i j)*c j))=0):=by
 let S:Matrix (Fin 2) (Fin 2) ℤ:=toMat (c 0*r 0,c 0*r 1,c 1*r 0,c 1*r 1)
 have hS_entry:∀ i j:Fin 2,S i j=c i*r j:=by
  intro i j;fin_cases i <;> fin_cases j <;> simp [S,toMat]
 have hS_ne:S ≠ 0:=by
  intro h0
  have hc':c 0 ≠ 0 ∨ c 1 ≠ 0:=by
   by_contra h;push Not at h;apply hc;ext i;fin_cases i <;> tauto
  have hr':r 0 ≠ 0 ∨ r 1 ≠ 0:=by
   by_contra h;push Not at h;apply hr;ext i;fin_cases i <;> tauto
  rcases hc' with hc0 | hc1 <;> rcases hr' with hr0 | hr1
  · have:=congr_fun (congr_fun h0 0) 0;simp [hS_entry,hc0,hr0] at this
  · have:=congr_fun (congr_fun h0 0) 1;simp [hS_entry,hc0,hr1] at this
  · have:=congr_fun (congr_fun h0 1) 0;simp [hS_entry,hc1,hr0] at this
  · have:=congr_fun (congr_fun h0 1) 1;simp [hS_entry,hc1,hr1] at this
 have hSWS:∀ W:Matrix (Fin 2) (Fin 2) ℤ,
  S*W*S=(∑ i:Fin 2,r i*(∑ j:Fin 2,W i j*c j)) • S:=by
  intro W;ext a b
  simp only[Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,hS_entry,Fin.sum_univ_two]
  ring
 have hprod_S:∀ (ws:List (List (Fin G.length))),
  ((ws.map fun w=>(w.map fun k=>toMat (G.get k)).prod*S).foldl (·*·) S) =
   ((ws.map fun w=>∑ i:Fin 2,r i *
    (∑ j:Fin 2,(w.map fun k=>toMat (G.get k)).prod i j*c j)).prod) • S:=by
  intro ws
  induction ws with
  | nil=>simp
  | cons w ws ih =>
   simp only[List.map_cons,List.foldl_cons,List.prod_cons]
   have hstep:S*((w.map fun k=>toMat (G.get k)).prod*S) =
    (∑ i:Fin 2,r i*(∑ j:Fin 2,(w.map fun k=>toMat (G.get k)).prod i j*c j)) • S:=by
    rw [← Matrix.mul_assoc];exact hSWS _
   rw [hstep]
   have hfold:∀ (l:List (Matrix (Fin 2) (Fin 2) ℤ)) (a:ℤ) (acc:Matrix (Fin 2) (Fin 2) ℤ),
    l.foldl (·*·) (a • acc)=a • l.foldl (·*·) acc:=by
    intro l;induction l with
    | nil=>intros;rfl
    | cons m ms ihm =>
     intro a acc;simp only[List.foldl_cons,smul_mul_assoc];exact ihm a (acc*m)
   rw [hfold,ih,smul_smul]
 constructor
 · rintro ⟨w,_,hzero⟩
   let L:=(c 0*r 0,c 0*r 1,c 1*r 0,c 1*r 1) :: G
   have hsplit:∀ (u:List (Fin (G.length+1))),
    ∃ ws:List (List (Fin G.length)),
     (u.map fun i=>toMat (L.get i)).prod*S =
      (ws.map fun v=>(v.map fun k=>toMat (G.get k)).prod*S).foldl (·*·)
       (match ws with | []=>0 | _=>0) ∨ True:=fun _=>⟨[],Or.inr trivial⟩
   have hrec:∀ (u:List (Fin (G.length+1))),
    S*(u.map fun i=>toMat (L.get i)).prod*S=0 →
    ∃ v:List (Fin G.length),
     (∑ i:Fin 2,r i*(∑ j:Fin 2,(v.map fun k=>toMat (G.get k)).prod i j*c j))=0:=by
    suffices hgen:∀ (u:List (Fin (G.length+1))) (pref:List (Fin G.length)),
     S*(pref.map fun k=>toMat (G.get k)).prod *
      (u.map fun i=>toMat (L.get i)).prod*S=0 →
     ∃ v:List (Fin G.length),
      (∑ i:Fin 2,r i*(∑ j:Fin 2,(v.map fun k=>toMat (G.get k)).prod i j*c j))=0 by
     intro u hu;exact hgen u [] (by simpa using hu)
    intro u
    induction u with
    | nil =>
     intro pref h0
     simp only[List.map_nil,List.prod_nil,mul_one] at h0
     rw [hSWS] at h0
     refine ⟨pref,?_⟩
     by_contra hne
     exact hS_ne ((smul_eq_zero.mp h0).resolve_left hne)
    | cons i rest ih =>
     intro pref h0
     by_cases hi:i.val=0
     · have hi0:toMat (L.get i)=S:=by
        have:i=0:=Fin.ext hi
        subst this;rfl
       simp only[List.map_cons,List.prod_cons,hi0] at h0
       have hassoc:S*(pref.map fun k=>toMat (G.get k)).prod *
        (S*(rest.map fun j=>toMat (L.get j)).prod)*S =
        (S*(pref.map fun k=>toMat (G.get k)).prod*S) *
        ((rest.map fun j=>toMat (L.get j)).prod*S):=by
        simp only[Matrix.mul_assoc]
       rw [hassoc,hSWS] at h0
       simp only[smul_mul_assoc] at h0
       by_cases hval:(∑ a:Fin 2,r a *
        (∑ b:Fin 2,(pref.map fun k=>toMat (G.get k)).prod a b*c b))=0
       · exact ⟨pref,hval⟩
       · have hrest:S*(rest.map fun j=>toMat (L.get j)).prod*S=0:=by
          have h1:=(smul_eq_zero.mp h0).resolve_left hval
          simpa [Matrix.mul_assoc] using h1
         exact ih [] (by simpa using hrest)
     · have hpos:0 < i.val:=Nat.pos_of_ne_zero hi
       let k:Fin G.length:=⟨i.val - 1,by omega⟩
       have hik:toMat (L.get i)=toMat (G.get k):=by
        simp only[L,List.get_eq_getElem]
        cases i with
        | mk val isLt =>
         cases val with
         | zero=>exact absurd rfl hi
         | succ m=>rfl
       apply ih (pref++[k])
       have h0':S*(pref.map fun j=>toMat (G.get j)).prod *
        (toMat (L.get i)*(rest.map fun j=>toMat (L.get j)).prod)*S=0:=by
        simpa [List.map_cons,List.prod_cons] using h0
       rw [hik] at h0'
       simpa [List.map_append,List.prod_append,Matrix.mul_assoc] using h0'
   exact hrec w (by change S*(w.map fun i=>toMat (((c 0*r 0,c 0*r 1,c 1*r 0,c 1*r 1) :: G).get i)).prod*S=0;rw [hzero];simp)
 · rintro ⟨w,hval⟩
   let z0:Fin (G.length+1):=0
   let w':List (Fin (G.length+1)):=z0 :: (w.map Fin.succ)++[z0]
   refine ⟨w',by simp [w'],?_⟩
   have hmap:w'.map (fun i=>toMat (((c 0*r 0,c 0*r 1,c 1*r 0,c 1*r 1) :: G).get i)) =
    S :: (w.map fun k=>toMat (G.get k))++[S]:=by
    simp [w',z0,S,List.map_append,List.map_cons,List.map_map,Function.comp_def]
   rw [hmap]
   simp only[List.prod_cons,List.prod_append,List.prod_nil,mul_one]
   rw [hSWS,hval,zero_smul]
abbrev zD:=ℕ × ℕ × Fin 7
def cpStepRel:Fin 7 → ℕ → ℕ → Prop
 | ⟨0,_⟩,n,m=>m=n+1
 | ⟨1,_⟩,n,m=>n % 2=0 ∧ m=n
 | ⟨2,_⟩,n,m=>n % 3 < 2 ∧ m=n
 | ⟨3,_⟩,n,m=>n=2*m+1
 | ⟨4,_⟩,n,m=>n=3*m+2
 | ⟨5,_⟩,n,m=>∃ a:ℕ,n=5*a+4 ∧ m=2*a+1
 | ⟨6,_⟩,n,m=>∃ a:ℕ,n=5*a+4 ∧ m=3*a+2
inductive CPReach (prog:List zD):ℕ × ℕ → ℕ × ℕ → Prop
 | refl (x:ℕ × ℕ):CPReach prog x x
 | step {q r:ℕ} {k:Fin 7} {n m:ℕ} {tgt:ℕ × ℕ} :
  (q,r,k) ∈ prog → cpStepRel k n m → CPReach prog (r,m) tgt → CPReach prog (q,n) tgt
lemma CPReach.trans {prog:List zD} {x y z:ℕ × ℕ}
 (h1:CPReach prog x y) (h2:CPReach prog y z):CPReach prog x z:=by
 induction h1 with
 | refl _=>exact h2
 | step hm hs _ ih=>exact CPReach.step hm hs (ih h2)
lemma CPReach.single {prog:List zD} {q r:ℕ} {k:Fin 7} {n m:ℕ}
 (hm:(q,r,k) ∈ prog) (hs:cpStepRel k n m):CPReach prog (q,n) (r,m):=
 CPReach.step hm hs (CPReach.refl _)
abbrev Edge:=ℕ × ℕ × ℤ × ℤ × ℤ
def shiftOf (s:ℕ):ℤ:=6*(s:ℤ)+2
def inDelta (d:ℤ):Prop:=-1 ≤ d ∧ d ≤ 4
def edgeMat (p:ℕ) (ed:Edge):Mat4:=
 genMat p (shiftOf ed.1) (shiftOf ed.2.1) ed.2.2.1 ed.2.2.2.1 ed.2.2.2.2
def edgeLocalStep (p:ℕ) (ed:Edge) (u v:ℚ):Prop:=
 intAt p u ∧ res p u=(ed.2.2.1:ZMod p) ∧
  v=mStep p ed.2.2.2.1 ed.2.2.2.2 (dStep p ed.2.2.1 u)
def z5 (K idx:ℕ):ℕ:=K+16*idx
def z4 (K p idx:ℕ) (ins:zD):List Edge:=
 let src:=ins.1
 let dst:=ins.2.1
 let b:=z5 K idx
 let pz:ℤ:=p
 match ins.2.2 with
 | ⟨0,_⟩ =>
  [(src,b,0,1,pz - pz*pz),(src,b+1,1,1,1 - pz),
   (b+1,dst,1,1,0),(b,b,0,1,0),(b,dst,1,1,0)]
 | ⟨1,_⟩ =>
  [(src,b+1,0,1,0),(b,b+1,0,1,0),(b+1,b,0,1,0),
   (b,dst,1,1,0),(src,dst,1,1,0)]
 | ⟨2,_⟩ =>
  [(src,b+1,0,1,0),(b,b+1,0,1,0),(b+1,b+2,0,1,0),(b+2,b,0,1,0),
   (src,dst,1,1,0),(b,dst,1,1,0),(b+1,dst,1,1,0)]
 | ⟨3,_⟩ =>
  [(src,b,0,1,0),(src,b+1,0,1,-1),
   (b,b,0,1,0),(b,b+1,0,1,-1),
   (b+1,b+1,0,1,0),(b+1,b+2,1,1,0),
   (b+2,b+2,0,1,0),(b+2,b+3,1,1,1),
   (b+3,b+3,0,1,0),(b+3,dst,2,-1,2)]
 | ⟨4,_⟩ =>
  [(src,b,0,1,0),(src,b+1,0,1,-1),
   (b,b,0,1,0),(b,b+1,0,1,-1),
   (b+1,b+1,0,1,0),(b+1,b+2,1,1,0),
   (b+2,b+2,0,1,0),(b+2,b+3,1,1,0),
   (b+3,b+3,0,1,0),(b+3,b+4,1,1,1),
   (b+4,b+4,0,1,0),(b+4,b+5,2,-1,1),
   (b+5,b+5,0,1,0),(b+5,dst,1,1,-1)]
 | ⟨5,_⟩ =>
  [(src,b,0,1,0),(src,b+1,0,1,-1),
   (b,b,0,1,0),(b,b+1,0,1,-1),
   (b+1,b+1,0,1,0),(b+1,b+2,1,1,0),
   (b+2,b+2,0,1,0),(b+2,b+3,1,1,0),
   (b+3,b+3,0,1,0),(b+3,b+4,1,1,0),
   (b+4,b+4,0,1,0),(b+4,b+5,1,1,0),
   (b+5,b+5,0,1,0),(b+5,b+6,1,1,1),
   (b+6,b+6,0,1,0),(b+6,b+7,2,-1,1),
   (b+7,b+7,0,1,0),(b+7,b+8,1,1,0),
   (b+8,b+8,0,1,0),(b+8,b+9,1,1,1),
   (b+9,b+9,0,1,0),(b+9,b+10,1,1,0),
   (b+10,b+10,0,1,0),(b+10,b+11,0,1,1),
   (b+11,b+11,0,1,0),(b+11,b+12,-1,1,-2),
   (b+12,b+12,0,1,0),(b+12,b+13,1,1,0),
   (b+13,b+13,0,1,0),(b+13,dst,1,1,0)]
 | ⟨6,_⟩ =>
  [(src,b,0,1,0),(src,b+1,0,1,-1),
   (b,b,0,1,0),(b,b+1,0,1,-1),
   (b+1,b+1,0,1,0),(b+1,b+2,1,1,0),
   (b+2,b+2,0,1,0),(b+2,b+3,1,1,0),
   (b+3,b+3,0,1,0),(b+3,b+4,1,1,0),
   (b+4,b+4,0,1,0),(b+4,b+5,1,1,0),
   (b+5,b+5,0,1,0),(b+5,b+6,1,1,1),
   (b+6,b+6,0,1,0),(b+6,b+7,2,-1,1),
   (b+7,b+7,0,1,0),(b+7,b+8,1,1,1),
   (b+8,b+8,0,1,0),(b+8,b+9,1,1,0),
   (b+9,b+9,0,1,0),(b+9,b+10,0,1,1),
   (b+10,b+10,0,1,0),(b+10,b+11,0,1,1),
   (b+11,b+11,0,1,0),(b+11,b+12,-1,1,-2),
   (b+12,b+12,0,1,0),(b+12,b+13,1,1,0),
   (b+13,b+13,0,1,0),(b+13,b+14,1,1,0),
   (b+14,b+14,0,1,0),(b+14,dst,1,1,0)]
def allEdges (K p:ℕ) (prog:List zD):List Edge:=
 (List.range prog.length).flatMap fun i =>
  match prog[i]? with
  | some ins=>z4 K p i ins
  | none=>[]
lemma mem_allEdges_iff {K p:ℕ} {prog:List zD} {ed:Edge} :
 ed ∈ allEdges K p prog ↔
  ∃ i:ℕ,∃ hi:i < prog.length,ed ∈ z4 K p i prog[i]:=by
 simp only[allEdges,List.mem_flatMap,List.mem_range]
 constructor
 · rintro ⟨i,hi,h⟩;simp [hi] at h;exact ⟨i,hi,h⟩
 · rintro ⟨i,hi,h⟩;exact ⟨i,hi,by simp [hi,h]⟩
section Modules
variable {p:ℕ} [hp:Fact p.Prime]
lemma z0J {N s1 s2:ℕ} {d1 d2:ℤ} {u1:ℚ}
 (hpN:6*N+6 < p) (hs1:s1 < N) (hs2:s2 < N)
 (hd1:inDelta d1) (hd2:inDelta d2)
 (hu1:intAt p u1) (hr1:res p u1=(d1:ZMod p))
 (hmatch:res p (u1+shiftOf s1 - shiftOf s2)=(d2:ZMod p)) :
 s1=s2 ∧ d1=d2:=by
 rw [z0D (zL hu1 (zf _)) (zf _),
  z0g hu1 (zf _),hr1,res_intCast,res_intCast] at hmatch
 have heq:((d1+shiftOf s1:ℤ):ZMod p)=((d2+shiftOf s2:ℤ):ZMod p):=by
  push_cast;linear_combination hmatch
 have hd:(p:ℤ) ∣ (d1+shiftOf s1) - (d2+shiftOf s2):=by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,heq,sub_self]
 rcases hd with ⟨k,hk⟩
 have h1:(1:ℤ) ≤ d1+shiftOf s1 ∧ d1+shiftOf s1 ≤ 6*(N:ℤ):=by
  simp only[shiftOf,inDelta] at hd1 ⊢;omega
 have h2:(1:ℤ) ≤ d2+shiftOf s2 ∧ d2+shiftOf s2 ≤ 6*(N:ℤ):=by
  simp only[shiftOf,inDelta] at hd2 ⊢;omega
 have hk0:k=0:=by
  by_contra hne
  have habs:1 ≤ |k|:=Int.one_le_abs hne
  have hge:(p:ℤ) ≤ |(d1+shiftOf s1) - (d2+shiftOf s2)|:=by
   have hp0:(0:ℤ) ≤ (p:ℤ):=by omega
   calc (p:ℤ)=(p:ℤ)*1:=(mul_one _).symm
    _ ≤ (p:ℤ)*|k|:=Int.mul_le_mul_of_nonneg_left habs hp0
    _=|(p:ℤ)*k|:=by rw [abs_mul,abs_of_nonneg hp0]
    _=_:=by rw [hk]
  have hle:|(d1+shiftOf s1) - (d2+shiftOf s2)| ≤ 6*(N:ℤ):=
   abs_le.mpr ⟨by omega,by omega⟩
  omega
 subst hk0
 simp only[shiftOf,inDelta] at hk hd1 hd2
 omega
lemma z0y {K idx:ℕ} {ins:zD} {ed:Edge}
 (hs:ins.1 < K) (hd:ins.2.1 < K)
 (he:ed ∈ z4 K p idx ins) :
 (ed.1=ins.1 ∨ (z5 K idx ≤ ed.1 ∧ ed.1 < z5 K idx+16)) ∧
 (ed.2.1=ins.2.1 ∨ (z5 K idx ≤ ed.2.1 ∧ ed.2.1 < z5 K idx+16)) ∧
 inDelta ed.2.2.1 ∧ (ed.2.2.2.1=1 ∨ ed.2.2.2.1 = -1):=by
 rcases ins with ⟨si,di,ki⟩
 simp only at hs hd
 fin_cases ki <;>
  simp only[z4,List.mem_cons,List.not_mem_nil,or_false] at he <;>
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
   rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [inDelta,z5] <;> try omega
lemma z2F {K idx:ℕ} {ins:zD} {ed:Edge}
 (hs:ins.1 < K) (he:ed ∈ z4 K p idx ins) :
 ed.2.1 ≠ ins.1 ∨ ed.2.1=ins.2.1:=by
 rcases ins with ⟨si,di,ki⟩
 simp only at hs
 fin_cases ki <;>
  simp only[z4,List.mem_cons,List.not_mem_nil,or_false] at he <;>
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
   rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | exact Or.inr rfl | (left;simp only[z5];omega)
def zV (p:ℕ) (u:ℚ):Prop:=
 intAt p u ∧ ∃ d:ℤ,inDelta d ∧ res p u=(d:ZMod p)
lemma z3t {u:ℚ} {d:ℤ} (hu:intAt p u) (hd:inDelta d)
 (hr:res p u=(d:ZMod p)):zV p u:=⟨hu,d,hd,hr⟩
lemma z3w (n:ℕ):zV p (zCode p n):=by
 rcases zCode_res_mem (p:=p) n with h | h
 · exact ⟨z0k n,0,by simp [inDelta],by simpa using h⟩
 · exact ⟨z0k n,1,by simp [inDelta],by simpa using h⟩
lemma z3v {a c:ℤ} {u:ℚ} (ha:a=1 ∨ a = -1) (hu:zV p u)
 (h1:a = -1 → ∃ d:ℤ,inDelta d ∧ inDelta (-d) ∧ res p u=(d:ZMod p)) :
 zV p (mStep p a c u):=by
 rcases ha with rfl | rfl
 · rcases hu with ⟨hi,d,hd,hr⟩
   exact ⟨z1j 1 c hi,d,hd,by rw [z2z 1 c hi,Int.cast_one,one_mul,hr]⟩
 · obtain ⟨d,_,hd',hr⟩:=h1 rfl
   exact ⟨z1j (-1) c hu.1,-d,hd',by
    rw [z2z (-1) c hu.1,Int.cast_neg,Int.cast_one,neg_one_mul,hr,Int.cast_neg]⟩
lemma z3z {ed:Edge} {u v:ℚ} (hs:edgeLocalStep p ed u v) :
 intAt p v:=by
 rcases hs with ⟨hu,hr,rfl⟩
 exact z1j _ _ ((z1f ed.2.2.1 hu).mpr hr)
inductive ModPath (p:ℕ) (E:List Edge) (src:ℕ):ℕ × ℚ → ℕ × ℚ → Prop
 | single {ed:Edge} {u v:ℚ} :
  ed ∈ E → ed.1=src → edgeLocalStep p ed u v → ModPath p E src (src,u) (ed.2.1,v)
 | snoc {s t:ℕ} {u v w:ℚ} {ed:Edge} :
  ModPath p E src (src,u) (s,v) → s ≠ src → ed ∈ E → ed.1=s →
  edgeLocalStep p ed v w → ModPath p E src (src,u) (ed.2.1,w)
def isPriv (K idx s:ℕ):Prop:=z5 K idx ≤ s ∧ s < z5 K idx+16
def incInv (p b n:ℕ) (s:ℕ) (u:ℚ):Prop:=
 (s=b ∧ ∃ j:ℕ,j < n ∧ u=(p:ℚ)^j/(1 - (p:ℚ)^(n+2))) ∨
 (s=b+1 ∧ n=0 ∧ u=1/(1 - (p:ℚ)^2))
lemma z3B {K idx:ℕ} {ins:zD} (hk:ins.2.2=0)
 (hsrc:ins.1 < K) (hdst:ins.2.1 < K) (n:ℕ) :
 (∀ s u,incInv p (z5 K idx) n s u → zV p u) ∧
 (∀ ed ∈ z4 K p idx ins,∀ s u v,
  ((s=ins.1 ∧ u=zCode p n) ∨ incInv p (z5 K idx) n s u) →
  ed.1=s → edgeLocalStep p ed u v →
  (ed.2.1=ins.2.1 ∧ v=zCode p (n+1)) ∨ incInv p (z5 K idx) n ed.2.1 v):=by
 have h1:ins.1 ≠ z5 K idx:=by simp [z5];omega
 have h1':ins.1 ≠ z5 K idx+1:=by simp [z5];omega
 have hbne:z5 K idx ≠ z5 K idx+1:=by omega
 have hfin:∀ j,j < n → zV p ((p:ℚ)^j/(1 - (p:ℚ)^(n+2))):=by
  intro j _
  obtain ⟨hi,hr⟩:=zQ (p:=p) (k:=n+2) (by omega)
  have hl:=zA (zq (p:=p) (k:=j) (e:=1) (by simp))
   hi (by rw [hr];exact one_ne_zero)
  simp only[hr,inv_one,mul_one,Int.cast_one] at hl
  by_cases hj:j=0
  · subst hj;exact ⟨zb hl,1,by simp [inDelta],by simpa using zc hl⟩
  · exact ⟨zb hl,0,by simp [inDelta],by
     simpa using z8 (Nat.pos_of_ne_zero hj) hl⟩
 refine ⟨?_,?_⟩
 · rintro s u (⟨_,j,hj,rfl⟩ | ⟨_,_,rfl⟩)
   · exact hfin j hj
   · obtain ⟨hi,hr⟩:=zQ (p:=p) (k:=2) (by omega)
     have hl:=zA (zq (p:=p) (k:=0) (e:=1) (by simp))
      hi (by rw [hr];exact one_ne_zero)
     simp only[hr,inv_one,mul_one,pow_zero,Int.cast_one] at hl
     exact ⟨zb hl,1,by simp [inDelta],by simpa using zc hl⟩
 · intro ed hed s u v hstate heds ⟨hui,hur,hv⟩
   subst hv
   have hE:z4 K p idx ins =
    [(ins.1,z5 K idx,0,1,(p:ℤ) - (p:ℤ)*(p:ℤ)),
     (ins.1,z5 K idx+1,1,1,1 - (p:ℤ)),
     (z5 K idx+1,ins.2.1,1,1,0),
     (z5 K idx,z5 K idx,0,1,0),(z5 K idx,ins.2.1,1,1,0)]:=by
    rcases ins with ⟨si,di,ki⟩;simp only at hk;subst hk;rfl
   rw [hE] at hed
   simp only[List.mem_cons,List.not_mem_nil,or_false] at hed
   have h01:((0:ℤ):ZMod p) ≠ ((1:ℤ):ZMod p):=by
    rw [Int.cast_zero,Int.cast_one];exact zero_ne_one
   rcases hed with he | he | he | he | he <;> subst he
   · rcases hstate with ⟨rfl,rfl⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
     · cases n with
       | zero=>rw [z05] at hur;simp at hur
       | succ m =>
        right;left;refine ⟨rfl,m,Nat.lt_succ_self m,?_⟩
        have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
        have hd1:1 - (p:ℚ)^(m+2) ≠ 0:=by
         have:(1:ℚ) < (p:ℚ)^(m+2):=one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by omega)
         linarith
        have hd2:1 - (p:ℚ)^(m+3) ≠ 0:=by
         have:(1:ℚ) < (p:ℚ)^(m+3):=one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by omega)
         linarith
        have hdz:dStep p 0 (zCode p (m+1))=(p:ℚ)^m/(1 - (p:ℚ)^(m+2)):=by
         simp only[dStep,zCode,Int.cast_zero,sub_zero,pow_succ];field_simp [hp0]
        have hden:((p:ℚ) - (p:ℚ)*(p:ℚ))*(p:ℚ) *
         ((p:ℚ)^m/(1 - (p:ℚ)^(m+2)))+1 =
         (1 - (p:ℚ)^(m+3))/(1 - (p:ℚ)^(m+2)):=by
         field_simp [hd1]
         rw [show (p:ℚ)^(m+3)=(p:ℚ)^m*(p:ℚ)^3 by rw [pow_add],
          show (p:ℚ)^(m+2)=(p:ℚ)^m*(p:ℚ)^2 by rw [pow_add]]
         ring
        rw [hdz]
        simp only[mStep,Int.cast_one,Int.cast_sub,Int.cast_mul,Int.cast_natCast,one_mul]
        rw [hden];field_simp [hd1,hd2]
     · exact absurd heds h1
     · exact absurd heds h1'
   · rcases hstate with ⟨rfl,rfl⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
     · cases n with
       | zero =>
        right;right;refine ⟨rfl,rfl,?_⟩
        have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
        have hd1:1 - (p:ℚ) ≠ 0:=by
         have:(1:ℚ) < (p:ℚ):=by exact_mod_cast hp.out.one_lt
         linarith
        have hd2:1 - (p:ℚ)^2 ≠ 0:=by
         have:(1:ℚ) < (p:ℚ)^2:=one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by omega)
         linarith
        have hdz:dStep p 1 (zCode p 0)=1/(1 - (p:ℚ)):=by
         simp only[dStep,zCode,pow_zero,Int.cast_one];field_simp [hp0,hd1];ring
        have hden:(1 - (p:ℚ))*(p:ℚ)*(1/(1 - (p:ℚ)))+1=1+(p:ℚ):=by
         field_simp [hd1];ring
        rw [hdz];simp only[mStep,Int.cast_sub,Int.cast_one,Int.cast_natCast,one_mul]
        rw [hden];field_simp [hd1,hd2];ring
       | succ m=>rw [z05] at hur;simp at hur
     · exact absurd heds h1
     · exact absurd heds h1'
   · rcases hstate with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,rfl,rfl⟩
     · exact absurd heds.symm h1'
     · exact absurd heds.symm hbne
     · left;refine ⟨rfl,?_⟩
       have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
       have hd2:1 - (p:ℚ)^2 ≠ 0:=by
        have:(1:ℚ) < (p:ℚ)^2:=one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by omega)
        linarith
       simp only[mStep,dStep,zCode,Int.cast_one,one_mul,zero_mul,zero_add,div_one]
       field_simp [hp0,hd2];ring
   · rcases hstate with ⟨rfl,_⟩ | ⟨rfl,j,hj,rfl⟩ | ⟨rfl,_⟩
     · exact absurd heds.symm h1
     · obtain ⟨hi,hr⟩:=zQ (p:=p) (k:=n+2) (by omega)
       have hl:=zA (zq (p:=p) (k:=j) (e:=1) (by simp))
        hi (by rw [hr];exact one_ne_zero)
       simp only[hr,inv_one,mul_one,Int.cast_one] at hl
       cases j with
       | zero =>
        have:=zc hl
        rw [this] at hur;exact absurd hur.symm (by simpa using h01)
       | succ j' =>
        right;left;refine ⟨rfl,j',by omega,?_⟩
        have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
        simp only[dStep,mStep,Int.cast_zero,Int.cast_one,zero_mul,zero_add,one_mul,
         div_one,sub_zero,pow_succ]
        field_simp [hp0]
     · exact absurd heds.symm hbne.symm
   · rcases hstate with ⟨rfl,_⟩ | ⟨rfl,j,hj,rfl⟩ | ⟨rfl,_⟩
     · exact absurd heds.symm h1
     · obtain ⟨hi,hr⟩:=zQ (p:=p) (k:=n+2) (by omega)
       have hl:=zA (zq (p:=p) (k:=j) (e:=1) (by simp))
        hi (by rw [hr];exact one_ne_zero)
       simp only[hr,inv_one,mul_one,Int.cast_one] at hl
       cases j with
       | zero =>
        left;refine ⟨rfl,?_⟩
        have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
        have hd:1 - (p:ℚ)^(n+2) ≠ 0:=by
         have:(1:ℚ) < (p:ℚ)^(n+2):=one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by omega)
         linarith
        simp only[dStep,mStep,zCode,pow_zero,Int.cast_one,Int.cast_zero,zero_mul,
         zero_add,one_mul,div_one,pow_succ]
        have hd':1 - (p:ℚ)^n*(p:ℚ)^2 ≠ 0:=by
         rwa [show (p:ℚ)^n*(p:ℚ)^2=(p:ℚ)^(n+2) by rw [← pow_add]]
        field_simp [hp0,hd'];ring
       | succ j' =>
        have:=z8 (Nat.succ_pos j') hl
        rw [this] at hur;exact absurd hur (by simpa using h01)
     · exact absurd heds.symm hbne.symm
lemma z2d (m:ℕ) :
 mStep p 1 ((p:ℤ) - (p:ℤ)*(p:ℤ)) (dStep p 0 (zCode p (m+1))) =
  (p:ℚ)^m/(1 - (p:ℚ)^(m+3)):=by
 have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
 have hd1:1 - (p:ℚ)^(m+2) ≠ 0:=by
  have:(1:ℚ) < (p:ℚ)^(m+2):=one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by omega)
  linarith
 have hd2:1 - (p:ℚ)^(m+3) ≠ 0:=by
  have:(1:ℚ) < (p:ℚ)^(m+3):=one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by omega)
  linarith
 have hden:((p:ℚ) - (p:ℚ)*(p:ℚ))*(p:ℚ)*((p:ℚ)^m/(1 - (p:ℚ)^(m+2)))+1 =
  (1 - (p:ℚ)^(m+3))/(1 - (p:ℚ)^(m+2)):=by
  field_simp [hd1]
  rw [show (p:ℚ)^(m+3)=(p:ℚ)^m*(p:ℚ)^3 by rw [pow_add],
   show (p:ℚ)^(m+2)=(p:ℚ)^m*(p:ℚ)^2 by rw [pow_add]]
  ring
 have hdz:dStep p 0 (zCode p (m+1))=(p:ℚ)^m/(1 - (p:ℚ)^(m+2)):=by
  simp only[dStep,zCode,Int.cast_zero,sub_zero,pow_succ];field_simp [hp0]
 rw [hdz];simp only[mStep,Int.cast_one,Int.cast_sub,Int.cast_mul,Int.cast_natCast,one_mul]
 rw [hden];field_simp [hd1,hd2]
lemma zx (j:ℕ) (D:ℚ) :
 dStep p 0 ((p:ℚ)^(j+1)/D)=(p:ℚ)^j/D:=by
 have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
 simp only[dStep,Int.cast_zero,sub_zero,pow_succ]
 field_simp [hp0]
lemma zp (k:ℕ) (hk:1 ≤ k) :
 dStep p 1 (1/(1 - (p:ℚ)^k))=zCode p (k - 1):=by
 have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
 have hd:1 - (p:ℚ)^k ≠ 0:=by
  have:(1:ℚ) < (p:ℚ)^k:=one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by omega)
  linarith
 simp only[dStep,zCode,Int.cast_one,show k - 1+1=k by omega]
 have hpow:(p:ℚ)^k=(p:ℚ)^(k - 1)*(p:ℚ):=by
  rw [← pow_succ,show k - 1+1=k by omega]
 field_simp [hp0,hd];linarith [hpow]
def testInv (p d b n:ℕ) (s:ℕ) (u:ℚ):Prop:=
 ∃ j:ℕ,1 ≤ j ∧ j ≤ n ∧ s=b+j % d ∧ u=(p:ℚ)^(n - j)/(1 - (p:ℚ)^(n+1))
lemma z00 (n r:ℕ) (hr:r ≤ n) :
 zw p (n - r) 1 ((p:ℚ)^(n - r)/(1 - (p:ℚ)^(n+1))):=by
 obtain ⟨hi,hres⟩:=zQ (p:=p) (k:=n+1) (by omega)
 simpa [hres] using zA (zq (p:=p) (k:=n - r) (e:=1)
  (by simp)) hi (by rw [hres];exact one_ne_zero)
lemma z0Q (n r:ℕ) (hr:r ≤ n) :
 zV p ((p:ℚ)^(n - r)/(1 - (p:ℚ)^(n+1))):=by
 have hl:=z00 (p:=p) n r hr
 by_cases h:r=n
 · subst h;rw [Nat.sub_self] at hl
   exact ⟨by simpa using zb hl,1,by simp [inDelta],by simpa using zc hl⟩
 · exact ⟨zb hl,0,by simp [inDelta],by simpa using z8 (by omega) hl⟩
lemma z35 {K idx:ℕ} {ins:zD} (hk:ins.2.2=1) (hsrc:ins.1 < K) (n:ℕ) :
 (∀ s u,testInv p 2 (z5 K idx) n s u → zV p u) ∧
 (∀ ed ∈ z4 K p idx ins,∀ s u v,
  ((s=ins.1 ∧ u=zCode p n) ∨ testInv p 2 (z5 K idx) n s u) →
  ed.1=s → edgeLocalStep p ed u v →
  (ed.2.1=ins.2.1 ∧ n % 2=0 ∧ v=zCode p n) ∨ testInv p 2 (z5 K idx) n ed.2.1 v):=by
 set b:=z5 K idx
 have hs0:ins.1 ≠ b:=by simp [b,z5];omega
 have hs1:ins.1 ≠ b+1:=by simp [b,z5];omega
 have hE:z4 K p idx ins =
  [(ins.1,b+1,0,1,0),(b,b+1,0,1,0),(b+1,b,0,1,0),
   (b,ins.2.1,1,1,0),(ins.1,ins.2.1,1,1,0)]:=by
  rcases ins with ⟨si,di,ki⟩;simp only at hk;subst hk;rfl
 have h01:((0:ℤ):ZMod p) ≠ ((1:ℤ):ZMod p):=by
  rw [Int.cast_zero,Int.cast_one];exact zero_ne_one
 refine ⟨fun _ _ ⟨j,_,hj,_,hu⟩=>hu ▸ z0Q n j hj,?_⟩
 intro ed hed s u v hstate heds ⟨_,hur,hv⟩
 subst hv
 rw [hE] at hed
 simp only[List.mem_cons,List.not_mem_nil,or_false] at hed
 have hmid:∀ x,mStep p 1 0 x=x:=fun x=>by simp [mStep]
 rcases hed with rfl | rfl | rfl | rfl | rfl
 · simp only[hmid];rcases hstate with ⟨rfl,rfl⟩ | ⟨_,_,_,hs,_⟩
   · cases n with
     | zero=>rw [z05] at hur;simp at hur
     | succ m =>
      right;refine ⟨1,le_rfl,Nat.succ_pos m,rfl,?_⟩
      simpa [zCode] using zx (p:=p) m (1 - (p:ℚ)^(m+2))
   · omega
 · rcases hstate with ⟨rfl,_⟩ | ⟨j,hj1,hjn,hs,rfl⟩
   · exact absurd heds hs0.symm
   · simp only[hmid];have hl:=z00 (p:=p) n j hjn
     by_cases hEq:j=n
     · subst hEq;rw [Nat.sub_self] at hl hur;rw [zc hl] at hur
       exact absurd hur.symm (by simpa using h01)
     · right;refine ⟨j+1,by omega,by omega,by omega,?_⟩
       rw [show n - j=(n - (j+1))+1 by omega];exact zx _ _
 · rcases hstate with ⟨rfl,_⟩ | ⟨j,hj1,hjn,hs,rfl⟩
   · exact absurd heds hs1.symm
   · simp only[hmid];have hl:=z00 (p:=p) n j hjn
     by_cases hEq:j=n
     · subst hEq;rw [Nat.sub_self] at hl hur;rw [zc hl] at hur
       exact absurd hur.symm (by simpa using h01)
     · right;refine ⟨j+1,by omega,by omega,by omega,?_⟩
       rw [show n - j=(n - (j+1))+1 by omega];exact zx _ _
 · rcases hstate with ⟨rfl,_⟩ | ⟨j,hj1,hjn,hs,rfl⟩
   · exact absurd heds hs0.symm
   · simp only[hmid];have hl:=z00 (p:=p) n j hjn
     by_cases hEq:j=n
     · subst hEq;left;refine ⟨trivial,by omega,?_⟩
       rw [Nat.sub_self,pow_zero]
       simpa using zp (p:=p) (j+1) (Nat.succ_pos j)
     · rw [z8 (by omega) hl] at hur
       exact absurd hur (by simpa using h01)
 · rcases hstate with ⟨rfl,rfl⟩ | ⟨_,_,_,hs,_⟩
   · simp only[hmid];cases n with
     | zero =>
      left;refine ⟨trivial,by simp,?_⟩
      simpa [zCode] using zp (p:=p) 1 le_rfl
     | succ m=>rw [z05] at hur;simp at hur
   · omega
lemma z34 {K idx:ℕ} {ins:zD} (hk:ins.2.2=2) (hsrc:ins.1 < K) (n:ℕ) :
 (∀ s u,testInv p 3 (z5 K idx) n s u → zV p u) ∧
 (∀ ed ∈ z4 K p idx ins,∀ s u v,
  ((s=ins.1 ∧ u=zCode p n) ∨ testInv p 3 (z5 K idx) n s u) →
  ed.1=s → edgeLocalStep p ed u v →
  (ed.2.1=ins.2.1 ∧ n % 3 < 2 ∧ v=zCode p n) ∨ testInv p 3 (z5 K idx) n ed.2.1 v):=by
 set b:=z5 K idx
 have hs0:ins.1 ≠ b:=by simp [b,z5];omega
 have hs1:ins.1 ≠ b+1:=by simp [b,z5];omega
 have hs2:ins.1 ≠ b+2:=by simp [b,z5];omega
 have hE:z4 K p idx ins =
  [(ins.1,b+1,0,1,0),(b,b+1,0,1,0),(b+1,b+2,0,1,0),(b+2,b,0,1,0),
   (ins.1,ins.2.1,1,1,0),(b,ins.2.1,1,1,0),(b+1,ins.2.1,1,1,0)]:=by
  rcases ins with ⟨si,di,ki⟩;simp only at hk;subst hk;rfl
 have h01:((0:ℤ):ZMod p) ≠ ((1:ℤ):ZMod p):=by
  rw [Int.cast_zero,Int.cast_one];exact zero_ne_one
 refine ⟨fun _ _ ⟨j,_,hj,_,hu⟩=>hu ▸ z0Q n j hj,?_⟩
 intro ed hed s u v hstate heds ⟨_,hur,hv⟩
 subst hv
 rw [hE] at hed
 simp only[List.mem_cons,List.not_mem_nil,or_false] at hed
 have hmid:∀ x,mStep p 1 0 x=x:=fun x=>by simp [mStep]
 rcases hed with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only[hmid]
 · rcases hstate with ⟨rfl,rfl⟩ | ⟨_,_,_,hs,_⟩
   · cases n with
     | zero=>rw [z05] at hur;simp at hur
     | succ m =>
      right;refine ⟨1,le_rfl,Nat.succ_pos m,rfl,?_⟩
      simpa [zCode] using zx (p:=p) m (1 - (p:ℚ)^(m+2))
   · omega
 · rcases hstate with ⟨rfl,_⟩ | ⟨j,hj1,hjn,hs,rfl⟩
   · exact absurd heds hs0.symm
   · have hl:=z00 (p:=p) n j hjn
     by_cases hEq:j=n
     · subst hEq;rw [Nat.sub_self] at hl hur;rw [zc hl] at hur
       exact absurd hur.symm (by simpa using h01)
     · right;refine ⟨j+1,by omega,by omega,by omega,?_⟩
       rw [show n - j=(n - (j+1))+1 by omega];exact zx _ _
 · rcases hstate with ⟨rfl,_⟩ | ⟨j,hj1,hjn,hs,rfl⟩
   · exact absurd heds hs1.symm
   · have hl:=z00 (p:=p) n j hjn
     by_cases hEq:j=n
     · subst hEq;rw [Nat.sub_self] at hl hur;rw [zc hl] at hur
       exact absurd hur.symm (by simpa using h01)
     · right;refine ⟨j+1,by omega,by omega,by omega,?_⟩
       rw [show n - j=(n - (j+1))+1 by omega];exact zx _ _
 · rcases hstate with ⟨rfl,_⟩ | ⟨j,hj1,hjn,hs,rfl⟩
   · exact absurd heds hs2.symm
   · have hl:=z00 (p:=p) n j hjn
     by_cases hEq:j=n
     · subst hEq;rw [Nat.sub_self] at hl hur;rw [zc hl] at hur
       exact absurd hur.symm (by simpa using h01)
     · right;refine ⟨j+1,by omega,by omega,by omega,?_⟩
       rw [show n - j=(n - (j+1))+1 by omega];exact zx _ _
 · rcases hstate with ⟨rfl,rfl⟩ | ⟨_,_,_,hs,_⟩
   · cases n with
     | zero =>
      left;refine ⟨trivial,by simp,?_⟩
      simpa [zCode] using zp (p:=p) 1 le_rfl
     | succ m=>rw [z05] at hur;simp at hur
   · omega
 · rcases hstate with ⟨rfl,_⟩ | ⟨j,hj1,hjn,hs,rfl⟩
   · exact absurd heds hs0.symm
   · have hl:=z00 (p:=p) n j hjn
     by_cases hEq:j=n
     · subst hEq;left;refine ⟨trivial,by omega,?_⟩
       rw [Nat.sub_self,pow_zero]
       simpa using zp (p:=p) (j+1) (Nat.succ_pos j)
     · rw [z8 (by omega) hl] at hur
       exact absurd hur (by simpa using h01)
 · rcases hstate with ⟨rfl,_⟩ | ⟨j,hj1,hjn,hs,rfl⟩
   · exact absurd heds hs1.symm
   · have hl:=z00 (p:=p) n j hjn
     by_cases hEq:j=n
     · subst hEq;left;refine ⟨trivial,by omega,?_⟩
       rw [Nat.sub_self,pow_zero]
       simpa using zp (p:=p) (j+1) (Nat.succ_pos j)
     · rw [z8 (by omega) hl] at hur
       exact absurd hur (by simpa using h01)
end Modules
section StageHelpers
variable {p:ℕ} [hp:Fact p.Prime]
def za (u v:ℕ) (e a c:ℤ):List Edge:=
 [(u,u,0,1,0),(u,v,e,a,c)]
lemma zN {z rem:ℚ} {k:ℕ} {e:ℤ}
 (he:(e:ZMod p) ≠ 0) (hk:1 ≤ k) (hrem:dvdPow p (k+1) rem)
 (heDelta:inDelta e)
 (hz:(p:ℚ)*z=(p:ℚ)^k*(e:ℚ)+rem) (s:ℕ) (hs:s ≤ k - 1) :
 zV p ((dStep p 0)^[s] z):=by
 obtain ⟨hi,hr⟩:=z2n he hk hrem hz s hs
 rcases hr with h0 | h1
 · exact ⟨hi,0,by simp [inDelta],by simpa using h0⟩
 · exact ⟨hi,e,heDelta,h1⟩
lemma z1t {u v:ℕ} {e a c:ℤ} {z rem:ℚ} {k:ℕ}
 (he:(e:ZMod p) ≠ 0) (hk:1 ≤ k) (hrem:dvdPow p (k+1) rem)
 (huv:u ≠ v) (hz:(p:ℚ)*z=(p:ℚ)^k*(e:ℚ)+rem)
 {ed:Edge} (hed:ed ∈ za u v e a c)
 {s:ℕ} (hs:s ≤ k - 1) {w:ℚ}
 (hstep:edgeLocalStep p ed ((dStep p 0)^[s] z) w) :
 (ed.2.1=u ∧ s+1 ≤ k - 1 ∧ w=(dStep p 0)^[s+1] z) ∨
 (ed.2.1=v ∧ s=k - 1 ∧ w=mStep p a c (dStep p e ((dStep p 0)^[k - 1] z))):=by
 have hmid:∀ x,mStep p 1 0 x=x:=fun x=>by simp [mStep]
 have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
 have hlead:zw p (k - 1) (e:ZMod p) z:=by
  rcases hrem with ⟨t,ht,rfl⟩
  refine ⟨(e:ℚ)+(p:ℚ)*t,zL (zf e) (zr (z2 p) ht),
   by rw [z0g (zf e) (zr (z2 p) ht),
    z0j (z2 p) ht,res_intCast,res_natCast,ZMod.natCast_self,
    zero_mul,add_zero],he,?_⟩
  apply mul_left_cancel₀ hp0
  rw [hz,← mul_assoc,← pow_succ',show k - 1+1=k by omega,pow_succ];ring
 have hcur:=zd hlead hs
 simp only[za,List.mem_cons,List.not_mem_nil,or_false] at hed
 rcases hstep with ⟨_,hres,rfl⟩
 rcases hed with rfl | rfl
 · by_cases hEq:s=k - 1
   · subst hEq;rw [Nat.sub_self] at hcur;rw [zc hcur] at hres
     exact absurd hres (by simpa using he)
   · left;refine ⟨rfl,by omega,?_⟩
     simp [hmid,Function.iterate_succ_apply']
 · by_cases hEq:s=k - 1
   · subst hEq;exact Or.inr ⟨rfl,rfl,rfl⟩
   · rw [z8 (by omega) hcur] at hres
     exact absurd hres.symm he
lemma z0I {z rem:ℚ} {k:ℕ} {e:ℤ}
 (he:(e:ZMod p) ≠ 0) (hk:1 ≤ k) (hrem:dvdPow p (k+1) rem)
 (hz:(p:ℚ)*z=(p:ℚ)^k*(e:ℚ)+rem) :
 zw p (k - 1) (e:ZMod p) z:=by
 have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
 rcases hrem with ⟨t,ht,rfl⟩
 refine ⟨(e:ℚ)+(p:ℚ)*t,zL (zf e) (zr (z2 p) ht),
  by rw [z0g (zf e) (zr (z2 p) ht),
   z0j (z2 p) ht,res_intCast,res_natCast,ZMod.natCast_self,
   zero_mul,add_zero],he,?_⟩
 apply mul_left_cancel₀ hp0
 rw [hz,← mul_assoc,← pow_succ',show k - 1+1=k by omega,pow_succ];ring
lemma z0b {z rem:ℚ} {k:ℕ} {e:ℤ} (hk:1 ≤ k)
 (hz:(p:ℚ)*z=(p:ℚ)^k*(e:ℚ)+rem) :
 (p:ℚ)*dStep p e ((dStep p 0)^[k - 1] z)=rem/(p:ℚ)^k:=by
 have hp0:(p:ℚ)^k ≠ 0:=pow_ne_zero k (by exact_mod_cast hp.out.ne_zero)
 rw [z0Y hk,hz]
 field_simp [hp0];ring
lemma zB {k m:ℕ} {rem:ℚ} (hkm:k ≤ m) (hrem:dvdPow p m rem) :
 dvdPow p (m - k) (rem/(p:ℚ)^k):=by
 have hp0:(p:ℚ)^k ≠ 0:=pow_ne_zero k (by exact_mod_cast hp.out.ne_zero)
 rcases hrem with ⟨u,hu,rfl⟩
 refine ⟨u,hu,?_⟩
 have heq:(p:ℚ)^m=(p:ℚ)^k*(p:ℚ)^(m - k):=by
  rw [← pow_add,Nat.add_sub_of_le hkm]
 rw [heq];field_simp [hp0]
lemma z13 (Q k:ℕ) (hQ:1 ≤ Q) (hk:1 ≤ k) :
 let H:ℚ:=∑ j ∈ Finset.range k,(p:ℚ)^(j*Q)
 let τ0:ℚ:=(p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^(k*Q))
 (τ0 - ∑ j ∈ Finset.range k,(p:ℚ)^((j+1)*Q))/(p:ℚ)^(k*Q) =
  (p:ℚ)^Q*(H+1)/(1 - (p:ℚ)^Q - (p:ℚ)^(k*Q)):=by
 intro H τ0
 have hp0:(p:ℚ)^(k*Q) ≠ 0:=pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
 have hS:∑ j ∈ Finset.range k,(p:ℚ)^((j+1)*Q)=(p:ℚ)^Q*H:=by
  simp only[H,Finset.mul_sum];refine Finset.sum_congr rfl fun j _=>?_
  rw [← pow_add];congr 1;ring
 have hH:(1 - (p:ℚ)^Q)*H=1 - (p:ℚ)^(k*Q):=by
  have hg:=geom_sum_mul ((p:ℚ)^Q) k
  have hrew:H=∑ j ∈ Finset.range k,((p:ℚ)^Q)^j:=by
   simp only[H];refine Finset.sum_congr rfl fun j _=>by rw [← pow_mul,mul_comm]
  rw [hrew]
  have:((p:ℚ)^Q)^k=(p:ℚ)^(k*Q):=by rw [← pow_mul,mul_comm]
  linarith [hg,this]
 have hD:1 - (p:ℚ)^Q - (p:ℚ)^(k*Q) ≠ 0:=by
  have h1:(1:ℚ) < (p:ℚ)^Q:=one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by omega)
  have h2:(1:ℚ) < (p:ℚ)^(k*Q):=
   one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by nlinarith)
  linarith
 simp only[τ0]
 rw [hS]
 field_simp [hp0,hD]
 linear_combination (p:ℚ)^Q*(-hH)
lemma z1m (a k:ℕ) (hk:2 ≤ k) :
 let Q:=a+1
 let H:ℚ:=∑ j ∈ Finset.range k,(p:ℚ)^(j*Q)
 let zk:ℚ:=(p:ℚ)^Q*(H+1)/(1 - (p:ℚ)^Q - (p:ℚ)^(k*Q))/(p:ℚ)
 let w:ℚ:=mStep p 1 1 zk
 (p:ℚ)*w=(p:ℚ)^Q*(H+1)/H ∧
 intAt p H ∧ res p H=1 ∧
 -(dStep p 2 ((dStep p 0)^[Q - 1] w))=XCode p a ((k - 1)*Q - 1):=by
 intro Q H zk w
 have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
 have hQ:1 ≤ Q:=Nat.succ_pos a
 have hH_geom:(1 - (p:ℚ)^Q)*H=1 - (p:ℚ)^(k*Q):=by
  have hg:=geom_sum_mul ((p:ℚ)^Q) k
  have hrew:H=∑ j ∈ Finset.range k,((p:ℚ)^Q)^j:=by
   simp only[H];refine Finset.sum_congr rfl fun j _=>by rw [← pow_mul,mul_comm]
  rw [hrew]
  have:((p:ℚ)^Q)^k=(p:ℚ)^(k*Q):=by rw [← pow_mul,mul_comm]
  linarith [hg,this]
 have hH_tail:H=1+∑ j ∈ Finset.range (k - 1),(p:ℚ)^((j+1)*Q):=by
  have hk':k=(k - 1)+1:=by omega
  conv_lhs=>simp only[H];rw [hk',Finset.sum_range_succ']
  simp [add_comm]
 have hHi:intAt p H:=by
  rw [hH_tail]
  refine zL zn ?_
  exact Finset.sum_induction _ (intAt p) (fun _ _=>zL) z0r
   fun j _=>zF (z2 p) _
 have hHr:res p H=1:=by
  rw [hH_tail]
  have hsum_d:dvdPow p Q (∑ j ∈ Finset.range (k - 1),(p:ℚ)^((j+1)*Q)):=
   Finset.sum_induction _ (dvdPow p Q) (fun _ _=>zh) ⟨0,z0r,by ring⟩
    fun j _=>z3 (by nlinarith)
  rw [z0g zn (zW hsum_d),res_one,
   zi hQ hsum_d,add_zero]
 have hHne:H ≠ 0:=fun h0=>by rw [h0,res_zero] at hHr;exact zero_ne_one hHr
 have hDne:1 - (p:ℚ)^Q - (p:ℚ)^(k*Q) ≠ 0:=by
  have h1:(1:ℚ) < (p:ℚ)^Q:=one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by omega)
  have h2:(1:ℚ) < (p:ℚ)^(k*Q):=
   one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by nlinarith)
  linarith
 have hDsum:1 - (p:ℚ)^Q - (p:ℚ)^(k*Q)+(p:ℚ)^Q*(H+1)=H:=by
  linear_combination -hH_geom
 have hpw:(p:ℚ)*w=(p:ℚ)^Q*(H+1)/H:=by
  simp only[w,mStep,zk,Int.cast_one,one_mul]
  have hzk:(p:ℚ)*((p:ℚ)^Q*(H+1)/(1 - (p:ℚ)^Q - (p:ℚ)^(k*Q))/(p:ℚ)) =
   (p:ℚ)^Q*(H+1)/(1 - (p:ℚ)^Q - (p:ℚ)^(k*Q)):=by field_simp [hp0]
  rw [hzk]
  have hden_eq:(p:ℚ)^Q*(H+1)/(1 - (p:ℚ)^Q - (p:ℚ)^(k*Q))+1 =
   H/(1 - (p:ℚ)^Q - (p:ℚ)^(k*Q)):=by field_simp [hDne];linarith [hDsum]
  have hmul_eq:(p:ℚ)*((p:ℚ)^Q*(H+1)/(1 - (p:ℚ)^Q - (p:ℚ)^(k*Q))/(p:ℚ)) =
   (p:ℚ)^Q*(H+1)/(1 - (p:ℚ)^Q - (p:ℚ)^(k*Q)):=hzk
  rw [hden_eq];field_simp [hDne,hHne]
 refine ⟨hpw,hHi,hHr,?_⟩
 have hmark:=z0Y (p:=p) (z:=w) (k:=Q) (e:=2) hQ
 rw [hpw] at hmark
 have hpx:(p:ℚ)*-(dStep p 2 ((dStep p 0)^[Q - 1] w))=(H - 1)/H:=by
  have hpQ:(p:ℚ)^Q ≠ 0:=pow_ne_zero Q hp0
  calc (p:ℚ)*-(dStep p 2 ((dStep p 0)^[Q - 1] w))
   = -((p:ℚ)*dStep p 2 ((dStep p 0)^[Q - 1] w)):=by ring
   _ = -((p:ℚ)^Q*(H+1)/H/(p:ℚ)^Q - 2):=by rw [hmark];norm_num
   _=(H - 1)/H:=by field_simp [hpQ,hHne];ring
 have h1Q:1 - (p:ℚ)^Q ≠ 0:=by
  have:(1:ℚ) < (p:ℚ)^Q:=one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by omega)
  linarith
 have h1kQ:1 - (p:ℚ)^(k*Q) ≠ 0:=by
  have:(1:ℚ) < (p:ℚ)^(k*Q):=
   one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by nlinarith)
  linarith
 have hH_sub:H - 1=(p:ℚ)^Q*(1 - (p:ℚ)^((k - 1)*Q))/(1 - (p:ℚ)^Q):=by
  rw [eq_div_iff h1Q]
  have hpow:(p:ℚ)^Q*(p:ℚ)^((k - 1)*Q)=(p:ℚ)^(k*Q):=by
   rw [← pow_add];congr 1
   have:Q+(k - 1)*Q=k*Q:=by
    calc Q+(k - 1)*Q=(1+(k - 1))*Q:=by ring
     _=k*Q:=by rw [show 1+(k - 1)=k by omega]
   exact this
  linear_combination hH_geom+hpow
 have hx_eq:XCode p a ((k - 1)*Q - 1)=(H - 1)/((p:ℚ)*H):=by
  have hsub1:(k - 1)*Q - 1+1=(k - 1)*Q:=Nat.sub_add_cancel (by
   have:=Nat.mul_le_mul_right Q (show 1 ≤ k - 1 by omega);omega)
  have hadd2:a+((k - 1)*Q - 1)+2=k*Q:=by
   have h1:a+((k - 1)*Q - 1)+2=Q+((k - 1)*Q - 1+1):=by simp only[Q];omega
   rw [h1,hsub1]
   calc Q+(k - 1)*Q=(1+(k - 1))*Q:=by ring
    _=k*Q:=by rw [show 1+(k - 1)=k by omega]
  simp only[XCode];rw [hsub1,hadd2]
  have hpa:(p:ℚ)*(p:ℚ)^a=(p:ℚ)^Q:=by rw [← pow_succ']
  field_simp [hp0,hHne,h1kQ]
  have hmul:(p:ℚ)^Q*(1 - (p:ℚ)^((k - 1)*Q))=(H - 1)*(1 - (p:ℚ)^Q):=by
   rw [hH_sub];field_simp [h1Q]
  calc (p:ℚ)^a*(1 - (p:ℚ)^((k - 1)*Q))*H*(p:ℚ)
   = ((p:ℚ)*(p:ℚ)^a)*(1 - (p:ℚ)^((k - 1)*Q))*H:=by ring
   _=(p:ℚ)^Q*(1 - (p:ℚ)^((k - 1)*Q))*H:=by rw [hpa]
   _=(H - 1)*((1 - (p:ℚ)^Q)*H):=by rw [hmul];ring
   _=(1 - (p:ℚ)^(k*Q))*(H - 1):=by rw [hH_geom];ring
 rw [hx_eq]
 apply mul_left_cancel₀ hp0
 rw [hpx];field_simp [hp0,hHne]
lemma z0L (z:ℚ):mStep p (-1) 1 z=mStep p 1 (-1) (-z):=by
 simp [mStep]
lemma z2N {z:ℚ} (hz:intAt p z) :
 mStep p (-1) 2 z=mStep p 1 (-1) (mStep p 1 (-1) (-z)):=by
 have h1:(p:ℚ)*z+1 ≠ 0:=by
  intro h0
  have hr:res p ((p:ℚ)*z+1)=1:=by
   rw [z0g (zr (z2 p) hz) zn,res_one,
    z0j (z2 p) hz,res_natCast,ZMod.natCast_self,zero_mul,zero_add]
  rw [h0,res_zero] at hr;exact zero_ne_one hr
 have h2:(2:ℚ)*(p:ℚ)*z+1 ≠ 0:=by
  intro h0
  have hi:=zr (zr (z2 (p:=p) 2) (z2 p)) hz
  have hr:res p ((2:ℚ)*(p:ℚ)*z+1)=1:=by
   rw [show (2:ℚ)*(p:ℚ)*z=((2:ℕ):ℚ)*(p:ℚ)*z by norm_num]
   rw [z0g hi zn,res_one,
    z0j (zr (z2 2) (z2 p)) hz,
    z0j (z2 2) (z2 p),
    show res p (p:ℚ)=0 from by rw [res_natCast,ZMod.natCast_self],
    mul_zero,zero_mul,zero_add]
  rw [h0,res_zero] at hr;exact zero_ne_one hr
 simp only[mStep,Int.cast_neg,Int.cast_one,Int.cast_ofNat,one_mul,neg_mul]
 have h1' : -((p:ℚ)*-z)+1 ≠ 0:=by intro he;apply h1;linarith
 rw [div_div,show (-((p:ℚ)*-z)+1)*(-((p:ℚ)*(-z/(-((p:ℚ)*-z)+1)))+1) =
  2*(p:ℚ)*z+1 by field_simp [h1'];ring]
lemma mStep_T2_eq {z:ℚ} (hz:intAt p z) :
 mStep p 1 (-2) z=mStep p 1 (-1) (mStep p 1 (-1) z):=by
 have h1:1 - (p:ℚ)*z ≠ 0:=by
  intro h0
  have hr:res p (1 - (p:ℚ)*z)=1:=by
   rw [z0D zn (zr (z2 p) hz),res_one,
    z0j (z2 p) hz,res_natCast,ZMod.natCast_self,zero_mul,sub_zero]
  rw [h0,res_zero] at hr;exact zero_ne_one hr
 have h2 : -(2*(p:ℚ)*z)+1 ≠ 0:=by
  intro h0
  have hi:=zr (zr (z2 (p:=p) 2) (z2 p)) hz
  have hr:res p (-(2*(p:ℚ)*z)+1)=1:=by
   rw [show (2:ℚ)*(p:ℚ)*z=((2:ℕ):ℚ)*(p:ℚ)*z by norm_num]
   rw [z0g (z18 hi) zn,res_one,z38,
    z0j (zr (z2 2) (z2 p)) hz,
    z0j (z2 2) (z2 p),
    show res p (p:ℚ)=0 from by rw [res_natCast,ZMod.natCast_self],
    mul_zero,zero_mul,neg_zero,zero_add]
  rw [h0,res_zero] at hr;exact zero_ne_one hr
 simp only[mStep,Int.cast_neg,Int.cast_one,Int.cast_ofNat,one_mul,neg_mul]
 have h1' : -((p:ℚ)*z)+1 ≠ 0:=by intro he;apply h1;linarith
 rw [div_div,show (-((p:ℚ)*z)+1)*(-((p:ℚ)*(z/(-((p:ℚ)*z)+1)))+1) =
  -(2*(p:ℚ)*z)+1 by field_simp [h1'];ring]
lemma z32 {c:ℤ} {z:ℚ} (hz:zV p z) :
 zV p (mStep p 1 c z):=by
 rcases hz with ⟨hi,d,hd,hr⟩
 exact ⟨z1j 1 c hi,d,hd,by rw [z2z 1 c hi,Int.cast_one,one_mul,hr]⟩
lemma z16 {Q d:ℕ} (hQ:1 ≤ Q) (hd0:1 ≤ d) (hdQ:d < Q)
 (hp7:7 ≤ p) {τ5:ℚ}
 (hτ5:dvdPow p (Q+d) (τ5 - (2*(p:ℚ)^d+(p:ℚ)^Q))) :
 let w:ℚ:=mStep p 1 1 (τ5/(p:ℚ))
 let Tx:ℚ:=mStep p (-1) 1 (dStep p 2 ((dStep p 0)^[d - 1] w))
 (zw p (d - 1) 4 Tx ∧ 2*d < Q) ∨
 (zw p (d - 1) 3 Tx ∧ 2*d=Q) ∨
 (zw p (Q - d - 1) (-1) Tx ∧ Q < 2*d):=by
 intro w Tx
 have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
 set u:ℚ:=τ5 - (2*(p:ℚ)^d+(p:ℚ)^Q)
 have hτ5_eq:τ5=2*(p:ℚ)^d+(p:ℚ)^Q+u:=by simp [u]
 have hτ5_dvd:dvdPow p d τ5:=by
  rw [hτ5_eq]
  exact zh (zh (by rw [mul_comm (2:ℚ)];exact zj (zv d) (z2 2))
   (z3 hdQ.le)) (dvdPow_mono (by omega) hτ5)
 have hden_i:intAt p (1+τ5):=zL zn (zW hτ5_dvd)
 have hden_r:res p (1+τ5)=1:=by
  rw [z0g zn (zW hτ5_dvd),res_one,
   zi hd0 hτ5_dvd,add_zero]
 have hden_ne:1+τ5 ≠ 0:=fun h=>by rw [h,res_zero] at hden_r;exact zero_ne_one hden_r
 have hpw:(p:ℚ)*w=τ5/(1+τ5):=by
  have ht:(p:ℚ)*(τ5/(p:ℚ))=τ5:=mul_div_cancel₀ τ5 hp0
  simp only[w,mStep,Int.cast_one,one_mul,ht,add_comm]
  rw [show (p:ℚ)*(τ5/(p:ℚ)/(τ5+1))=((p:ℚ)*(τ5/(p:ℚ)))/(τ5+1) by ring,ht]
 set x:ℚ:=-(dStep p 2 ((dStep p 0)^[d - 1] w))
 have hpx:(p:ℚ)*x*(1+τ5) =
  4*(p:ℚ)^d+2*(p:ℚ)^Q - (p:ℚ)^(Q - d)+2*u - u/(p:ℚ)^d:=by
  have hmark:=z0Y (p:=p) (z:=w) (k:=d) (e:=2) hd0
  rw [hpw] at hmark
  have hpd0:(p:ℚ)^d ≠ 0:=pow_ne_zero d hp0
  have hQd:(p:ℚ)^Q/(p:ℚ)^d=(p:ℚ)^(Q - d):=by
   have:(p:ℚ)^Q=(p:ℚ)^d*(p:ℚ)^(Q - d):=by
    rw [← pow_add,Nat.add_sub_of_le hdQ.le]
   rw [this];field_simp [hpd0]
  have h1:(p:ℚ)*x=2 - τ5/(1+τ5)/(p:ℚ)^d:=by
   calc (p:ℚ)*x = -((p:ℚ)*dStep p 2 ((dStep p 0)^[d - 1] w)):=by simp [x]
    _=2 - τ5/(1+τ5)/(p:ℚ)^d:=by rw [hmark];ring
  rw [h1]
  calc (2 - τ5/(1+τ5)/(p:ℚ)^d)*(1+τ5)
   = 2*(1+τ5) - τ5/(p:ℚ)^d:=by field_simp [hden_ne,hpd0]
   _=2+2*(2*(p:ℚ)^d+(p:ℚ)^Q+u) -
    (2*(p:ℚ)^d+(p:ℚ)^Q+u)/(p:ℚ)^d:=by rw [hτ5_eq];ring
   _=4*(p:ℚ)^d+2*(p:ℚ)^Q - (p:ℚ)^Q/(p:ℚ)^d +
    2*u - u/(p:ℚ)^d:=by field_simp [hpd0];ring
   _=_:=by rw [hQd]
 have hrem_d:dvdPow p Q (2*u - u/(p:ℚ)^d):=by
  have h1:dvdPow p Q (2*u):=by
   rw [mul_comm (2:ℚ)]
   exact zj (dvdPow_mono (by omega) hτ5) (z2 2)
  have h2:dvdPow p Q (u/(p:ℚ)^d):=by
   have:=zB (k:=d) (m:=Q+d) (by omega) hτ5
   rwa [show Q+d - d=Q by omega] at this
  exact zE h1 h2
 have hTx_eq:Tx=mStep p 1 (-1) x:=by
  simp only[Tx,x,z0L]
 rw [hTx_eq]
 have hlift:∀ {k:ℕ} {r:ZMod p},1 ≤ k → zw p k r ((p:ℚ)*x*(1+τ5)) →
  zw p (k - 1) r (mStep p 1 (-1) x):=by
  intro k r hk hl
  have hdiv:=zA hl hden_i (by rw [hden_r];exact one_ne_zero)
  simp only[hden_r,inv_one,mul_one] at hdiv
  have hpx_l:zw p k r ((p:ℚ)*x):=by
   have:(p:ℚ)*x*(1+τ5)/(1+τ5)=(p:ℚ)*x:=by field_simp [hden_ne]
   rwa [this] at hdiv
  have hx_l:zw p (k - 1) r x:=by
   have:k=1+(k - 1):=by omega
   rw [this] at hpx_l
   have h:=z0E hpx_l
   have hp1:(p:ℚ)^1=(p:ℚ):=pow_one _
   rw [hp1,mul_div_cancel_left₀ x hp0] at h;exact h
  have hr_ne:((1:ℤ):ZMod p) ≠ 0:=by simp
  simpa using z29 (c:=-1) hr_ne hx_l
 have hrem_eq:(p:ℚ)*x*(1+τ5) =
  4*(p:ℚ)^d - (p:ℚ)^(Q - d)+(2*(p:ℚ)^Q+(2*u - u/(p:ℚ)^d)):=by
  rw [hpx];ring
 have htail_Q:dvdPow p Q (2*(p:ℚ)^Q+(2*u - u/(p:ℚ)^d)):=
  zh (by rw [mul_comm (2:ℚ)];exact zj (zv Q) (z2 2))
   hrem_d
 rcases lt_trichotomy (2*d) Q with hlt | heq | hgt
 · left;refine ⟨hlift hd0 ?_,hlt⟩
   rw [hrem_eq]
   have h1:=zq (p:=p) (k:=d) (e:=4)
    (zS (n:=4) (by omega) (by omega))
   have h2:dvdPow p (d+1) (-(p:ℚ)^(Q - d)+(2*(p:ℚ)^Q+(2*u - u/(p:ℚ)^d))):=
    zh (z0z (z3 (by omega))) (dvdPow_mono (by omega) htail_Q)
   simpa [mul_comm (4:ℚ),sub_eq_add_neg,add_assoc] using zZ h1 h2
 · right;left;refine ⟨hlift hd0 ?_,heq⟩
   rw [hrem_eq,show Q - d=d by omega]
   have h1:=zq (p:=p) (k:=d) (e:=3)
    (zS (n:=3) (by omega) (by omega))
   have hsum:4*(p:ℚ)^d - (p:ℚ)^d=(p:ℚ)^d*(3:ℚ):=by ring
   rw [hsum]
   simpa using zZ h1 (dvdPow_mono (by omega) htail_Q)
 · right;right;refine ⟨hlift (by omega) ?_,hgt⟩
   rw [hrem_eq]
   have hne:((-1:ℤ):ZMod p) ≠ 0:=by
    simp only[Int.cast_neg,Int.cast_one,neg_ne_zero];exact one_ne_zero
   have h1:=zq (p:=p) (k:=Q - d) (e:=-1) hne
   have h2:dvdPow p (Q - d+1) (4*(p:ℚ)^d+(2*(p:ℚ)^Q+(2*u - u/(p:ℚ)^d))):=
    zh (by rw [mul_comm (4:ℚ)];exact zj (z3 (by omega)) (z2 4))
     (dvdPow_mono (by omega) htail_Q)
   have hrew:4*(p:ℚ)^d - (p:ℚ)^(Q - d)+(2*(p:ℚ)^Q+(2*u - u/(p:ℚ)^d)) =
    (p:ℚ)^(Q - d)*(-1:ℚ) +
    (4*(p:ℚ)^d+(2*(p:ℚ)^Q+(2*u - u/(p:ℚ)^d))):=by ring
   rw [hrew];simpa using zZ h1 h2
end StageHelpers
section ModuleProofs
variable {p:ℕ} [hp:Fact p.Prime]
lemma z3u {u v:ℕ} {e a c:ℤ} {z rem:ℚ} {k:ℕ}
 (he:(e:ZMod p) ≠ 0) (hk:1 ≤ k) (hrem:dvdPow p (k+1) rem)
 (heD:inDelta e) (huv:u ≠ v)
 (hz:(p:ℚ)*z=(p:ℚ)^k*(e:ℚ)+rem) :
 (∀ s ≤ k - 1,zV p ((dStep p 0)^[s] z)) ∧
 (∀ s ≤ k - 1,∀ ed ∈ za u v e a c,∀ w,
  edgeLocalStep p ed ((dStep p 0)^[s] z) w →
  (ed.2.1=u ∧ s+1 ≤ k - 1 ∧ w=(dStep p 0)^[s+1] z) ∨
  (ed.2.1=v ∧ s=k - 1 ∧ w=mStep p a c (dStep p e ((dStep p 0)^[k - 1] z)))):=
 ⟨fun s hs=>zN he hk hrem heD hz s hs,
  fun _ hs _ hed _ hstep=>z1t he hk hrem huv hz hed hs hstep⟩
lemma z2s {u v:ℕ} {e a c r:ℤ} {z rem:ℚ} {k:ℕ}
 (hr:(r:ZMod p) ≠ 0) (hre:(r:ZMod p) ≠ (e:ZMod p))
 (he:(e:ZMod p) ≠ 0) (hk:1 ≤ k) (hrem:dvdPow p (k+1) rem)
 (hrD:inDelta r)
 (hz:(p:ℚ)*z=(p:ℚ)^k*(r:ℚ)+rem) :
 (∀ s ≤ k - 1,zV p ((dStep p 0)^[s] z)) ∧
 (∀ s ≤ k - 1,∀ ed ∈ za u v e a c,∀ w,
  edgeLocalStep p ed ((dStep p 0)^[s] z) w →
  ed.2.1=u ∧ s+1 ≤ k - 1 ∧ w=(dStep p 0)^[s+1] z):=by
 have hmid:∀ x,mStep p 1 0 x=x:=fun x=>by simp [mStep]
 have hlead:=z0I hr hk hrem hz
 refine ⟨fun s hs=>zN hr hk hrem hrD hz s hs,?_⟩
 intro s hs ed hed w ⟨_,hres,hv⟩
 subst hv
 have hcur:=zd hlead hs
 simp only[za,List.mem_cons,List.not_mem_nil,or_false] at hed
 rcases hed with rfl | rfl
 · by_cases hEq:s=k - 1
   · subst hEq;rw [Nat.sub_self] at hcur;rw [zc hcur] at hres
     exact absurd hres (by simpa using hr)
   · exact ⟨rfl,by omega,by simp [hmid,Function.iterate_succ_apply']⟩
 · by_cases hEq:s=k - 1
   · subst hEq;rw [Nat.sub_self] at hcur;rw [zc hcur] at hres
     exact absurd hres hre
   · rw [z8 (by omega) hcur] at hres
     exact absurd hres.symm he
lemma p_mul_div_pow (z:ℚ) (k:ℕ):(p:ℚ)*(z/(p:ℚ)^k)=((p:ℚ)*z)/(p:ℚ)^k:=by
 ring
lemma z0a (a m:ℕ) (hm:2 ≤ m) :
 let Q:=a+1
 let z:=mStep p 1 (-1) (XCode p a (m*Q - 1))
 (p:ℚ)*z=(p:ℚ)^Q+∑ j ∈ Finset.range (m - 1),(p:ℚ)^((j+2)*Q) ∧
 mStep p 1 1 (dStep p 1 ((dStep p 0)^[Q - 1] z))=XCode p a ((m - 1)*Q - 1) ∧
 dStep p 1 ((dStep p 0)^[Q - 1] z)=∑ j ∈ Finset.range (m - 1),(p:ℚ)^((j+1)*Q - 1):=by
 intro Q z
 have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
 have hQ:1 ≤ Q:=Nat.succ_pos a
 have hT:=z0G (p:=p) a m (by omega)
 have hz_eq:(p:ℚ)*z=∑ j ∈ Finset.range m,(p:ℚ)^((j+1)*Q):=by
  simp only[z];rw [hT,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _=>?_
  rw [← pow_succ',Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos j) hQ)]
 have hz_split:(p:ℚ)*z=(p:ℚ)^Q+∑ j ∈ Finset.range (m - 1),(p:ℚ)^((j+2)*Q):=by
  rw [hz_eq];conv_lhs=>rw [show m=(m - 1)+1 by omega]
  rw [Finset.sum_range_succ',add_comm];simp only[Nat.zero_add,one_mul]
 have hrem_eq:dStep p 1 ((dStep p 0)^[Q - 1] z) =
  ∑ j ∈ Finset.range (m - 1),(p:ℚ)^((j+1)*Q - 1):=by
  have ha:=z0b (p:=p) (z:=z) (k:=Q) (e:=1) hQ (by simpa using hz_split)
  apply mul_left_cancel₀ hp0
  rw [ha,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _=>?_
  have hpow:(p:ℚ)^((j+2)*Q)=(p:ℚ)^Q*(p:ℚ)^((j+1)*Q):=by
   rw [← pow_add];congr 1;ring
  have hpQ:(p:ℚ)^Q ≠ 0:=pow_ne_zero Q hp0
  rw [hpow];field_simp [hpQ]
  rw [← pow_succ',Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos j) hQ)]
 refine ⟨hz_split,?_,hrem_eq⟩
 rw [hrem_eq,← z0G (p:=p) a (m - 1) (by omega)]
 set x:=XCode p a ((m - 1)*Q - 1)
 have hxi:intAt p x:=z20 a _
 have hden:1 - (p:ℚ)*x ≠ 0:=by
  have hi:intAt p (1 - (p:ℚ)*x):=z03 zn (zr (z2 p) hxi)
  have hr:res p (1 - (p:ℚ)*x)=1:=by
   rw [z0D zn (zr (z2 p) hxi),res_one,
    z0j (z2 p) hxi,res_natCast,ZMod.natCast_self,zero_mul,sub_zero]
  exact fun h0=>by rw [h0,res_zero] at hr;exact zero_ne_one hr
 simp only[mStep,Int.cast_one,Int.cast_neg,one_mul,neg_mul]
 have hden' : -((p:ℚ)*x)+1 ≠ 0:=by intro h;apply hden;linarith
 rw [div_div,show (-((p:ℚ)*x)+1)*((p:ℚ)*(x/(-((p:ℚ)*x)+1))+1)=1 by
  field_simp [hden'];ring,div_one]
lemma z1s (a r1:ℕ) (hp7:7 ≤ p) (hr1:1 ≤ r1) (hr1_lt:r1 < 2*(a+1)) :
 let Q:=a+1
 let H:ℚ:=(p:ℚ)^Q+(p:ℚ)^(2*Q) - (p:ℚ)^r1
 let τ:ℚ:=H/(1 - H)
 (r1=Q → τ/(p:ℚ)=zCode p (2*Q - 1)) ∧
 (r1 < Q → ∃ rem,dvdPow p (r1+1) rem ∧ τ=(p:ℚ)^r1*(-1:ℚ)+rem) ∧
 (Q < r1 → ∃ rem,dvdPow p (r1+1) rem ∧ τ=(p:ℚ)^Q+((p:ℚ)^r1*(-1:ℚ)+rem)):=by
 intro Q H τ
 have hQ:1 ≤ Q:=Nat.succ_pos a
 have hH_dvd:dvdPow p 1 H:=by
  refine zE (zh (z3 hQ) (z3 (by omega))) (z3 hr1)
 have hDi:intAt p (1 - H):=z03 zn (zW hH_dvd)
 have hDr:res p (1 - H)=1:=by
  rw [z0D zn (zW hH_dvd),res_one,
   zi le_rfl hH_dvd,sub_zero]
 have hDne:1 - H ≠ 0:=fun h0=>by rw [h0,res_zero] at hDr;exact zero_ne_one hDr
 refine ⟨?_,?_,?_⟩
 · intro heq;subst heq
   have hH2:H=(p:ℚ)^(2*Q):=by simp [H]
   simp only[τ,hH2,zCode]
   have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
   have hpow:(p:ℚ)^(2*Q)=(p:ℚ)*(p:ℚ)^(2*Q - 1):=by
    rw [← pow_succ',show 2*Q - 1+1=2*Q by omega]
   rw [show 2*Q - 1+1=2*Q by omega,hpow];field_simp [hp0]
 · intro hlt
   refine ⟨τ - (p:ℚ)^r1*(-1:ℚ),?_,by ring⟩
   have hnum:H - (1 - H)*(-(p:ℚ)^r1) =
    (p:ℚ)^Q+(p:ℚ)^(2*Q) - H*(p:ℚ)^r1:=by simp only[H];ring
   have heq:τ - (p:ℚ)^r1*(-1:ℚ) =
    (H - (1 - H)*(-(p:ℚ)^r1))/(1 - H):=by simp only[τ];field_simp [hDne]
   rw [heq,hnum]
   apply zI _ hDi (by rw [hDr];exact one_ne_zero)
   exact zE (zh (z3 (by omega)) (z3 (by omega)))
    (dvdPow_mono (by omega) (z08 hH_dvd (zv r1)))
 · intro hgt
   refine ⟨τ - ((p:ℚ)^Q - (p:ℚ)^r1),?_,by ring⟩
   have hnum:H - (1 - H)*((p:ℚ)^Q - (p:ℚ)^r1) =
    (p:ℚ)^(2*Q)+H*((p:ℚ)^Q - (p:ℚ)^r1):=by simp only[H];ring
   have heq:τ - ((p:ℚ)^Q - (p:ℚ)^r1) =
    (H - (1 - H)*((p:ℚ)^Q - (p:ℚ)^r1))/(1 - H):=by
    simp only[τ];field_simp [hDne]
   rw [heq,hnum]
   have hHd:dvdPow p Q H:=
    zE (zh (zv Q) (z3 (by omega))) (z3 hgt.le)
   have hQd:dvdPow p Q ((p:ℚ)^Q - (p:ℚ)^r1):=
    zE (zv Q) (z3 hgt.le)
   have h1:dvdPow p (r1+1) ((p:ℚ)^(2*Q)):=z3 (by omega)
   have h2:dvdPow p (r1+1) (H*((p:ℚ)^Q - (p:ℚ)^r1)):=by
    have hm:=z08 hHd hQd
    exact dvdPow_mono (by omega) hm
   exact zI (zh h1 h2) hDi (by rw [hDr];exact one_ne_zero)
lemma z2Y (a r1 r2:ℕ) (hp7:7 ≤ p) (hr2:1 ≤ r2) (h12:r2 < r1)
 (hr1_lt:r1 < 3*(a+1)) :
 let Q:=a+1
 let H:ℚ:=(p:ℚ)^Q+(p:ℚ)^(2*Q)+(p:ℚ)^(3*Q) - (p:ℚ)^r1 - (p:ℚ)^r2
 let τ:ℚ:=H/(1 - H)
 (r2=Q ∧ r1=2*Q → τ/(p:ℚ)=zCode p (3*Q - 1)) ∧
 (¬ (r2=Q ∧ r1=2*Q) →
  (∃ D rem,1 ≤ D ∧ dvdPow p (D+1) rem ∧ τ=(p:ℚ)^D*(-1:ℚ)+rem) ∨
  (∃ D rem,Q < D ∧ dvdPow p (D+1) rem ∧ τ=(p:ℚ)^Q+((p:ℚ)^D*(-1:ℚ)+rem)) ∨
  (∃ D rem,2*Q < D ∧ dvdPow p (D+1) rem ∧ τ=(p:ℚ)^(2*Q)+((p:ℚ)^D*(-1:ℚ)+rem)) ∨
  (∃ D rem,2*Q < D ∧ dvdPow p (D+1) rem ∧
   τ=(p:ℚ)^Q+((p:ℚ)^(2*Q)+((p:ℚ)^D*(-1:ℚ)+rem))) ∨
  (∃ rem,dvdPow p (2*Q+1) rem ∧
   τ=(p:ℚ)^Q+((p:ℚ)^(2*Q)*(2:ℚ)+rem))):=by
 intro Q H τ
 have hQ:1 ≤ Q:=Nat.succ_pos a
 have hH_dvd:dvdPow p 1 H:=
  zE (zE (zh (zh (z3 hQ) (z3 (by omega)))
   (z3 (by omega))) (z3 (by omega))) (z3 hr2)
 have hDi:intAt p (1 - H):=z03 zn (zW hH_dvd)
 have hDr:res p (1 - H)=1:=by
  rw [z0D zn (zW hH_dvd),res_one,
   zi le_rfl hH_dvd,sub_zero]
 have hDne:1 - H ≠ 0:=fun h0=>by rw [h0,res_zero] at hDr;exact zero_ne_one hDr
 refine ⟨?_,?_⟩
 · rintro ⟨rfl,rfl⟩
   have hH3:H=(p:ℚ)^(3*Q):=by simp only[H];ring
   simp only[τ,hH3,zCode]
   have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
   have hpow:(p:ℚ)^(3*Q)=(p:ℚ)*(p:ℚ)^(3*Q - 1):=by
    rw [← pow_succ',show 3*Q - 1+1=3*Q by omega]
   rw [show 3*Q - 1+1=3*Q by omega,hpow];field_simp [hp0]
 · intro hnot
   have hstep:∀ (P:ℚ) (D:ℕ),
    dvdPow p (D+1) (H - (1 - H)*P) →
    dvdPow p (D+1) (τ - P):=by
    intro P D hd
    have heq:τ - P=(H - (1 - H)*P)/(1 - H):=by simp only[τ];field_simp [hDne]
    rw [heq];exact zI hd hDi (by rw [hDr];exact one_ne_zero)
   by_cases c1:r2 < Q
   · left;refine ⟨r2,τ - (p:ℚ)^r2*(-1:ℚ),hr2,hstep _ r2 ?_,by ring⟩
     have heq:H - (1 - H)*((p:ℚ)^r2*(-1:ℚ)) =
      (p:ℚ)^Q+(p:ℚ)^(2*Q)+(p:ℚ)^(3*Q) - (p:ℚ)^r1 - H*(p:ℚ)^r2:=by
      simp only[H];ring
     rw [heq]
     exact zE (zE (zh (zh (z3 (by omega))
      (z3 (by omega))) (z3 (by omega))) (z3 (by omega)))
      (dvdPow_mono (by omega) (z08 hH_dvd (zv r2)))
   · by_cases c2:r2=Q
     · subst c2
       have hH':H=(p:ℚ)^(2*Q)+(p:ℚ)^(3*Q) - (p:ℚ)^r1:=by simp only[H];ring
       by_cases c3:r1 < 2*Q
       · left;refine ⟨r1,τ - (p:ℚ)^r1*(-1:ℚ),by omega,hstep _ r1 ?_,by ring⟩
         have heq:H - (1 - H)*((p:ℚ)^r1*(-1:ℚ)) =
          (p:ℚ)^(2*Q)+(p:ℚ)^(3*Q) - H*(p:ℚ)^r1:=by rw [hH'];ring
         rw [heq]
         have hHd:dvdPow p Q H:=by
          rw [hH'];exact zE (zh (z3 (by omega))
           (z3 (by omega))) (z3 h12.le)
         exact zE (zh (z3 (by omega)) (z3 (by omega)))
          (dvdPow_mono (by omega) (z08 hHd (zv r1)))
       · have c4:2*Q < r1:=by omega
         right;right;left
         refine ⟨r1,τ - ((p:ℚ)^(2*Q)+(p:ℚ)^r1*(-1:ℚ)),by omega,hstep _ r1 ?_,by ring⟩
         have heq:H - (1 - H)*((p:ℚ)^(2*Q)+(p:ℚ)^r1*(-1:ℚ)) =
          (p:ℚ)^(3*Q)+H*((p:ℚ)^(2*Q) - (p:ℚ)^r1):=by rw [hH'];ring
         rw [heq]
         have hHd:dvdPow p (2*Q) H:=by
          rw [hH'];exact zE (zh (zv _)
           (z3 (by omega))) (z3 c4.le)
         have hPd:dvdPow p (2*Q) ((p:ℚ)^(2*Q) - (p:ℚ)^r1):=
          zE (zv _) (z3 c4.le)
         exact zh (z3 (by omega)) (dvdPow_mono (by omega) (z08 hHd hPd))
     · by_cases c5:r2 < 2*Q
       · right;left
         refine ⟨r2,τ - ((p:ℚ)^Q+(p:ℚ)^r2*(-1:ℚ)),by omega,hstep _ r2 ?_,by ring⟩
         have hHd:dvdPow p Q H:=
          zE (zE (zh (zh (zv Q) (z3 (by omega)))
           (z3 (by omega))) (z3 (by omega))) (z3 (by omega))
         have hPd:dvdPow p Q ((p:ℚ)^Q - (p:ℚ)^r2):=
          zE (zv Q) (z3 (by omega))
         have heq:H - (1 - H)*((p:ℚ)^Q+(p:ℚ)^r2*(-1:ℚ)) =
          (p:ℚ)^(2*Q)+(p:ℚ)^(3*Q) - (p:ℚ)^r1 +
           H*((p:ℚ)^Q - (p:ℚ)^r2):=by simp only[H];ring
         rw [heq]
         exact zh (zE (zh (z3 (by omega))
          (z3 (by omega))) (z3 (by omega)))
          (dvdPow_mono (by omega) (z08 hHd hPd))
       · by_cases c6:r2=2*Q
         · subst c6
           have hH':H=(p:ℚ)^Q+(p:ℚ)^(3*Q) - (p:ℚ)^r1:=by simp only[H];ring
           right;right;right;left
           refine ⟨r1,τ - ((p:ℚ)^Q+((p:ℚ)^(2*Q)+(p:ℚ)^r1*(-1:ℚ))),
            by omega,hstep _ r1 ?_,by ring⟩
           have heq2:H - (1 - H)*((p:ℚ)^Q+((p:ℚ)^(2*Q)+(p:ℚ)^r1*(-1:ℚ))) =
            2*(p:ℚ)^(3*Q) - 2*(p:ℚ)^(Q+r1)+(p:ℚ)^(4*Q)+(p:ℚ)^(5*Q) -
            (p:ℚ)^(3*Q+r1) - (p:ℚ)^(2*Q+r1)+(p:ℚ)^(2*r1):=by
            rw [hH']
            have:∀ a b:ℕ,(p:ℚ)^(a+b)=(p:ℚ)^a*(p:ℚ)^b:=pow_add _
            simp only[this,two_mul,show 3*Q=Q+Q+Q by ring,show 4*Q=Q+Q+Q+Q by ring,
             show 5*Q=Q+Q+Q+Q+Q by ring]
            ring
           rw [heq2]
           refine zh (zE (zE (zh (zh (zE ?_ ?_) ?_) ?_) ?_) ?_) ?_
           · rw [mul_comm (2:ℚ)];exact zj (z3 (by omega)) (z2 2)
           · rw [mul_comm (2:ℚ)];exact zj (z3 (by omega)) (z2 2)
           · exact z3 (by omega)
           · exact z3 (by omega)
           · exact z3 (by omega)
           · exact z3 (by omega)
           · exact z3 (by omega)
         · have c7:2*Q < r2:=by omega
           right;right;right;right
           refine ⟨τ - ((p:ℚ)^Q+(p:ℚ)^(2*Q)*(2:ℚ)),hstep _ (2*Q) ?_,by ring⟩
           have hH_exp:H - (1 - H)*((p:ℚ)^Q+(p:ℚ)^(2*Q)*(2:ℚ)) =
            4*(p:ℚ)^(3*Q)+3*(p:ℚ)^(4*Q)+2*(p:ℚ)^(5*Q) -
            (p:ℚ)^r1 - (p:ℚ)^r2 - (p:ℚ)^(Q+r1) - (p:ℚ)^(Q+r2) -
            2*(p:ℚ)^(2*Q+r1) - 2*(p:ℚ)^(2*Q+r2):=by
            simp only[H]
            have:∀ a b:ℕ,(p:ℚ)^(a+b)=(p:ℚ)^a*(p:ℚ)^b:=pow_add _
            simp only[this,two_mul,show 3*Q=Q+Q+Q by ring,
             show 4*Q=Q+Q+Q+Q by ring,show 5*Q=Q+Q+Q+Q+Q by ring]
            ring
           rw [hH_exp]
           refine zE (zE (zE (zE (zE (zE
            (zh (zh ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
           · rw [mul_comm (4:ℚ)];exact zj (z3 (by omega)) (z2 4)
           · rw [mul_comm (3:ℚ)];exact zj (z3 (by omega)) (z2 3)
           · rw [mul_comm (2:ℚ)];exact zj (z3 (by omega)) (z2 2)
           · exact z3 (by omega)
           · exact z3 (by omega)
           · exact z3 (by omega)
           · exact z3 (by omega)
           · rw [mul_comm (2:ℚ)];exact zj (z3 (by omega)) (z2 2)
           · rw [mul_comm (2:ℚ)];exact zj (z3 (by omega)) (z2 2)
end ModuleProofs
section FullModules
variable {p:ℕ} [hp:Fact p.Prime]
def prefixSum:List ℕ → ℕ
 | []=>0
 | x :: xs=>x+prefixSum xs
def zl (p:ℕ):List ℕ → ℚ
 | []=>0
 | g :: gs=>(p:ℚ)^g+(p:ℚ)^g*zl p gs
lemma z1d (g:ℕ) (gs:List ℕ) :
 zl p (g :: gs)=(p:ℚ)^g*(1+zl p gs):=by
 simp [zl];try ring
lemma z2I (g:ℕ) (gs:List ℕ):dvdPow p g (zl p (g :: gs)):=by
 rw [z1d]
 have h1:∀ l:List ℕ,intAt p (zl p l):=fun l=>by
  induction l with
  | nil=>exact z0r
  | cons a as ih =>
   simp only[zl]
   exact zL (zF (z2 p) a) (zr (zF (z2 p) a) ih)
 exact zj (zv g) (zL zn (h1 gs))
lemma z0B:∀ (l:List ℕ),(∀ x ∈ l,1 ≤ x) →
 (l ≠ [] → dvdPow p 1 (zl p l))
 | [],_,h=>absurd rfl h
 | g :: gs,hall,_=>dvdPow_mono (hall g (by simp)) (z2I g gs)
lemma z3s {g:ℕ} {gs:List ℕ} {z rem:ℚ} (hg:1 ≤ g)
 (hz:(p:ℚ)*z=zl p (g :: gs)+rem) :
 (p:ℚ)*dStep p 1 ((dStep p 0)^[g - 1] z)=zl p gs+rem/(p:ℚ)^g:=by
 have hpg:(p:ℚ)^g ≠ 0:=pow_ne_zero g (by exact_mod_cast hp.out.ne_zero)
 have h:=z0b (p:=p) (z:=z) (k:=g) (e:=1) hg
  (rem:=(p:ℚ)^g*zl p gs+rem) (by rw [hz,z1d];ring)
 rw [h];field_simp [hpg]
lemma z3I {g:ℕ} {gs:List ℕ} {rem:ℚ}
 (hgs:∀ x ∈ gs,1 ≤ x) (hrem:dvdPow p (g+1) rem) :
 ∃ rem',dvdPow p (g+1) rem' ∧
  zl p (g :: gs)+rem=(p:ℚ)^g*(1:ℚ)+rem':=by
 refine ⟨(p:ℚ)^g*zl p gs+rem,?_,by rw [z1d];ring⟩
 refine zh ?_ hrem
 cases gs with
 | nil=>simp [zl];exact ⟨0,z0r,by ring⟩
 | cons g2 gs2 =>
  have hd:=z0B (p:=p) (g2 :: gs2) hgs (by simp)
  exact z08 (zv g) hd
lemma z0Z (m Q:ℕ) :
 zl p (List.replicate m Q)=∑ j ∈ Finset.range m,(p:ℚ)^((j+1)*Q):=by
 induction m with
 | zero=>simp [zl]
 | succ m ih =>
  rw [List.replicate_succ,zl,ih,Finset.sum_range_succ']
  simp only[Nat.zero_add,one_mul,Finset.mul_sum]
  rw [add_comm];congr 1
  refine Finset.sum_congr rfl fun j _=>?_
  rw [← pow_add];congr 1;ring
lemma z2G (l1 l2:List ℕ) :
 zl p (l1++l2)=zl p l1+(p:ℚ)^l1.sum*zl p l2:=by
 induction l1 with
 | nil=>simp [zl]
 | cons g gs ih =>
  simp only[List.cons_append,zl,List.sum_cons,ih,pow_add];ring
def frontGaps (Q b:ℕ):List ℕ × Bool:=
 let h:=b/Q
 let d:=b % Q
 if d=0 then (List.replicate (h+1) Q,true)
 else (List.replicate (h+2) Q++[d,Q - d],true)
lemma z0v (Q b:ℕ) (hQ:1 ≤ Q) (hb:1 ≤ b) :
 let h:=b/Q
 let d:=b % Q
 let gaps:=(frontGaps Q b).1
 let g2:=if d=0 then Q else d
 let τ0:ℚ:=(p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^(Q+b))
 (∀ x ∈ gaps,1 ≤ x) ∧ 1 ≤ g2 ∧
 dvdPow p (gaps.sum+g2+1) (τ0 - (zl p gaps+2*(p:ℚ)^(gaps.sum+g2))):=by
 intro h d gaps g2 τ0
 have hbd:b=h*Q+d:=by simp only[h,d];exact (Nat.div_add_mod b Q).symm |> fun e=>by linarith
 have hdQ:d < Q:=Nat.mod_lt b (by omega)
 by_cases hd0:d=0
 · have hb_eq:b=h*Q:=by linarith [hbd]
   have hh1:1 ≤ h:=by
    by_contra h0
    have hlt:h < 1:=Nat.lt_of_not_ge h0
    rw [Nat.lt_one_iff.mp hlt,zero_mul] at hb_eq;omega
   have hg_eq:gaps=List.replicate (h+1) Q:=by
    simp only[gaps,frontGaps];rw [if_pos (by simpa only [d] using hd0)]
   have hg2_eq:g2=Q:=by simp [g2,hd0]
   have hsum_eq:gaps.sum=(h+1)*Q:=by rw [hg_eq,List.sum_replicate,smul_eq_mul]
   refine ⟨by intro x hx;rw [hg_eq,List.mem_replicate] at hx;omega,by rw [hg2_eq];exact hQ,?_⟩
   rw [hg_eq,hg2_eq,z0Z,show (List.replicate (h+1) Q).sum=(h+1)*Q by
    rw [List.sum_replicate,smul_eq_mul]]
   have hQexp:Q+b=(h+1)*Q:=by rw [hb_eq];ring
   have hsum2:(h+1)*Q+Q=(h+2)*Q:=by ring
   rw [hsum2]
   have hτ:τ0=(p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^((h+1)*Q)):=by
    simp only[τ0,hQexp]
   rw [hτ]
   exact dvdPow_mono (by nlinarith) (z1c (p:=p) Q h hQ hh1)
 · have hd1:1 ≤ d:=Nat.pos_of_ne_zero hd0
   have hg_eq:gaps=List.replicate (h+2) Q++[d,Q - d]:=by
    simp only[gaps,frontGaps];rw [if_neg (by simpa only [d] using hd0)]
   have hg2_eq:g2=d:=by simp [g2,hd0]
   have hsum_eq:gaps.sum=(h+3)*Q:=by
    rw [hg_eq,List.sum_append,List.sum_replicate,smul_eq_mul];simp only[List.sum_cons,List.sum_nil]
    calc (h+2)*Q+(d+(Q - d+0))=(h+2)*Q+(d+(Q - d)):=by ring
     _=(h+2)*Q+Q:=by rw [Nat.add_sub_of_le (le_of_lt hdQ)]
     _=(h+3)*Q:=by ring
   refine ⟨by
    intro x hx;rw [hg_eq,List.mem_append,List.mem_replicate] at hx
    rcases hx with ⟨_,rfl⟩ | hx'
    · exact hQ
    · simp at hx';rcases hx' with rfl | rfl <;> omega,
    by rw [hg2_eq];exact hd1,?_⟩
   rw [hsum_eq,hg2_eq]
   have hQexp:Q+b=(h+1)*Q+d:=by rw [hbd];ring
   have hexp:zl p gaps =
    (∑ j ∈ Finset.range (h+2),(p:ℚ)^((j+1)*Q)) +
    (p:ℚ)^((h+2)*Q+d)+(p:ℚ)^((h+3)*Q):=by
    rw [hg_eq,z2G,z0Z,List.sum_replicate,smul_eq_mul]
    simp only[zl,mul_zero,add_zero,mul_add,← pow_add]
    have e2:(h+2)*Q+(d+(Q - d))=(h+3)*Q:=by
     rw [Nat.add_sub_of_le (le_of_lt hdQ)];ring
    rw [e2];ring
   rw [hexp]
   have hτ:τ0=(p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^((h+1)*Q+d)):=by
    simp only[τ0,hQexp]
   rw [hτ]
   simpa [add_assoc] using z1C (p:=p) Q h d hQ hd1 hdQ
def frontEdges (src dst bG k:ℕ) (aLast cLast:ℤ):List Edge:=
 [(src,bG,0,1,0),(src,bG+1,0,1,-1),
  (bG,bG,0,1,0),(bG,bG+1,0,1,-1)] ++
 ((List.range (k - 1)).flatMap fun i =>
  [(bG+1+i,bG+1+i,0,1,0),(bG+1+i,bG+2+i,1,1,0)]) ++
 [(bG+k,bG+k,0,1,0),(bG+k,bG+k+1,1,1,1),
  (bG+k+1,bG+k+1,0,1,0),(bG+k+1,dst,2,aLast,cLast)]
def frontInv2 (p n bG k:ℕ) (s:ℕ) (u:ℚ):Prop:=
 (s=bG ∧ ∃ j:ℕ,1 ≤ j ∧ j ≤ n ∧ u=(dStep p 0)^[j] (zCode p n)) ∨
 (∃ c:ℕ,1 ≤ c ∧ c ≤ n ∧
  let Q:=n - c+1
  let gaps:=(frontGaps Q c).1
  let g2:=if c % Q=0 then Q else c % Q
  let τ0:ℚ:=(p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^(n+1))
  ∃ i:ℕ,1 ≤ i ∧ i ≤ k ∧ s=bG+i ∧
   ((∃ hi:i - 1 < gaps.length,
    ∃ z:ℚ,∃ t:ℕ,
     (p:ℚ)*z=zl p (gaps.drop (i - 1)) +
      2*(p:ℚ)^((gaps.drop (i - 1)).sum+g2) +
      (τ0 - (zl p gaps+2*(p:ℚ)^(gaps.sum+g2)))/(p:ℚ)^(gaps.take (i - 1)).sum ∧
     t ≤ gaps[i - 1] - 1 ∧ u=(dStep p 0)^[t] z) ∨
    (i - 1=gaps.length ∧
     ∃ z:ℚ,∃ t:ℕ,
      (p:ℚ)*z=(p:ℚ)^g2*(2:ℚ) +
       (τ0 - (zl p gaps+2*(p:ℚ)^(gaps.sum+g2)))/(p:ℚ)^gaps.sum ∧
      t ≤ g2 - 1 ∧ u=(dStep p 0)^[t] z))) ∨
 (s=bG+k+1 ∧
  ((∃ g:ℕ,∃ w:ℚ,∃ t:ℕ,1 ≤ g ∧ zw p (g - 1) 1 w ∧
   t ≤ g - 1 ∧ u=(dStep p 0)^[t] w) ∨
   (∃ c:ℕ,1 ≤ c ∧ c ≤ n ∧
    let Q:=n - c+1
    let gaps:=(frontGaps Q c).1
    let g2:=if c % Q=0 then Q else c % Q
    let τ0:ℚ:=(p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^(n+1))
    let τk:ℚ:=(τ0 - zl p gaps)/(p:ℚ)^gaps.sum
    k=gaps.length ∧
    ∃ w:ℚ,∃ t:ℕ,
     (p:ℚ)*w=τk/(1+τk) ∧ t ≤ g2 - 1 ∧ u=(dStep p 0)^[t] w)))
lemma z0u {n bG k s:ℕ} {u:ℚ} (hp7:7 ≤ p)
 (h:frontInv2 p n bG k s u):zV p u:=by
 have h1ne:((1:ℤ):ZMod p) ≠ 0:=by simp
 have h2ne:((2:ℤ):ZMod p) ≠ 0:=zS (p:=p) (n:=2) (by norm_num) (by omega)
 rcases h with ⟨_,j,_,hjn,rfl⟩ | ⟨c,hc1,hcn,i,_,_,_,hcase⟩ | ⟨_,hcase⟩
 · rw [zX,zCode]
   have hl:=z00 (p:=p) n j hjn
   have heq:(p:ℚ)^n/(1 - (p:ℚ)^(n+1))/(p:ℚ)^j =
    (p:ℚ)^(n - j)/(1 - (p:ℚ)^(n+1)):=by
    have hp0:(p:ℚ)^j ≠ 0:=pow_ne_zero j (by exact_mod_cast hp.out.ne_zero)
    have hpn:(p:ℚ)^n=(p:ℚ)^j*(p:ℚ)^(n - j):=by
     rw [← pow_add,Nat.add_sub_of_le hjn]
    rw [hpn];field_simp [hp0]
   rw [heq];exact z0Q n j hjn
 · set Q:=n - c+1
   set gaps:=(frontGaps Q c).1
   set g2:=if c % Q=0 then Q else c % Q
   have hQ:1 ≤ Q:=Nat.succ_pos _
   obtain ⟨hall,hg2,hrem⟩:=z0v (p:=p) Q c hQ hc1
   have hQeq:Q+c=n+1:=by simp only[Q];omega
   have hsum_split:(gaps.take (i - 1)).sum+(gaps.drop (i - 1)).sum=gaps.sum:=by
    rw [← List.sum_append,List.take_append_drop]
   have hrem':dvdPow p (gaps.sum+g2+1)
    ((p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^(n+1)) -
     (zl p gaps+2*(p:ℚ)^(gaps.sum+g2))):=by
    rwa [← hQeq]
   rcases hcase with ⟨hi,z,t,hz,ht,rfl⟩ | ⟨heq_len,z,t,hz,ht,rfl⟩
   · have hdrop_eq:gaps.drop (i - 1)=gaps[i - 1] :: gaps.drop i:=by
      simpa [show i - 1+1=i by omega] using List.drop_eq_getElem_cons hi
     have hdrop_sum:(gaps.drop (i - 1)).sum=gaps[i - 1]+(gaps.drop i).sum:=by
      rw [hdrop_eq,List.sum_cons]
     have hg_pos:1 ≤ gaps[i - 1]:=hall _ (List.getElem_mem hi)
     have hg_tail:∀ x ∈ gaps.drop i,1 ≤ x:=fun x hx =>
      hall x (List.mem_of_mem_drop hx)
     have hrem_div:dvdPow p ((gaps.drop (i - 1)).sum+g2+1)
      (((p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^(n+1)) -
       (zl p gaps+2*(p:ℚ)^(gaps.sum+g2)))/(p:ℚ)^(gaps.take (i - 1)).sum):=by
      have:=zB (k:=(gaps.take (i - 1)).sum) (m:=gaps.sum+g2+1)
       (by omega) hrem'
      rwa [show gaps.sum+g2+1 - (gaps.take (i - 1)).sum =
       (gaps.drop (i - 1)).sum+g2+1 by omega] at this
     have h1:zl p (gaps.drop (i - 1)) =
      (p:ℚ)^gaps[i - 1]+(p:ℚ)^gaps[i - 1]*zl p (gaps.drop i):=by
      rw [hdrop_eq,zl]
     have htail_d:dvdPow p (gaps[i - 1]+1)
      ((p:ℚ)^gaps[i - 1]*zl p (gaps.drop i) +
       2*(p:ℚ)^((gaps.drop (i - 1)).sum+g2) +
       ((p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^(n+1)) -
        (zl p gaps+2*(p:ℚ)^(gaps.sum+g2)))/(p:ℚ)^(gaps.take (i - 1)).sum):=by
      refine zh (zh ?_ ?_) (dvdPow_mono (by omega) hrem_div)
      · cases hd:gaps.drop i with
        | nil=>simp [zl];exact ⟨0,z0r,by ring⟩
        | cons g' gs' =>
         have:=z0B (p:=p) (g' :: gs') (by rwa [hd] at hg_tail) (by simp)
         exact z08 (zv _) this
      · rw [mul_comm (2:ℚ)];exact zj (z3 (by omega)) (z2 2)
     exact zN h1ne hg_pos htail_d (by simp [inDelta])
      (by rw [hz,h1];ring) t ht
   · have hrem_div:dvdPow p (g2+1)
      (((p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^(n+1)) -
       (zl p gaps+2*(p:ℚ)^(gaps.sum+g2)))/(p:ℚ)^gaps.sum):=by
      have:=zB (k:=gaps.sum) (m:=gaps.sum+g2+1) (by omega) hrem'
      rwa [show gaps.sum+g2+1 - gaps.sum=g2+1 by omega] at this
     exact zN h2ne hg2 hrem_div (by simp [inDelta]) hz t ht
 · rcases hcase with ⟨g,w,t,hg,hwl,ht,rfl⟩ | ⟨c,hc1,hcn,hk_eq,w,t,hw,ht,rfl⟩
   · have hl:=zd hwl ht
     by_cases hEq:t=g - 1
     · subst hEq;rw [Nat.sub_self] at hl
       exact ⟨zb hl,1,by simp [inDelta],by simpa using zc hl⟩
     · exact ⟨zb hl,0,by simp [inDelta],by
        simpa using z8 (by omega) hl⟩
   · set Q:=n - c+1
     set gaps:=(frontGaps Q c).1
     set g2:=if c % Q=0 then Q else c % Q
     have hQ:1 ≤ Q:=Nat.succ_pos _
     obtain ⟨hall,hg2,hrem⟩:=z0v (p:=p) Q c hQ hc1
     have hQeq:Q+c=n+1:=by simp only[Q];omega
     have hrem':dvdPow p (gaps.sum+g2+1)
      ((p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^(n+1)) -
       (zl p gaps+2*(p:ℚ)^(gaps.sum+g2))):=by rwa [← hQeq]
     set τk:ℚ:=((p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^(n+1)) - zl p gaps) /
      (p:ℚ)^gaps.sum
     have hτk_eq:τk=(p:ℚ)^g2*(2:ℚ) +
      ((p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^(n+1)) -
       (zl p gaps+2*(p:ℚ)^(gaps.sum+g2)))/(p:ℚ)^gaps.sum:=by
      have hps:(p:ℚ)^gaps.sum ≠ 0:=pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
      simp only[τk,pow_add];field_simp [hps];ring
     have hrem_d:dvdPow p (g2+1)
      (((p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^(n+1)) -
       (zl p gaps+2*(p:ℚ)^(gaps.sum+g2)))/(p:ℚ)^gaps.sum):=by
      have:=zB (k:=gaps.sum) (m:=gaps.sum+g2+1) (by omega) hrem'
      rwa [show gaps.sum+g2+1 - gaps.sum=g2+1 by omega] at this
     have hτk_lead:zw p g2 2 τk:=by
      rw [hτk_eq]
      simpa using zZ (zq (p:=p) (k:=g2) (e:=2) h2ne) hrem_d
     have hden_i:intAt p (1+τk):=zL zn (zb hτk_lead)
     have hden_r:res p (1+τk)=1:=by
      rw [z0g zn (zb hτk_lead),res_one,
       z8 hg2 hτk_lead,add_zero]
     have hpw_lead:zw p g2 2 ((p:ℚ)*w):=by
      rw [hw];simpa [hden_r] using zA hτk_lead hden_i (by rw [hden_r];exact one_ne_zero)
     have hw_lead:zw p (g2 - 1) 2 w:=by
      have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
      have:g2=1+(g2 - 1):=by omega
      rw [this] at hpw_lead
      have hd:=z0E hpw_lead
      simpa [mul_div_cancel_left₀ w hp0] using hd
     have hl:=zd hw_lead ht
     by_cases hEq:t=g2 - 1
     · subst hEq;rw [Nat.sub_self] at hl
       exact ⟨zb hl,2,by simp [inDelta],by simpa using zc hl⟩
     · exact ⟨zb hl,0,by simp [inDelta],by
        simpa using z8 (by omega) hl⟩
lemma front_sound {src dst bG k:ℕ} {aLast cLast:ℤ} {n:ℕ}
 (hp7:7 ≤ p) (hk:k=2 ∨ k=3 ∨ k=5)
 (hsrc_lt:src < bG)
 {ed:Edge} (hed:ed ∈ frontEdges src dst bG k aLast cLast)
 {s:ℕ} {u v:ℚ}
 (hstate:(s=src ∧ u=zCode p n) ∨ frontInv2 p n bG k s u)
 (heds:ed.1=s) (hstep:edgeLocalStep p ed u v) :
 frontInv2 p n bG k ed.2.1 v ∨
 (ed.2.1=dst ∧ ∃ c:ℕ,1 ≤ c ∧ c ≤ n ∧
  let Q:=n - c+1
  ((c=(k - 1)*Q ∧
   v=mStep p aLast cLast (-(XCode p (n - c) ((k - 1)*Q - 1)))) ∨
   (k=5 ∧ Q < c ∧ c < 2*Q ∧
    ∃ τ5:ℚ,dvdPow p (Q+(c - Q)) (τ5 - (2*(p:ℚ)^(c - Q)+(p:ℚ)^Q)) ∧
     v=mStep p aLast cLast (dStep p 2 ((dStep p 0)^[c - Q - 1] (mStep p 1 1 (τ5/(p:ℚ)))))))):=by
 have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
 have h1ne:((1:ℤ):ZMod p) ≠ 0:=by simp
 have h2ne:((2:ℤ):ZMod p) ≠ 0:=zS (p:=p) (n:=2) (by norm_num) (by omega)
 have h01:((0:ℤ):ZMod p) ≠ ((1:ℤ):ZMod p):=by
  rw [Int.cast_zero,Int.cast_one];exact zero_ne_one
 have h12:((1:ℤ):ZMod p) ≠ ((2:ℤ):ZMod p):=by
  intro h;have:=z09 hp7 (by simp) (by simp) h;omega
 have h02:((0:ℤ):ZMod p) ≠ ((2:ℤ):ZMod p):=by
  rw [Int.cast_zero];exact h2ne.symm
 have hmid:∀ x,mStep p 1 0 x=x:=fun x=>by simp [mStep]
 have hstate_src:∀ {x},((src=src ∧ x=zCode p n) ∨ frontInv2 p n bG k src x) → x=zCode p n:=by
  rintro x (⟨_,hx⟩ | hinv);exact hx
  rcases hinv with ⟨hs,_⟩ | ⟨_,_,_,i,hi1,_,hs,_⟩ | ⟨hs,_⟩ <;> omega
 have hstate_bG:∀ {x},((bG=src ∧ x=zCode p n) ∨ frontInv2 p n bG k bG x) →
  ∃ j:ℕ,1 ≤ j ∧ j ≤ n ∧ x=(dStep p 0)^[j] (zCode p n):=by
  rintro x (⟨hs,_⟩ | hinv);· omega
  rcases hinv with ⟨_,hj⟩ | ⟨_,_,_,i,hi1,_,hs,_⟩ | ⟨hs,_⟩
  · exact hj
  · omega
  · omega
 have hstate_mid:∀ {i x},1 ≤ i → i ≤ k →
  (((bG+i)=src ∧ x=zCode p n) ∨ frontInv2 p n bG k (bG+i) x) →
  ∃ c:ℕ,1 ≤ c ∧ c ≤ n ∧
   let Q:=n - c+1
   let gaps:=(frontGaps Q c).1
   let g2:=if c % Q=0 then Q else c % Q
   let τ0:ℚ:=(p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^(n+1))
   ((∃ hi:i - 1 < gaps.length,
    ∃ z:ℚ,∃ t:ℕ,
     (p:ℚ)*z=zl p (gaps.drop (i - 1)) +
      2*(p:ℚ)^((gaps.drop (i - 1)).sum+g2) +
      (τ0 - (zl p gaps+2*(p:ℚ)^(gaps.sum+g2)))/(p:ℚ)^(gaps.take (i - 1)).sum ∧
     t ≤ gaps[i - 1] - 1 ∧ x=(dStep p 0)^[t] z) ∨
    (i - 1=gaps.length ∧
     ∃ z:ℚ,∃ t:ℕ,
      (p:ℚ)*z=(p:ℚ)^g2*(2:ℚ) +
       (τ0 - (zl p gaps+2*(p:ℚ)^(gaps.sum+g2)))/(p:ℚ)^gaps.sum ∧
      t ≤ g2 - 1 ∧ x=(dStep p 0)^[t] z)):=by
  rintro i x hi1 hik (⟨hs,_⟩ | hinv);· omega
  rcases hinv with ⟨hs,_⟩ | ⟨c,hc1,hcn,i',hi'1,hi'k,hs,hc⟩ | ⟨hs,_⟩
  · omega
  · have:i'=i:=by omega
    subst this;exact ⟨c,hc1,hcn,hc⟩
  · omega
 have hstate_w:∀ {x},(((bG+k+1)=src ∧ x=zCode p n) ∨ frontInv2 p n bG k (bG+k+1) x) →
  (∃ g:ℕ,∃ w:ℚ,∃ t:ℕ,1 ≤ g ∧ zw p (g - 1) 1 w ∧
   t ≤ g - 1 ∧ x=(dStep p 0)^[t] w) ∨
  (∃ c:ℕ,1 ≤ c ∧ c ≤ n ∧
   let Q:=n - c+1
   let gaps:=(frontGaps Q c).1
   let g2:=if c % Q=0 then Q else c % Q
   let τ0:ℚ:=(p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^(n+1))
   let τk:ℚ:=(τ0 - zl p gaps)/(p:ℚ)^gaps.sum
   k=gaps.length ∧
   ∃ w:ℚ,∃ t:ℕ,
    (p:ℚ)*w=τk/(1+τk) ∧ t ≤ g2 - 1 ∧ x=(dStep p 0)^[t] w):=by
  rintro x (⟨hs,_⟩ | hinv);· omega
  rcases hinv with ⟨hs,_⟩ | ⟨_,_,_,i,hi1,hik,hs,_⟩ | ⟨_,hc⟩
  · omega
  · omega
  · exact hc
 have henter_u1:∀ {c:ℕ},1 ≤ c → c ≤ n →
  frontInv2 p n bG k (bG+1) (mStep p 1 (-1) ((dStep p 0)^[c] (zCode p n))):=by
  intro c hc1 hcn
  right;left
  refine ⟨c,hc1,hcn,1,le_rfl,by omega,rfl,?_⟩
  set Q:=n - c+1
  set gaps:=(frontGaps Q c).1
  set g2:=if c % Q=0 then Q else c % Q
  set τ0:ℚ:=(p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^(n+1))
  have hlen_pos:0 < gaps.length:=by
   simp only[gaps,frontGaps];split_ifs <;> simp
  left;refine ⟨hlen_pos,mStep p 1 (-1) ((dStep p 0)^[c] (zCode p n)),0,?_,by simp,by simp⟩
  have hc:=z1x (p:=p) hc1 hcn
  simp only[Nat.sub_self,List.drop_zero,List.take_zero,List.sum_nil,pow_zero,div_one,hc]
  simp only[τ0,Q];ring
 have hmid_step:∀ {i:ℕ} (hi1:1 ≤ i) (hik:i ≤ k) {ed':Edge},
  (ed'=(bG+i,bG+i,0,1,0) ∨
   (i < k ∧ ed'=(bG+i,bG+i+1,1,1,0)) ∨
   (i=k ∧ ed'=(bG+k,bG+k+1,1,1,1))) →
  ed'.1=s → edgeLocalStep p ed' u v →
  frontInv2 p n bG k ed'.2.1 v:=by
  intro i hi1 hik ed' hed' hs' hst
  have hsi:s=bG+i:=by
   rcases hed' with rfl | ⟨_,rfl⟩ | ⟨rfl,rfl⟩ <;> exact hs'.symm
  subst hsi
  obtain ⟨c,hc1,hcn,hcase⟩:=hstate_mid hi1 hik hstate
  set Q:=n - c+1
  set gaps:=(frontGaps Q c).1
  set g2:=if c % Q=0 then Q else c % Q
  set τ0:ℚ:=(p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^(n+1))
  have hQ:1 ≤ Q:=Nat.succ_pos _
  obtain ⟨hall,hg2,hrem⟩:=z0v (p:=p) Q c hQ hc1
  have hQeq:Q+c=n+1:=by simp only[Q];omega
  have hrem':dvdPow p (gaps.sum+g2+1) (τ0 - (zl p gaps+2*(p:ℚ)^(gaps.sum+g2))):=by
   simp only[τ0];rwa [← hQeq]
  rcases hcase with ⟨hi,z,t,hz,ht,rfl⟩ | ⟨heq_len,z,t,hz,ht,rfl⟩
  · have hsum_split:(gaps.take (i - 1)).sum+(gaps.drop (i - 1)).sum=gaps.sum:=by
     rw [← List.sum_append,List.take_append_drop]
    have hdrop_eq:gaps.drop (i - 1)=gaps[i - 1] :: gaps.drop i:=by
     simpa [show i - 1+1=i by omega] using List.drop_eq_getElem_cons hi
    have hdrop_sum:(gaps.drop (i - 1)).sum=gaps[i - 1]+(gaps.drop i).sum:=by
     rw [hdrop_eq,List.sum_cons]
    have hg_pos:1 ≤ gaps[i - 1]:=hall _ (List.getElem_mem hi)
    have hrem_div:dvdPow p ((gaps.drop (i - 1)).sum+g2+1)
     ((τ0 - (zl p gaps+2*(p:ℚ)^(gaps.sum+g2)))/(p:ℚ)^(gaps.take (i - 1)).sum):=by
     have:=zB (k:=(gaps.take (i - 1)).sum) (m:=gaps.sum+g2+1)
      (by omega) hrem'
     rwa [show gaps.sum+g2+1 - (gaps.take (i - 1)).sum =
      (gaps.drop (i - 1)).sum+g2+1 by omega] at this
    have h1:zl p (gaps.drop (i - 1)) =
     (p:ℚ)^gaps[i - 1]+(p:ℚ)^gaps[i - 1]*zl p (gaps.drop i):=by
     rw [hdrop_eq,zl]
    have htail_d:dvdPow p (gaps[i - 1]+1)
     ((p:ℚ)^gaps[i - 1]*zl p (gaps.drop i) +
      2*(p:ℚ)^((gaps.drop (i - 1)).sum+g2) +
      (τ0 - (zl p gaps+2*(p:ℚ)^(gaps.sum+g2)))/(p:ℚ)^(gaps.take (i - 1)).sum):=by
     refine zh (zh ?_ ?_) (dvdPow_mono (by omega) hrem_div)
     · cases hd:gaps.drop i with
       | nil=>simp [zl];exact ⟨0,z0r,by ring⟩
       | cons g' gs' =>
        have hg_tail:∀ x ∈ g' :: gs',1 ≤ x:=fun x hx =>
         hall x (List.mem_of_mem_drop (by rwa [hd]))
        exact z08 (zv _) (z0B (p:=p) (g' :: gs') hg_tail (by simp))
     · rw [mul_comm (2:ℚ)];exact zj (z3 (by omega)) (z2 2)
    have hz_lead:(p:ℚ)*z=(p:ℚ)^gaps[i - 1]*(1:ℚ) +
     ((p:ℚ)^gaps[i - 1]*zl p (gaps.drop i) +
      2*(p:ℚ)^((gaps.drop (i - 1)).sum+g2) +
      (τ0 - (zl p gaps+2*(p:ℚ)^(gaps.sum+g2)))/(p:ℚ)^(gaps.take (i - 1)).sum):=by
     rw [hz,h1];ring
    have hlead:=z0I h1ne hg_pos htail_d hz_lead
    have hcur:=zd hlead ht
    rcases hst with ⟨_,hres,rfl⟩
    rcases hed' with rfl | ⟨hlt_k,rfl⟩ | ⟨hik_eq,rfl⟩
    ·
     by_cases hEq:t=gaps[i - 1] - 1
     · subst hEq;rw [Nat.sub_self] at hcur;rw [zc hcur] at hres
       exact absurd hres (by simpa using h1ne)
     · have ht_lt:t < gaps[i - 1] - 1:=lt_of_le_of_ne ht hEq
       right;left;refine ⟨c,hc1,hcn,i,hi1,hik,rfl,Or.inl ⟨hi,z,t+1,hz,ht_lt,?_⟩⟩
       simp [hmid,Function.iterate_succ_apply']
    ·
     by_cases hEq:t=gaps[i - 1] - 1
     · subst hEq
       have htake_sum:(gaps.take i).sum=(gaps.take (i - 1)).sum+gaps[i - 1]:=by
        have:gaps.take i=gaps.take (i - 1)++[gaps[i - 1]]:=by
         have hstep_take:=List.take_succ_eq_append_getElem (l:=gaps) hi
         rwa [show i - 1+1=i by omega] at hstep_take
        rw [this,List.sum_append];simp
       have hnext_z:(p:ℚ)*dStep p 1 ((dStep p 0)^[gaps[i - 1] - 1] z) =
        zl p (gaps.drop i) +
        2*(p:ℚ)^((gaps.drop i).sum+g2) +
        (τ0 - (zl p gaps+2*(p:ℚ)^(gaps.sum+g2)))/(p:ℚ)^(gaps.take i).sum:=by
        have ha:=z0b (p:=p) (z:=z) (k:=gaps[i - 1]) (e:=1) hg_pos hz_lead
        have hpg:(p:ℚ)^gaps[i - 1] ≠ 0:=pow_ne_zero _ hp0
        have hpow1:(p:ℚ)^((gaps.drop (i - 1)).sum+g2) =
         (p:ℚ)^gaps[i - 1]*(p:ℚ)^((gaps.drop i).sum+g2):=by
         rw [← pow_add,hdrop_sum];congr 1;omega
        rw [ha,hpow1,htake_sum,pow_add];field_simp [hpg];ring
       have hsum_i:(gaps.take i).sum+(gaps.drop i).sum=gaps.sum:=by
        rw [← List.sum_append,List.take_append_drop]
       right;left;refine ⟨c,hc1,hcn,i+1,by omega,by omega,by dsimp only;omega,?_⟩
       have hsub:i+1 - 1=i:=by omega
       rw [hsub]
       by_cases hlt_len:i < gaps.length
       · left;exact ⟨hlt_len,dStep p 1 ((dStep p 0)^[gaps[i - 1] - 1] z),0,hnext_z,
          by simp,by simp [hmid]⟩
       · right
         have heq_l:i=gaps.length:=by change i - 1 < gaps.length at hi;omega
         refine ⟨heq_l,dStep p 1 ((dStep p 0)^[gaps[i - 1] - 1] z),0,?_,by simp,by simp [hmid]⟩
         rw [hnext_z,show gaps.drop i=[] by simp [heq_l],
          show gaps.take i=gaps by simp [heq_l]]
         simp only[zl,List.sum_nil,zero_add];ring
     · have ht_lt:t < gaps[i - 1] - 1:=lt_of_le_of_ne ht hEq
       rw [z8 (by omega) hcur] at hres
       exact absurd hres (by simpa using h01)
    ·
     subst hik_eq
     by_cases hEq:t=gaps[i - 1] - 1
     · subst hEq
       have htake_sum:(gaps.take i).sum=(gaps.take (i - 1)).sum+gaps[i - 1]:=by
        have:gaps.take i=gaps.take (i - 1)++[gaps[i - 1]]:=by
         have hstep_take:=List.take_succ_eq_append_getElem (l:=gaps) hi
         rwa [show i - 1+1=i by omega] at hstep_take
        rw [this,List.sum_append];simp
       have hnext_z:(p:ℚ)*dStep p 1 ((dStep p 0)^[gaps[i - 1] - 1] z) =
        zl p (gaps.drop i) +
        2*(p:ℚ)^((gaps.drop i).sum+g2) +
        (τ0 - (zl p gaps+2*(p:ℚ)^(gaps.sum+g2)))/(p:ℚ)^(gaps.take i).sum:=by
        have ha:=z0b (p:=p) (z:=z) (k:=gaps[i - 1]) (e:=1) hg_pos hz_lead
        have hpg:(p:ℚ)^gaps[i - 1] ≠ 0:=pow_ne_zero _ hp0
        have hpow1:(p:ℚ)^((gaps.drop (i - 1)).sum+g2) =
         (p:ℚ)^gaps[i - 1]*(p:ℚ)^((gaps.drop i).sum+g2):=by
         rw [← pow_add,hdrop_sum];congr 1;omega
        rw [ha,hpow1,htake_sum,pow_add];field_simp [hpg];ring
       right;right;refine ⟨rfl,?_⟩
       by_cases hlt_len:i < gaps.length
       · left
         have hdk:gaps.drop i=gaps[i] :: gaps.drop (i+1):=List.drop_eq_getElem_cons hlt_len
         have hsum_k:(gaps.take i).sum+(gaps.drop i).sum=gaps.sum:=by
          rw [← List.sum_append,List.take_append_drop]
         have hgk_pos:1 ≤ gaps[i]:=hall _ (List.getElem_mem hlt_len)
         have hrem_k:dvdPow p ((gaps.drop i).sum+g2+1)
          ((τ0 - (zl p gaps+2*(p:ℚ)^(gaps.sum+g2)))/(p:ℚ)^(gaps.take i).sum):=by
          have:=zB (k:=(gaps.take i).sum) (m:=gaps.sum+g2+1)
           (by omega) hrem'
          rwa [show gaps.sum+g2+1 - (gaps.take i).sum =
           (gaps.drop i).sum+g2+1 by omega] at this
         have htail_k:dvdPow p (gaps[i]+1)
          ((p:ℚ)^gaps[i]*zl p (gaps.drop (i+1)) +
           2*(p:ℚ)^((gaps.drop i).sum+g2) +
           (τ0 - (zl p gaps+2*(p:ℚ)^(gaps.sum+g2)))/(p:ℚ)^(gaps.take i).sum):=by
          have hdk_sum:(gaps.drop i).sum=gaps[i]+(gaps.drop (i+1)).sum:=by
           rw [hdk,List.sum_cons]
          refine zh (zh ?_ ?_) (dvdPow_mono (by omega) hrem_k)
          · cases hd:gaps.drop (i+1) with
            | nil=>simp [zl];exact ⟨0,z0r,by ring⟩
            | cons g' gs' =>
             have hg_tail:∀ x ∈ g' :: gs',1 ≤ x:=fun x hx =>
              hall x (List.mem_of_mem_drop (by rwa [hd]))
             exact z08 (zv _)
              (z0B (p:=p) (g' :: gs') hg_tail (by simp))
          · rw [mul_comm (2:ℚ)];exact zj (z3 (by omega)) (z2 2)
         have hzl:zw p (gaps[i] - 1) 1 (dStep p 1 ((dStep p 0)^[gaps[i - 1] - 1] z)):=by
          simpa using z0I h1ne hgk_pos htail_k (by rw [hnext_z,hdk,zl];ring)
         have hwl:zw p (gaps[i] - 1) 1
          (mStep p 1 1 (dStep p 1 ((dStep p 0)^[gaps[i - 1] - 1] z))):=by
          simpa using z29 (c:=1) h1ne hzl
         exact ⟨gaps[i],_,0,hgk_pos,hwl,by simp,by simp⟩
       · right
         have heq_l:i=gaps.length:=by change i - 1 < gaps.length at hi;omega
         refine ⟨c,hc1,hcn,heq_l,
          mStep p 1 1 (dStep p 1 ((dStep p 0)^[gaps[i - 1] - 1] z)),0,?_,by simp,by simp⟩
         have hτk_eq:(τ0 - zl p gaps)/(p:ℚ)^gaps.sum =
          (p:ℚ)*dStep p 1 ((dStep p 0)^[gaps[i - 1] - 1] z):=by
          rw [hnext_z,show gaps.drop i=[] by simp [heq_l],
           show gaps.take i=gaps by simp [heq_l]]
          have hps:(p:ℚ)^gaps.sum ≠ 0:=pow_ne_zero _ hp0
          simp only[zl,List.sum_nil,zero_add,pow_add]
          field_simp [hps];ring
         have hrem_d:dvdPow p (g2+1)
          ((τ0 - (zl p gaps+2*(p:ℚ)^(gaps.sum+g2)))/(p:ℚ)^gaps.sum):=by
          have:=zB (k:=gaps.sum) (m:=gaps.sum+g2+1) (by omega) hrem'
          rwa [show gaps.sum+g2+1 - gaps.sum=g2+1 by omega] at this
         have hτk_lead:zw p g2 2 ((τ0 - zl p gaps)/(p:ℚ)^gaps.sum):=by
          rw [hτk_eq,hnext_z,show gaps.drop i=[] by simp [heq_l],
           show gaps.take i=gaps by simp [heq_l]]
          simp only[zl,List.sum_nil,zero_add]
          simpa [mul_comm (2:ℚ)] using
           zZ (zq (p:=p) (k:=g2) (e:=2) h2ne) hrem_d
         have hden_r:res p (1+(τ0 - zl p gaps)/(p:ℚ)^gaps.sum)=1:=by
          rw [z0g zn (zb hτk_lead),res_one,
           z8 hg2 hτk_lead,add_zero]
         have hden_ne:1+(τ0 - zl p gaps)/(p:ℚ)^gaps.sum ≠ 0:=
          fun h0=>by rw [h0,res_zero] at hden_r;exact zero_ne_one hden_r
         simp only[mStep,Int.cast_one,one_mul]
         rw [hτk_eq];field_simp [hp0,hden_ne];rw [← hτk_eq];field_simp [hden_ne];ring
     · have ht_lt:t < gaps[i - 1] - 1:=lt_of_le_of_ne ht hEq
       rw [z8 (by omega) hcur] at hres
       exact absurd hres (by simpa using h01)
  ·
   have hrem_div:dvdPow p (g2+1)
    ((τ0 - (zl p gaps+2*(p:ℚ)^(gaps.sum+g2)))/(p:ℚ)^gaps.sum):=by
    have:=zB (k:=gaps.sum) (m:=gaps.sum+g2+1) (by omega) hrem'
    rwa [show gaps.sum+g2+1 - gaps.sum=g2+1 by omega] at this
   have hlead:=z0I h2ne hg2 hrem_div hz
   have hcur:=zd hlead ht
   rcases hst with ⟨_,hres,rfl⟩
   rcases hed' with rfl | ⟨_,rfl⟩ | ⟨rfl,rfl⟩
   · by_cases hEq:t=g2 - 1
     · subst hEq;rw [Nat.sub_self] at hcur;rw [zc hcur] at hres
       exact absurd hres (by simpa using h2ne)
     · have ht_lt:t < g2 - 1:=lt_of_le_of_ne ht hEq
       right;left;refine ⟨c,hc1,hcn,i,hi1,hik,rfl,Or.inr ⟨heq_len,z,t+1,hz,ht_lt,?_⟩⟩
       simp [hmid,Function.iterate_succ_apply']
   · by_cases hEq:t=g2 - 1
     · subst hEq;rw [Nat.sub_self] at hcur;rw [zc hcur] at hres
       exact absurd hres.symm (by simpa using h12)
     · rw [z8 (by omega) hcur] at hres
       exact absurd hres (by simpa using h01)
   · by_cases hEq:t=g2 - 1
     · subst hEq;rw [Nat.sub_self] at hcur;rw [zc hcur] at hres
       exact absurd hres.symm (by simpa using h12)
     · rw [z8 (by omega) hcur] at hres
       exact absurd hres (by simpa using h01)
 simp only[frontEdges,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
  List.mem_flatMap,List.mem_range] at hed
 rcases hed with ((rfl | rfl | rfl | rfl) | ⟨j,hj,rfl | rfl⟩) | (rfl | rfl | rfl | rfl)
 ·
  subst heds;have hx:=hstate_src hstate;subst hx
  rcases hstep with ⟨_,hres,rfl⟩
  cases n with
  | zero=>rw [z05] at hres;simp at hres
  | succ m =>
   left;left;exact ⟨rfl,1,le_rfl,Nat.succ_pos m,by simp [hmid]⟩
 ·
  subst heds;have hx:=hstate_src hstate;subst hx
  rcases hstep with ⟨_,hres,rfl⟩
  cases n with
  | zero=>rw [z05] at hres;simp at hres
  | succ m=>left;exact henter_u1 le_rfl (Nat.succ_pos m)
 ·
  subst heds;obtain ⟨j,hj1,hjn,rfl⟩:=hstate_bG hstate
  rcases hstep with ⟨_,hres,rfl⟩
  have hl:=z00 (p:=p) n j hjn
  have heq:(dStep p 0)^[j] (zCode p n)=(p:ℚ)^(n - j)/(1 - (p:ℚ)^(n+1)):=by
   rw [zX,zCode]
   have hpn:(p:ℚ)^n=(p:ℚ)^j*(p:ℚ)^(n - j):=by
    rw [← pow_add,Nat.add_sub_of_le hjn]
   rw [hpn];field_simp [pow_ne_zero j hp0]
  rw [heq] at hres ⊢
  by_cases hEq:j=n
  · subst hEq;simp only[Nat.sub_self] at hres hl;rw [zc hl] at hres
    exact absurd hres (by simpa using h1ne)
  · left;left;refine ⟨rfl,j+1,by omega,by omega,?_⟩
    dsimp only;rw [hmid,z24]
    rw [show (p:ℚ)^(n - j)/(1 - (p:ℚ)^(n+1))/(p:ℚ) =
     (p:ℚ)^(n - (j+1))/(1 - (p:ℚ)^(n+1)) by
     rw [show n - j=(n - (j+1))+1 by omega,pow_succ];field_simp [hp0]]
    rw [zX,zCode]
    have hpn:(p:ℚ)^n=(p:ℚ)^(j+1)*(p:ℚ)^(n - (j+1)):=by
     rw [← pow_add,Nat.add_sub_of_le (by omega)]
    rw [hpn];field_simp [pow_ne_zero (j+1) hp0]
 ·
  subst heds;obtain ⟨j,hj1,hjn,rfl⟩:=hstate_bG hstate
  rcases hstep with ⟨_,hres,rfl⟩
  have hl:=z00 (p:=p) n j hjn
  have heq:(dStep p 0)^[j] (zCode p n)=(p:ℚ)^(n - j)/(1 - (p:ℚ)^(n+1)):=by
   rw [zX,zCode]
   have hpn:(p:ℚ)^n=(p:ℚ)^j*(p:ℚ)^(n - j):=by
    rw [← pow_add,Nat.add_sub_of_le hjn]
   rw [hpn];field_simp [pow_ne_zero j hp0]
  rw [heq] at hres ⊢
  by_cases hEq:j=n
  · subst hEq;simp only[Nat.sub_self] at hres hl;rw [zc hl] at hres
    exact absurd hres (by simpa using h1ne)
  · left
    have:=henter_u1 (c:=j+1) (by omega) (by omega)
    rwa [Function.iterate_succ_apply',heq] at this
 ·
  exact Or.inl (hmid_step (i:=1+j) (by omega) (by omega) (Or.inl (by simp [add_assoc])) heds hstep)
 ·
  exact Or.inl (hmid_step (i:=1+j) (by omega) (by omega)
   (Or.inr (Or.inl ⟨by omega,by simp [add_assoc];omega⟩)) heds hstep)
 ·
  exact Or.inl (hmid_step (i:=k) (by omega) le_rfl (Or.inl rfl) heds hstep)
 ·
  exact Or.inl (hmid_step (i:=k) (by omega) le_rfl (Or.inr (Or.inr ⟨rfl,rfl⟩)) heds hstep)
 ·
  subst heds
  rcases hstate_w hstate with ⟨g,w,t,hg,hwl,ht,rfl⟩ | ⟨c,hc1,hcn,hk_eq,w,t,hw,ht,rfl⟩
  · have hl:=zd hwl ht
    rcases hstep with ⟨_,hres,rfl⟩
    by_cases hEq:t=g - 1
    · subst hEq;rw [Nat.sub_self] at hl;rw [zc hl] at hres
      exact absurd hres (by simpa using h1ne)
    · left;right;right;exact ⟨rfl,Or.inl ⟨g,w,t+1,hg,hwl,by omega,by
       simp [hmid,Function.iterate_succ_apply']⟩⟩
  · set Q:=n - c+1
    set gaps:=(frontGaps Q c).1
    set g2:=if c % Q=0 then Q else c % Q
    set τ0:ℚ:=(p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^(n+1))
    set τk:ℚ:=(τ0 - zl p gaps)/(p:ℚ)^gaps.sum
    have hQ:1 ≤ Q:=Nat.succ_pos _
    obtain ⟨_,hg2,hrem⟩:=z0v (p:=p) Q c hQ hc1
    have hQeq:Q+c=n+1:=by simp only[Q];omega
    have hrem':dvdPow p (gaps.sum+g2+1) (τ0 - (zl p gaps+2*(p:ℚ)^(gaps.sum+g2))):=by
     simp only[τ0];rwa [← hQeq]
    have hrem_d:dvdPow p (g2+1)
     ((τ0 - (zl p gaps+2*(p:ℚ)^(gaps.sum+g2)))/(p:ℚ)^gaps.sum):=by
     have:=zB (k:=gaps.sum) (m:=gaps.sum+g2+1) (by omega) hrem'
     rwa [show gaps.sum+g2+1 - gaps.sum=g2+1 by omega] at this
    have hτk_lead:zw p g2 2 τk:=by
     have hps:(p:ℚ)^gaps.sum ≠ 0:=pow_ne_zero _ hp0
     have heq:τk=(p:ℚ)^g2*(2:ℚ) +
      (τ0 - (zl p gaps+2*(p:ℚ)^(gaps.sum+g2)))/(p:ℚ)^gaps.sum:=by
      simp only[τk,pow_add];field_simp [hps];ring
     rw [heq];simpa using zZ (zq (p:=p) (k:=g2) (e:=2) h2ne) hrem_d
    have hden_r:res p (1+τk)=1:=by
     rw [z0g zn (zb hτk_lead),res_one,
      z8 hg2 hτk_lead,add_zero]
    have hpw_lead:zw p g2 2 ((p:ℚ)*w):=by
     rw [hw];simpa [hden_r] using zA hτk_lead
      (zL zn (zb hτk_lead)) (by rw [hden_r];exact one_ne_zero)
    have hw_lead:zw p (g2 - 1) 2 w:=by
     have:=z0E (show zw p (1+(g2 - 1)) 2 ((p:ℚ)*w) by
      rwa [show 1+(g2 - 1)=g2 by omega])
     simpa [mul_div_cancel_left₀ w hp0] using this
    have hl:=zd hw_lead ht
    rcases hstep with ⟨_,hres,rfl⟩
    by_cases hEq:t=g2 - 1
    · subst hEq;rw [Nat.sub_self] at hl;rw [zc hl] at hres
      exact absurd hres (by simpa using h2ne)
    · have ht_lt:t < g2 - 1:=lt_of_le_of_ne ht hEq
      left;right;right;exact ⟨rfl,Or.inr ⟨c,hc1,hcn,hk_eq,w,t+1,hw,ht_lt,by
       simp [hmid,Function.iterate_succ_apply']⟩⟩
 ·
  subst heds
  rcases hstate_w hstate with ⟨g,w,t,hg,hwl,ht,rfl⟩ | ⟨c,hc1,hcn,hk_eq,w,t,hw,ht,rfl⟩
  · have hl:=zd hwl ht
    rcases hstep with ⟨_,hres,rfl⟩
    by_cases hEq:t=g - 1
    · subst hEq;rw [Nat.sub_self] at hl;rw [zc hl] at hres
      exact absurd hres (by simpa using h12)
    · rw [z8 (by omega) hl] at hres
      exact absurd hres (by simpa using h02)
  · set Q:=n - c+1
    set gaps:=(frontGaps Q c).1
    set g2:=if c % Q=0 then Q else c % Q
    set τ0:ℚ:=(p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^(n+1))
    set τk:ℚ:=(τ0 - zl p gaps)/(p:ℚ)^gaps.sum
    have hQ:1 ≤ Q:=Nat.succ_pos _
    obtain ⟨_,hg2,hrem⟩:=z0v (p:=p) Q c hQ hc1
    have hQeq:Q+c=n+1:=by simp only[Q];omega
    have hrem':dvdPow p (gaps.sum+g2+1) (τ0 - (zl p gaps+2*(p:ℚ)^(gaps.sum+g2))):=by
     simp only[τ0];rwa [← hQeq]
    have hrem_d:dvdPow p (g2+1)
     ((τ0 - (zl p gaps+2*(p:ℚ)^(gaps.sum+g2)))/(p:ℚ)^gaps.sum):=by
     have:=zB (k:=gaps.sum) (m:=gaps.sum+g2+1) (by omega) hrem'
     rwa [show gaps.sum+g2+1 - gaps.sum=g2+1 by omega] at this
    have hτk_lead:zw p g2 2 τk:=by
     have hps:(p:ℚ)^gaps.sum ≠ 0:=pow_ne_zero _ hp0
     have heq:τk=(p:ℚ)^g2*(2:ℚ) +
      (τ0 - (zl p gaps+2*(p:ℚ)^(gaps.sum+g2)))/(p:ℚ)^gaps.sum:=by
      simp only[τk,pow_add];field_simp [hps];ring
     rw [heq];simpa using zZ (zq (p:=p) (k:=g2) (e:=2) h2ne) hrem_d
    have hden_r:res p (1+τk)=1:=by
     rw [z0g zn (zb hτk_lead),res_one,
      z8 hg2 hτk_lead,add_zero]
    have hpw_lead:zw p g2 2 ((p:ℚ)*w):=by
     rw [hw];simpa [hden_r] using zA hτk_lead
      (zL zn (zb hτk_lead)) (by rw [hden_r];exact one_ne_zero)
    have hw_lead:zw p (g2 - 1) 2 w:=by
     have:=z0E (show zw p (1+(g2 - 1)) 2 ((p:ℚ)*w) by
      rwa [show 1+(g2 - 1)=g2 by omega])
     simpa [mul_div_cancel_left₀ w hp0] using this
    have hl:=zd hw_lead ht
    rcases hstep with ⟨_,hres,rfl⟩
    by_cases hEq:t=g2 - 1
    · subst hEq
      right;refine ⟨rfl,c,hc1,hcn,?_⟩
      by_cases hd0:c % Q=0
      ·
       have hgl:gaps.length=c/Q+1:=by simp [gaps,frontGaps,hd0]
       have hc_eq:c=(k - 1)*Q:=by
        have:=Nat.div_add_mod c Q;rw [hd0,add_zero] at this
        rw [show k - 1=c/Q by omega];linarith
       have hsum_eq:gaps.sum=k*Q:=by
        have:gaps=List.replicate k Q:=by
         simp [gaps,frontGaps,hd0];congr 1;omega
        rw [this,List.sum_replicate,smul_eq_mul]
       have hexp_eq:zl p gaps=∑ j ∈ Finset.range k,(p:ℚ)^((j+1)*Q):=by
        have:gaps=List.replicate k Q:=by
         simp [gaps,frontGaps,hd0];congr 1;omega
        rw [this,z0Z]
       have hg2_eq:g2=Q:=by simp [g2,hd0]
       have hτk_exact:τk=(p:ℚ)^Q*((∑ j ∈ Finset.range k,(p:ℚ)^(j*Q))+1) /
        (1 - (p:ℚ)^Q - (p:ℚ)^(k*Q)):=by
        simp only[τk];rw [hsum_eq,hexp_eq]
        have hQeq':n+1=k*Q:=by
         rw [← hQeq,hc_eq]
         calc Q+(k - 1)*Q=(1+(k - 1))*Q:=by ring
          _=k*Q:=by rw [show 1+(k - 1)=k by rcases hk with rfl | rfl | rfl <;> omega]
        simp only[τ0,hQeq']
        exact z13 (p:=p) Q k hQ (by omega)
       have hout:=z1m (p:=p) (n - c) k (by omega)
       have hw_eq:w=mStep p 1 1
        ((p:ℚ)^Q*((∑ j ∈ Finset.range k,(p:ℚ)^(j*Q))+1) /
         (1 - (p:ℚ)^Q - (p:ℚ)^(k*Q))/(p:ℚ)):=by
        apply mul_left_cancel₀ hp0;rw [hw,hτk_exact]
        have h:=hout.1
        have hD:1 - (p:ℚ)^Q - (p:ℚ)^(k*Q) ≠ 0:=by
         have h1:(1:ℚ) < (p:ℚ)^Q:=one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by omega)
         have h2:(1:ℚ) < (p:ℚ)^(k*Q):=
          one_lt_pow₀ (by exact_mod_cast hp.out.one_lt)
           (Nat.ne_of_gt (Nat.mul_pos (by rcases hk with rfl | rfl | rfl <;> omega) hQ))
         linarith
        have hHi:=hout.2.1;have hHr:=hout.2.2.1
        have hH_geom:(1 - (p:ℚ)^Q)*∑ j ∈ Finset.range k,(p:ℚ)^(j*Q) =
         1 - (p:ℚ)^(k*Q):=by
         have hg:=geom_sum_mul ((p:ℚ)^Q) k
         have hr:∑ j ∈ Finset.range k,(p:ℚ)^(j*Q) =
          ∑ j ∈ Finset.range k,((p:ℚ)^Q)^j:=
          Finset.sum_congr rfl fun j _=>by rw [← pow_mul,mul_comm]
         rw [hr];have:((p:ℚ)^Q)^k=(p:ℚ)^(k*Q):=by rw [← pow_mul,mul_comm]
         linarith [hg,this]
        have hHne:∑ j ∈ Finset.range k,(p:ℚ)^(j*Q) ≠ 0:=
         fun h0=>by rw [h0,res_zero] at hHr;exact zero_ne_one hHr
        set Hsum:=∑ j ∈ Finset.range k,(p:ℚ)^(j*Q)
        set Dk:=1 - (p:ℚ)^Q - (p:ℚ)^(k*Q)
        have hDsum:Dk+(p:ℚ)^Q*(Hsum+1)=Hsum:=by
         simp only[Dk,Hsum];linear_combination -hH_geom
        rw [h]
        have hDk_eq:1 - (p:ℚ)^Q - (p:ℚ)^(k*Q)=Dk:=rfl
        change (p:ℚ)^Q*(Hsum+1)/Dk/(1+(p:ℚ)^Q*(Hsum+1)/Dk) =
         (p:ℚ)^Q*(Hsum+1)/Hsum
        rw [div_div,show Dk*(1+(p:ℚ)^Q*(Hsum+1)/Dk)=Hsum by
         field_simp [hD];linarith [hDsum]]
       left;refine ⟨hc_eq,?_⟩
       have hgQ:g2 - 1=Q - 1:=by rw [hg2_eq]
       rw [hgQ,hw_eq]
       have hfin:=hout.2.2.2
       have hfin':dStep p 2 ((dStep p 0)^[Q - 1]
        (mStep p 1 1 ((p:ℚ)^Q*(∑ j ∈ Finset.range k,(p:ℚ)^(j*Q)+1) /
         (1 - (p:ℚ)^Q - (p:ℚ)^(k*Q))/(p:ℚ)))) =
        -XCode p (n - c) ((k - 1)*Q - 1):=by
        have:=congr_arg Neg.neg hfin
        simpa only [neg_neg] using this
       change mStep p aLast cLast (dStep p 2 ((dStep p 0)^[Q - 1] _))=_
       rw [hfin']
      ·
       have hgl:gaps.length=c/Q+4:=by
        simp only[gaps,frontGaps];rw [if_neg hd0];simp
       have hk_gl:k=c/Q+4:=hk_eq.trans hgl
       have hk5:k=5:=by
        rcases hk with rfl | rfl | rfl
        · exact absurd hk_gl (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_left 4 _)))
        · exact absurd hk_gl (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_left 4 _)))
        · rfl
       have hdiv1:c/Q=1:=by
        have:=hk_gl;rw [hk5] at this;linarith
       set d:=c % Q
       have hd1:1 ≤ d:=Nat.pos_of_ne_zero hd0
       have hdQ:d < Q:=Nat.mod_lt c (by omega)
       have hc_eq:c=Q+d:=by
        have hdm:=Nat.div_add_mod c Q;rw [hdiv1,mul_one] at hdm
        exact hdm.symm
       have hd_sub:c - Q=d:=by omega
       have hg_eq:gaps=[Q,Q,Q,d,Q - d]:=by
        simp only[gaps,frontGaps];rw [if_neg hd0,hdiv1];simp [List.replicate,d]
       have hsum_eq:gaps.sum=4*Q:=by
        rw [hg_eq];simp only[List.sum_cons,List.sum_nil]
        calc Q+(Q+(Q+(d+(Q - d+0))))=3*Q+(d+(Q - d)):=by ring
         _=3*Q+Q:=by rw [Nat.add_sub_of_le (le_of_lt hdQ)]
         _=4*Q:=by ring
       have hg2_eq:g2=d:=by simp [g2,hd0,d]
       have hexp_eq:zl p gaps =
        (p:ℚ)^Q+(p:ℚ)^(2*Q)+(p:ℚ)^(3*Q) +
        (p:ℚ)^(3*Q+d)+(p:ℚ)^(4*Q):=by
        rw [hg_eq];simp only[zl,mul_zero,add_zero,mul_add,← pow_add]
        rw [show Q+Q=2*Q by ring,
         show Q+2*Q=3*Q by ring,
         show Q+(Q+(Q+d))=3*Q+d by ring,
         show Q+(Q+(Q+(d+(Q - d))))=4*Q by
          rw [Nat.add_sub_of_le (le_of_lt hdQ)];ring]
        ring
       right;refine ⟨hk5,by rw [hc_eq];omega,by rw [hc_eq];omega,τk,?_,?_⟩
       · rw [hd_sub]
         set D:ℚ:=1 - (p:ℚ)^Q - (p:ℚ)^(2*Q+d)
         have hQexp:n+1=2*Q+d:=by rw [← hQeq,hc_eq];ring
         have hDi:intAt p D:=z03 (z03 zn (zF (z2 p) Q))
          (zF (z2 p) (2*Q+d))
         have hDr:res p D=1:=by
          simp only[D]
          rw [z0D (z03 zn (zF (z2 p) Q))
           (zF (z2 p) (2*Q+d)),
           z0D zn (zF (z2 p) Q),res_one,
           zi hQ (zv Q),
           zi (by omega) (zv (2*Q+d))]
          simp
         have hDne:D ≠ 0:=fun h0=>by rw [h0,res_zero] at hDr;exact zero_ne_one hDr
         have hrem5:dvdPow p (5*Q+d)
          (τ0 - (zl p gaps+2*(p:ℚ)^(4*Q+d)+(p:ℚ)^(5*Q))):=by
          have hτeq:τ0=(p:ℚ)^Q/D:=by simp only[τ0,D,hQexp]
          rw [hτeq,show (p:ℚ)^Q/D -
           (zl p gaps+2*(p:ℚ)^(4*Q+d)+(p:ℚ)^(5*Q)) =
           ((p:ℚ)^Q - D*(zl p gaps+2*(p:ℚ)^(4*Q+d)+(p:ℚ)^(5*Q)))/D by
           field_simp [hDne]]
          refine zI ?_ hDi (by rw [hDr];exact one_ne_zero)
          have hS5:(p:ℚ)^Q - D*(zl p gaps+2*(p:ℚ)^(4*Q+d)+(p:ℚ)^(5*Q)) =
           3*(p:ℚ)^(5*Q+d)+(p:ℚ)^(5*Q+2*d)+(p:ℚ)^(6*Q) +
           (p:ℚ)^(6*Q+d)+2*(p:ℚ)^(6*Q+2*d)+(p:ℚ)^(7*Q+d):=by
           rw [hexp_eq];simp only[D]
           have h2Q:(p:ℚ)^(2*Q)=((p:ℚ)^Q)^2:=by rw [← pow_mul,mul_comm]
           have h3Q:(p:ℚ)^(3*Q)=((p:ℚ)^Q)^3:=by rw [← pow_mul,mul_comm]
           have h4Q:(p:ℚ)^(4*Q)=((p:ℚ)^Q)^4:=by rw [← pow_mul,mul_comm]
           have h5Q:(p:ℚ)^(5*Q)=((p:ℚ)^Q)^5:=by rw [← pow_mul,mul_comm]
           have h6Q:(p:ℚ)^(6*Q)=((p:ℚ)^Q)^6:=by rw [← pow_mul,mul_comm]
           have h7Q:(p:ℚ)^(7*Q)=((p:ℚ)^Q)^7:=by rw [← pow_mul,mul_comm]
           have h2d:(p:ℚ)^(2*d)=((p:ℚ)^d)^2:=by rw [← pow_mul,mul_comm]
           simp only[pow_add,h2Q,h3Q,h4Q,h5Q,h6Q,h7Q,h2d]
           ring
          rw [hS5]
          refine zh (zh (zh (zh (zh ?_ ?_) ?_) ?_) ?_) ?_
          · rw [mul_comm (3:ℚ)];exact zj (zv _) (z2 3)
          · exact z3 (by omega)
          · exact z3 (by omega)
          · exact z3 (by omega)
          · rw [mul_comm (2:ℚ)];exact zj (z3 (by omega)) (z2 2)
          · exact z3 (by omega)
         have hdiv5:=zB (k:=4*Q) (m:=5*Q+d) (by omega) hrem5
         rw [show 5*Q+d - 4*Q=Q+d by omega] at hdiv5
         have hτk_sub:τk - (2*(p:ℚ)^d+(p:ℚ)^Q) =
          (τ0 - (zl p gaps+2*(p:ℚ)^(4*Q+d)+(p:ℚ)^(5*Q)))/(p:ℚ)^(4*Q):=by
          simp only[τk];rw [hsum_eq]
          have hpQ:(p:ℚ)^(4*Q) ≠ 0:=pow_ne_zero _ hp0
          have e1:(p:ℚ)^(4*Q+d)=(p:ℚ)^(4*Q)*(p:ℚ)^d:=by rw [pow_add]
          have e2:(p:ℚ)^(5*Q)=(p:ℚ)^(4*Q)*(p:ℚ)^Q:=by rw [← pow_add];congr 1;ring
          rw [e1,e2];field_simp [hpQ];ring
         rwa [hτk_sub]
       · rw [hd_sub,hg2_eq]
         have hw_eq:w=mStep p 1 1 (τk/(p:ℚ)):=by
          apply mul_left_cancel₀ hp0;rw [hw]
          have hden_ne:1+τk ≠ 0:=by
           have hr:res p (1+τk)=1:=hden_r
           exact fun h0=>by rw [h0,res_zero] at hr;exact zero_ne_one hr
          simp only[mStep,Int.cast_one,one_mul]
          rw [show (p:ℚ)*(τk/(p:ℚ)/((p:ℚ)*(τk/(p:ℚ))+1)) =
           ((p:ℚ)*(τk/(p:ℚ)))/((p:ℚ)*(τk/(p:ℚ))+1) by ring,
           mul_div_cancel₀ τk hp0,add_comm]
         rw [hw_eq]
    · rw [z8 (by omega) hl] at hres
      exact absurd hres (by simpa using h02)
end FullModules
def Mortal (L:List (ℤ × ℤ × ℤ × ℤ)):Prop:=
 ∃ w:List (Fin L.length),w ≠ [] ∧ (w.map fun i=>toMat (L.get i)).prod=0
section FinalModules
variable {p:ℕ} [hp:Fact p.Prime]
lemma z2Z {ι:Type*} (s:Finset ι) {f:ι → ℚ} (h:∀ i ∈ s,intAt p (f i)) :
 intAt p (∑ i ∈ s,f i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp only[Finset.sum_empty];exact z0r
 | insert a s ha ih =>
  rw [Finset.sum_insert ha]
  exact zL (h a (Finset.mem_insert_self a s)) (ih fun i hi=>h i (Finset.mem_insert_of_mem hi))
lemma z0d {ι:Type*} {k:ℕ} (s:Finset ι) {f:ι → ℚ} (h:∀ i ∈ s,dvdPow p k (f i)) :
 dvdPow p k (∑ i ∈ s,f i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp only[Finset.sum_empty];exact ⟨0,z0r,by ring⟩
 | insert a s ha ih =>
  rw [Finset.sum_insert ha]
  exact zh (h a (Finset.mem_insert_self a s)) (ih fun i hi=>h i (Finset.mem_insert_of_mem hi))
lemma scan_exact_res_and_step {u v:ℕ} {e a c:ℤ} {z rem:ℚ} {k:ℕ}
 (he:(e:ZMod p) ≠ 0) (hk:1 ≤ k) (hrem:dvdPow p (k+1) rem)
 (heD:inDelta e) (huv:u ≠ v)
 (hz:(p:ℚ)*z=(p:ℚ)^k*(e:ℚ)+rem)
 {t:ℕ} (ht:t ≤ k - 1) {ed:Edge} (hed:ed ∈ za u v e a c)
 {w:ℚ} (hstep:edgeLocalStep p ed ((dStep p 0)^[t] z) w) :
 (ed.2.1=u ∧ t+1 ≤ k - 1 ∧ w=(dStep p 0)^[t+1] z) ∨
 (ed.2.1=v ∧ t=k - 1 ∧ w=mStep p a c (dStep p e ((dStep p 0)^[k - 1] z))):=
 z1t he hk hrem huv hz hed ht hstep
lemma zK (a m:ℕ) (hm:1 ≤ m) :
 let Q:=a+1
 let S:ℚ:=∑ j ∈ Finset.range (m+1),(p:ℚ)^(j*Q)
 intAt p S ∧ res p S=1 ∧ S ≠ 0 ∧
 (p:ℚ)*XCode p a (m*Q - 1)=(p:ℚ)^Q - (p:ℚ)^((m+1)*Q)/S ∧
 dStep p 1 ((dStep p 0)^[Q - 1] (XCode p a (m*Q - 1))) = -((p:ℚ)^(m*Q - 1)/S):=by
 intro Q S
 have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
 have hQ:1 ≤ Q:=Nat.succ_pos a
 have h1Q:1 - (p:ℚ)^Q ≠ 0:=by
  have:(1:ℚ) < (p:ℚ)^Q:=one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by omega)
  linarith
 have h1mQ:1 - (p:ℚ)^((m+1)*Q) ≠ 0:=by
  have:(1:ℚ) < (p:ℚ)^((m+1)*Q):=
   one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by nlinarith)
  linarith
 have hSi:intAt p S:=z2Z _ fun j _=>zF (z2 p) _
 have hSr:res p S=1:=by
  change res p (∑ j ∈ Finset.range (m+1),(p:ℚ)^(j*Q))=1
  rw [Finset.sum_range_succ']
  rw [z0g (z2Z _ fun j _=>zF (z2 p) _)
   (by simp only[zero_mul,pow_zero];exact zn)]
  have hrest:res p (∑ j ∈ Finset.range m,(p:ℚ)^((j+1)*Q))=0:=
   zi le_rfl (z0d _ fun j _ =>
    z3 (Nat.mul_pos (Nat.succ_pos j) hQ))
  simp [hrest]
 have hSne:S ≠ 0:=fun h0=>by rw [h0,res_zero] at hSr;exact zero_ne_one hSr
 have hgeom:(1 - (p:ℚ)^Q)*S=1 - (p:ℚ)^((m+1)*Q):=by
  have hg:=geom_sum_mul ((p:ℚ)^Q) (m+1)
  have hr:S=∑ j ∈ Finset.range (m+1),((p:ℚ)^Q)^j:=
   Finset.sum_congr rfl fun j _=>by rw [← pow_mul,mul_comm]
  rw [hr];have:((p:ℚ)^Q)^(m+1)=(p:ℚ)^((m+1)*Q):=by rw [← pow_mul,mul_comm]
  linarith [hg,this]
 have hpX:(p:ℚ)*XCode p a (m*Q - 1)=(p:ℚ)^Q - (p:ℚ)^((m+1)*Q)/S:=by
  have hmQ:1 ≤ m*Q:=Nat.mul_pos hm hQ
  have h1:m*Q - 1+1=m*Q:=Nat.sub_add_cancel hmQ
  have h2:a+(m*Q - 1)+2=(m+1)*Q:=by
   have:(m+1)*Q=Q+m*Q:=by ring
   omega
  have hpa:(p:ℚ)*(p:ℚ)^a=(p:ℚ)^Q:=by simp only[Q,pow_succ']
  simp only[XCode,h1,h2]
  rw [show (p:ℚ)*((p:ℚ)^a*(1 - (p:ℚ)^(m*Q))/(1 - (p:ℚ)^((m+1)*Q))) =
   ((p:ℚ)*(p:ℚ)^a)*(1 - (p:ℚ)^(m*Q))/(1 - (p:ℚ)^((m+1)*Q)) by ring,hpa]
  have hmul:(p:ℚ)^((m+1)*Q)=(p:ℚ)^Q*(p:ℚ)^(m*Q):=by
   rw [← pow_add];congr 1;ring
  have hsub:(1 - (p:ℚ)^Q)*(S - (p:ℚ)^(m*Q))=1 - (p:ℚ)^(m*Q):=by
   linear_combination hgeom+hmul
  field_simp [h1mQ,hSne]
  calc (p:ℚ)^Q*(1 - (p:ℚ)^(m*Q))*S
   = (p:ℚ)^Q*((1 - (p:ℚ)^Q)*(S - (p:ℚ)^(m*Q)))*S:=by rw [hsub]
   _=((1 - (p:ℚ)^Q)*S)*((p:ℚ)^Q*S - (p:ℚ)^Q*(p:ℚ)^(m*Q)):=by ring
   _=(1 - (p:ℚ)^((m+1)*Q))*((p:ℚ)^Q*S - (p:ℚ)^((m+1)*Q)):=by rw [hgeom,← hmul]
   _=_:=by ring
 refine ⟨hSi,hSr,hSne,hpX,?_⟩
 have ha:=z0b (p:=p) (z:=XCode p a (m*Q - 1)) (k:=Q) (e:=1) hQ
  (rem:=-((p:ℚ)^((m+1)*Q)/S)) (by rw [hpX];ring)
 apply mul_left_cancel₀ hp0
 rw [ha]
 have hQ0:(p:ℚ)^Q ≠ 0:=pow_ne_zero Q hp0
 have h1:(p:ℚ)^((m+1)*Q)=(p:ℚ)^Q*(p:ℚ)^(m*Q):=by
  rw [← pow_add];congr 1;ring
 have h2:(p:ℚ)^(m*Q)=(p:ℚ)*(p:ℚ)^(m*Q - 1):=by
  rw [← pow_succ',Nat.sub_add_cancel (Nat.mul_pos hm hQ)]
 rw [h1,h2];field_simp [hp0,hQ0,hSne]
lemma z0A {S:ℚ} (hSi:intAt p S) (hSr:res p S=1) (k:ℕ) :
 zV p (-((p:ℚ)^k/S)):=by
 have hl:=z2A (zA (zq (p:=p) (k:=k) (e:=1) (by simp))
  hSi (by rw [hSr];exact one_ne_zero))
 simp only[hSr,inv_one,mul_one,Int.cast_one] at hl
 by_cases hk:k=0
 · subst hk
   exact ⟨zb hl,-1,by simp [inDelta],by rw [Int.cast_neg,Int.cast_one];exact zc hl⟩
 · exact ⟨zb hl,0,by simp [inDelta],by
    simpa using z8 (Nat.pos_of_ne_zero hk) hl⟩
lemma zu {S:ℚ} (hSi:intAt p S) (hSr:res p S=1) (k:ℕ) :
 zw p k (-1) (-((p:ℚ)^k/S)):=by
 have hl:=z2A (zA (zq (p:=p) (k:=k) (e:=1) (by simp))
  hSi (by rw [hSr];exact one_ne_zero))
 simpa [hSr] using hl
lemma z04 {S:ℚ} (k:ℕ) :
 dStep p 0 (-((p:ℚ)^(k+1)/S)) = -((p:ℚ)^k/S):=by
 have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
 simp only[dStep,Int.cast_zero,sub_zero,pow_succ];field_simp [hp0]
lemma z0q {S:ℚ} (hSi:intAt p S) (hSr:res p S=1) {k:ℕ} (hk:1 ≤ k)
 (hSsub:intAt p (S - (p:ℚ)^k) ∧ res p (S - (p:ℚ)^k)=1) :
 mStep p 1 1 (dStep p 0 (-((p:ℚ)^k/S))) = -((p:ℚ)^(k - 1)/(S - (p:ℚ)^k)):=by
 have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
 have hSne:S ≠ 0:=fun h0=>by rw [h0,res_zero] at hSr;exact zero_ne_one hSr
 have hS'ne:S - (p:ℚ)^k ≠ 0:=by
  intro h0;have hr:=hSsub.2;rw [h0,res_zero] at hr;exact zero_ne_one hr
 have hpow:(p:ℚ)^k=(p:ℚ)*(p:ℚ)^(k - 1):=by
  rw [← pow_succ',Nat.sub_add_cancel hk]
 have hd:dStep p 0 (-((p:ℚ)^k/S)) = -((p:ℚ)^(k - 1)/S):=by
  rw [hpow];simp only[dStep,Int.cast_zero,sub_zero];field_simp [hp0,hSne]
 rw [hd];simp only[mStep,Int.cast_one,one_mul]
 field_simp [hSne,hS'ne]
 rw [show -((p:ℚ)^(k - 1)*(p:ℚ))+S=S - (p:ℚ)^k by rw [hpow];ring];field_simp [hS'ne]
lemma z0T {H:ℚ} {r:ℕ} (hr:1 ≤ r) (hHd:dvdPow p 1 H) :
 let y:ℚ:=-((p:ℚ)^(r - 1)/(1+H))
 intAt p (1+H) ∧ res p (1+H)=1 ∧
 (p:ℚ)*y=(p:ℚ)^r*(-1:ℚ)+(p:ℚ)^r*H/(1+H) ∧
 dvdPow p (r+1) ((p:ℚ)^r*H/(1+H)) ∧
 mStep p 1 (-2) (dStep p (-1) ((dStep p 0)^[r - 1] y))=(H/(1 - H))/(p:ℚ):=by
 intro y
 have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
 have hDi:intAt p (1+H):=zL zn (zW hHd)
 have hDr:res p (1+H)=1:=by
  rw [z0g zn (zW hHd),res_one,zi le_rfl hHd,add_zero]
 have hDne:1+H ≠ 0:=fun h0=>by rw [h0,res_zero] at hDr;exact zero_ne_one hDr
 have hMi:intAt p (1 - H):=z03 zn (zW hHd)
 have hMr:res p (1 - H)=1:=by
  rw [z0D zn (zW hHd),res_one,zi le_rfl hHd,sub_zero]
 have hMne:1 - H ≠ 0:=fun h0=>by rw [h0,res_zero] at hMr;exact zero_ne_one hMr
 have hpy:(p:ℚ)*y=(p:ℚ)^r*(-1:ℚ)+(p:ℚ)^r*H/(1+H):=by
  have hpow:(p:ℚ)^r=(p:ℚ)*(p:ℚ)^(r - 1):=by
   rw [← pow_succ',Nat.sub_add_cancel hr]
  simp only[y,hpow];field_simp [hDne];ring
 have hrem:dvdPow p (r+1) ((p:ℚ)^r*H/(1+H)):=
  zI (z08 (zv r) hHd) hDi (by rw [hDr];exact one_ne_zero)
 refine ⟨hDi,hDr,hpy,hrem,?_⟩
 have hmark:=z0b (p:=p) (z:=y) (k:=r) (e:=-1) hr (by simpa using hpy)
 have hpr:(p:ℚ)^r ≠ 0:=pow_ne_zero r hp0
 have hd_eq:dStep p (-1) ((dStep p 0)^[r - 1] y)=H/(1+H)/(p:ℚ):=by
  apply mul_left_cancel₀ hp0
  rw [hmark];field_simp [hp0,hpr,hDne]
 rw [hd_eq];simp only[mStep,Int.cast_one,Int.cast_neg,Int.cast_ofNat,one_mul,neg_mul]
 have hden2 : -(2*(p:ℚ)*(H/(1+H)/(p:ℚ)))+1=(1 - H)/(1+H):=by
  field_simp [hp0,hDne];ring
 rw [hden2];field_simp [hp0,hDne,hMne]
lemma z0m {τ:ℚ} {g:ℕ} {rem:ℚ} (hg:1 ≤ g)
 (hτ:τ=(p:ℚ)^g+rem) :
 (p:ℚ)*(τ/(p:ℚ))=(p:ℚ)^g*(1:ℚ)+rem ∧
 dStep p 1 ((dStep p 0)^[g - 1] (τ/(p:ℚ)))=(rem/(p:ℚ)^g)/(p:ℚ):=by
 have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
 have hpt:(p:ℚ)*(τ/(p:ℚ))=(p:ℚ)^g*(1:ℚ)+rem:=by
  rw [mul_div_cancel₀ τ hp0,hτ];ring
 refine ⟨hpt,?_⟩
 have ha:=z0b (p:=p) (z:=τ/(p:ℚ)) (k:=g) (e:=1) hg hpt
 apply mul_left_cancel₀ hp0
 rw [ha,mul_div_cancel₀ _ hp0]
lemma zz {u v:ℕ} {τ rem:ℚ} {D:ℕ} {r:ℤ}
 (hD:1 ≤ D) (hr:(r:ZMod p) ≠ 0) (hr1:(r:ZMod p) ≠ ((1:ℤ):ZMod p))
 (hrD:inDelta r) (hrem:dvdPow p (D+1) rem)
 (hτ:τ=(p:ℚ)^D*(r:ℚ)+rem) :
 (∀ t ≤ D - 1,zV p ((dStep p 0)^[t] (τ/(p:ℚ)))) ∧
 (∀ t ≤ D - 1,∀ ed ∈ za u v 1 1 0,∀ w,
  edgeLocalStep p ed ((dStep p 0)^[t] (τ/(p:ℚ))) w →
  ed.2.1=u ∧ t+1 ≤ D - 1 ∧ w=(dStep p 0)^[t+1] (τ/(p:ℚ))):=by
 have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
 have hpt:(p:ℚ)*(τ/(p:ℚ))=(p:ℚ)^D*(r:ℚ)+rem:=by
  rw [mul_div_cancel₀ τ hp0,hτ]
 exact z2s hr hr1 (by simp) hD hrem hrD hpt
lemma z0h (n t:ℕ) (ht:t ≤ n) :
 zV p ((dStep p 0)^[t] (zCode p n)):=by
 rw [zX,zCode]
 have hp0:(p:ℚ)^t ≠ 0:=pow_ne_zero t (by exact_mod_cast hp.out.ne_zero)
 have hpn:(p:ℚ)^n=(p:ℚ)^t*(p:ℚ)^(n - t):=by
  rw [← pow_add,Nat.add_sub_of_le ht]
 have heq:(p:ℚ)^n/(1 - (p:ℚ)^(n+1))/(p:ℚ)^t =
  (p:ℚ)^(n - t)/(1 - (p:ℚ)^(n+1)):=by rw [hpn];field_simp [hp0]
 rw [heq];exact z0Q n t ht
lemma zCode_scan_step {u v:ℕ} (huv:u ≠ v) (n t:ℕ) (ht:t ≤ n)
 {ed:Edge} (hed:ed ∈ za u v 1 1 0) {w:ℚ}
 (hstep:edgeLocalStep p ed ((dStep p 0)^[t] (zCode p n)) w) :
 (ed.2.1=u ∧ t+1 ≤ n ∧ w=(dStep p 0)^[t+1] (zCode p n)) ∨
 (ed.2.1=v ∧ t=n ∧ w=zCode p n):=by
 have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
 have hl:=z0s (p:=p) n
 have hcur:=zd hl ht
 have h01:((0:ℤ):ZMod p) ≠ ((1:ℤ):ZMod p):=by
  rw [Int.cast_zero,Int.cast_one];exact zero_ne_one
 have hmid:∀ x,mStep p 1 0 x=x:=fun x=>by simp [mStep]
 rcases hstep with ⟨_,hres,rfl⟩
 simp only[za,List.mem_cons,List.not_mem_nil,or_false] at hed
 rcases hed with rfl | rfl
 · by_cases hEq:t=n
   · subst hEq;rw [Nat.sub_self] at hcur;rw [zc hcur] at hres
     exact absurd hres.symm (by simpa using h01)
   · left;exact ⟨rfl,by omega,by simp [hmid,Function.iterate_succ_apply']⟩
 · by_cases hEq:t=n
   · subst hEq;right;refine ⟨rfl,rfl,?_⟩
     simp only[hmid,zX,zCode]
     have hpt0:(p:ℚ)^t ≠ 0:=pow_ne_zero t hp0
     rw [show (p:ℚ)^t/(1 - (p:ℚ)^(t+1))/(p:ℚ)^t =
      1/(1 - (p:ℚ)^(t+1)) by field_simp [hpt0]]
     exact zp (p:=p) (t+1) (Nat.succ_pos t)
   · rw [z8 (by omega) hcur] at hres
     exact absurd hres (by simpa using h01)
def con2Inv (p b n:ℕ) (s:ℕ) (u:ℚ):Prop:=
 frontInv2 p n b 5 s u ∨
 (s=b+7 ∧ ∃ (k:ℕ) (r:ℤ) (z:ℚ) (t:ℕ),
  1 ≤ k ∧ (r=4 ∨ r=3 ∨ r = -1) ∧ zw p (k - 1) r z ∧ t ≤ k - 1 ∧ u=(dStep p 0)^[t] z) ∨
 (∃ a:ℕ,n=5*a+4 ∧
  let Q:=a+1
  let S2:ℚ:=∑ j ∈ Finset.range 3,(p:ℚ)^(j*Q)
  (s=b+7 ∧ ∃ t ≤ Q - 1,u=(dStep p 0)^[t] (mStep p 1 (-1) (XCode p a (4*Q - 1)))) ∨
  (s=b+8 ∧ ∃ t ≤ Q - 1,u=(dStep p 0)^[t] (mStep p 1 (-1) (XCode p a (3*Q - 1)))) ∨
  (s=b+9 ∧ ∃ t ≤ Q - 1,u=(dStep p 0)^[t] (XCode p a (2*Q - 1))) ∨
  (s=b+10 ∧ ∃ d1 ≤ 2*Q - 1,u = -((p:ℚ)^(2*Q - 1 - d1)/S2)) ∨
  (s=b+11 ∧ ∃ r1:ℕ,1 ≤ r1 ∧ r1 < 2*Q ∧
   ∃ t ≤ r1 - 1,u=(dStep p 0)^[t] (-((p:ℚ)^(r1 - 1)/(S2 - (p:ℚ)^r1)))) ∨
  (∃ r1:ℕ,1 ≤ r1 ∧ r1 < 2*Q ∧
   let H:ℚ:=(p:ℚ)^Q+(p:ℚ)^(2*Q) - (p:ℚ)^r1
   let τ:ℚ:=H/(1 - H)
   (s=b+12 ∧
    ((r1=Q ∧ ∃ t ≤ 2*Q - 1,u=(dStep p 0)^[t] (zCode p (2*Q - 1))) ∨
     (r1 < Q ∧ ∃ t ≤ r1 - 1,u=(dStep p 0)^[t] (τ/(p:ℚ))) ∨
     (Q < r1 ∧ ∃ t ≤ Q - 1,u=(dStep p 0)^[t] (τ/(p:ℚ))))) ∨
   (s=b+13 ∧
    ((r1=Q ∧ ∃ t ≤ 2*Q - 1,u=(dStep p 0)^[t] (zCode p (2*Q - 1))) ∨
     (Q < r1 ∧ ∃ rem,dvdPow p (r1 - Q+1) rem ∧
      ∃ t ≤ r1 - Q - 1,u=(dStep p 0)^[t] (((p:ℚ)^(r1 - Q)*(-1:ℚ)+rem)/(p:ℚ)))))))
lemma z3h {K idx:ℕ} {ins:zD} (hp7:7 ≤ p) (hk:ins.2.2=5)
 (hsrc:ins.1 < K) (hdst:ins.2.1 < K) (n:ℕ) :
 (∀ s u,con2Inv p (z5 K idx) n s u → zV p u) ∧
 (∀ ed ∈ z4 K p idx ins,∀ s u v,
  ((s=ins.1 ∧ u=zCode p n) ∨ con2Inv p (z5 K idx) n s u) →
  ed.1=s → edgeLocalStep p ed u v →
  (ed.2.1=ins.2.1 ∧ ∃ a,n=5*a+4 ∧ v=zCode p (2*a+1)) ∨
   con2Inv p (z5 K idx) n ed.2.1 v):=by
 set b:=z5 K idx
 have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
 have h1ne:((1:ℤ):ZMod p) ≠ 0:=by simp
 have hm1ne:((-1:ℤ):ZMod p) ≠ 0:=by simp
 have hm1_1:((-1:ℤ):ZMod p) ≠ ((1:ℤ):ZMod p):=by
  intro h;have:=z09 hp7 (by simp) (by simp) h;omega
 have h4ne:((4:ℤ):ZMod p) ≠ 0:=zS (p:=p) (n:=4) (by norm_num) (by omega)
 have h3ne:((3:ℤ):ZMod p) ≠ 0:=zS (p:=p) (n:=3) (by norm_num) (by omega)
 have h41:((4:ℤ):ZMod p) ≠ ((1:ℤ):ZMod p):=by
  intro h;have:=z09 hp7 (by simp) (by simp) h;omega
 have h31:((3:ℤ):ZMod p) ≠ ((1:ℤ):ZMod p):=by
  intro h;have:=z09 hp7 (by simp) (by simp) h;omega
 have hmid:∀ x,mStep p 1 0 x=x:=fun x=>by simp [mStep]
 have hS2_sub:∀ a r1,1 ≤ r1 →
  let Q:=a+1
  let S2:ℚ:=∑ j ∈ Finset.range 3,(p:ℚ)^(j*Q)
  let H:ℚ:=(p:ℚ)^Q+(p:ℚ)^(2*Q) - (p:ℚ)^r1
  S2 - (p:ℚ)^r1=1+H ∧ dvdPow p 1 H ∧ intAt p (1+H) ∧ res p (1+H)=1:=by
  intro a r1 hr1 Q S2 H
  have hS2_exp:S2=1+(p:ℚ)^Q+(p:ℚ)^(2*Q):=by
   simp [S2,Finset.sum_range_succ]
  have hHd:dvdPow p 1 H:=
   zE (zh (z3 (Nat.succ_pos a)) (z3 (by omega))) (z3 hr1)
  refine ⟨by rw [hS2_exp];simp only[H];ring,hHd,zL zn (zW hHd),?_⟩
  rw [z0g zn (zW hHd),res_one,zi le_rfl hHd,add_zero]
 refine ⟨?_,?_⟩
 ·
  rintro s u (hf | ⟨_,k,r,z,t,hk1,hr,hzl,ht,rfl⟩ | ⟨a,_,hc⟩)
  · exact z0u hp7 hf
  · have hl:=zd hzl ht
    by_cases hEq:t=k - 1
    · subst hEq;rw [Nat.sub_self] at hl
      have hrD:inDelta r:=by rcases hr with rfl | rfl | rfl <;> simp [inDelta]
      exact ⟨zb hl,r,hrD,zc hl⟩
    · exact ⟨zb hl,0,by simp [inDelta],by rw [Int.cast_zero];exact z8 (by omega) hl⟩
  · set Q:=a+1
    have hQ:1 ≤ Q:=Nat.succ_pos a
    rcases hc with ⟨_,t,ht,rfl⟩ | ⟨_,t,ht,rfl⟩ | ⟨_,t,ht,rfl⟩ |
     ⟨_,d1,hd1,rfl⟩ | ⟨_,r1,hr1,hr1lt,t,ht,rfl⟩ | ⟨r1,hr1,hr1lt,hc12 | hc13⟩
    · have hbl:=z0a (p:=p) a 4 (by omega)
      have hd:dvdPow p (Q+1) (∑ j ∈ Finset.range 3,(p:ℚ)^((j+2)*Q)):=
       z0d _ fun j _=>z3 (by nlinarith)
      exact zN h1ne hQ hd (by simp [inDelta]) (by simpa only [Int.cast_one,mul_one,Nat.reduceSub] using hbl.1) t ht
    · have hbl:=z0a (p:=p) a 3 (by omega)
      have hd:dvdPow p (Q+1) (∑ j ∈ Finset.range 2,(p:ℚ)^((j+2)*Q)):=
       z0d _ fun j _=>z3 (by nlinarith)
      exact zN h1ne hQ hd (by simp [inDelta]) (by simpa only [Int.cast_one,mul_one,Nat.reduceSub] using hbl.1) t ht
    · obtain ⟨hSi,hSr,_,hpX,_⟩:=zK (p:=p) a 2 (by omega)
      have hd:dvdPow p (Q+1) (-((p:ℚ)^(3*Q)/∑ j ∈ Finset.range 3,(p:ℚ)^(j*Q))):=
       z0z (zI (z3 (by omega)) hSi (by rw [hSr];exact one_ne_zero))
      exact zN h1ne hQ hd (by simp [inDelta]) (by rw [hpX];ring) t ht
    · obtain ⟨hSi,hSr,_,_,_⟩:=zK (p:=p) a 2 (by omega)
      exact z0A hSi hSr (2*Q - 1 - d1)
    · obtain ⟨heq,_,hDi,hDr⟩:=hS2_sub a r1 hr1
      have hl:=zd (zu hDi hDr (r1 - 1)) ht
      rw [← heq] at hl
      by_cases hEq:t=r1 - 1
      · subst hEq;rw [Nat.sub_self] at hl
        exact ⟨zb hl,-1,by simp [inDelta],by rw [Int.cast_neg,Int.cast_one];exact zc hl⟩
      · exact ⟨zb hl,0,by simp [inDelta],by rw [Int.cast_zero];exact z8 (by omega) hl⟩
    · have hrc:=z1s (p:=p) a r1 hp7 hr1 hr1lt
      rcases hc12.2 with ⟨_,t,ht,rfl⟩ | ⟨hlt,t,ht,rfl⟩ | ⟨hgt,t,ht,rfl⟩
      · exact z0h (2*Q - 1) t ht
      · obtain ⟨rem,hrem,hτ⟩:=hrc.2.1 hlt
        exact (zz (u:=b+12) (v:=b+13) hr1 hm1ne hm1_1
         (by simp [inDelta]) hrem hτ).1 t ht
      · obtain ⟨rem,hrem,hτ⟩:=hrc.2.2 hgt
        have hrem':dvdPow p (Q+1) ((p:ℚ)^r1*(-1:ℚ)+rem):=
         zh (by simpa [Int.cast_neg,Int.cast_one] using zj (p:=p) (z3 (by omega)) (zf (-1)))
          (dvdPow_mono (by omega) hrem)
        have hpt:(p:ℚ)*(((p:ℚ)^Q+((p:ℚ)^r1*(-1:ℚ)+rem))/(p:ℚ)) =
         (p:ℚ)^Q*(1:ℚ)+((p:ℚ)^r1*(-1:ℚ)+rem):=by
         rw [mul_div_cancel₀ _ hp0];ring
        rw [hτ];exact zN h1ne hQ hrem' (by simp [inDelta]) hpt t ht
    · rcases hc13.2 with ⟨_,t,ht,rfl⟩ | ⟨hgt,rem,hrem,t,ht,rfl⟩
      · exact z0h (2*Q - 1) t ht
      · exact (zz (u:=b+13) (v:=ins.2.1) (by omega) hm1ne hm1_1
         (by simp [inDelta]) hrem rfl).1 t ht
 ·
  intro ed hed s u v hstate heds hstep
  have hE:z4 K p idx ins =
   frontEdges ins.1 (b+7) b 5 (-1) 1 ++
   za (b+7) (b+8) 1 1 0 ++
   za (b+8) (b+9) 1 1 1 ++
   za (b+9) (b+10) 1 1 0 ++
   [(b+10,b+10,0,1,0),(b+10,b+11,0,1,1)] ++
   za (b+11) (b+12) (-1) 1 (-2) ++
   za (b+12) (b+13) 1 1 0 ++
   za (b+13) ins.2.1 1 1 0:=by
   rcases ins with ⟨si,di,ki⟩;simp only at hk;subst hk
   simp [z4,frontEdges,za,b,List.range_succ]
  have hsb:∀ i,i < 16 → ins.1 ≠ b+i:=fun i _=>by simp [b,z5];omega
  have hfront_iff:∀ s x,((s=ins.1 ∧ x=zCode p n) ∨ con2Inv p b n s x) →
   s=ins.1 ∨ (b ≤ s ∧ s ≤ b+6) →
   (s=ins.1 ∧ x=zCode p n) ∨ frontInv2 p n b 5 s x:=by
   rintro s x (h0 | hf | ⟨hs,_⟩ | ⟨a,_,hc⟩) hb'
   · exact Or.inl h0
   · exact Or.inr hf
   · rcases hb' with he | ⟨hlo,hhi⟩
     · subst he;simp [b,z5] at hs;omega
     · simp [b,z5] at hs hhi;omega
   · rcases hc with ⟨hs,_⟩ | ⟨hs,_⟩ | ⟨hs,_⟩ | ⟨hs,_⟩ | ⟨hs,_⟩ | ⟨_,_,_,⟨hs,_⟩ | ⟨hs,_⟩⟩ <;>
      (rcases hb' with he | ⟨hlo,hhi⟩
       · subst he;simp [b,z5] at hs;omega
       · simp [b,z5] at hs hhi;omega)
  have hed_src:∀ e' ∈ frontEdges ins.1 (b+7) b 5 (-1) 1,
   e'.1=ins.1 ∨ (b ≤ e'.1 ∧ e'.1 ≤ b+6):=by
   intro e' he'
   simp only[frontEdges,List.mem_append,List.mem_flatMap,List.mem_range,
    List.mem_cons,List.not_mem_nil,or_false] at he'
   rcases he' with ((rfl | rfl | rfl | rfl) | ⟨i,hi,rfl | rfl⟩) | (rfl | rfl | rfl | rfl) <;>
    first | exact Or.inl rfl | (right;omega)
  rw [hE] at hed
  simp only[List.mem_append] at hed
  rcases hed with (((((((hf | hs7) | hs8) | hs9) | hs10) | hs11) | hs12) | hs13)
  ·
   have hst0:=hfront_iff s u hstate (heds ▸ hed_src ed hf)
   rcases front_sound hp7 (Or.inr (Or.inr rfl)) (by simp [b,z5];omega)
    hf hst0 heds hstep with hstay | ⟨hdst',c,hc1,hcn,hres⟩
   · exact Or.inr (Or.inl hstay)
   · rcases hres with ⟨hc4,hv⟩ | ⟨_,hlt,hgt,τ5,hτ5,hv⟩
     · right;right;right
       have ha:n=5*(n - c)+4:=by omega
       refine ⟨n - c,ha,Or.inl ⟨hdst',0,Nat.zero_le _,?_⟩⟩
       rw [hv,z0L]
       simp only[Function.iterate_zero,id_eq]
       norm_num
     · set d:=c - (n - c+1)
       have hQ:1 ≤ n - c+1:=Nat.succ_pos _
       have hd1:1 ≤ d:=by omega
       have hdQ:d < n - c+1:=by omega
       have hcf:=z16 (p:=p) hQ hd1 hdQ hp7 hτ5
       right;right;left
       refine ⟨hdst',?_⟩
       rcases hcf with ⟨hl,_⟩ | ⟨hl,_⟩ | ⟨hl,_⟩
       · exact ⟨d,4,_,0,hd1,Or.inl rfl,by simpa using hl,Nat.zero_le _,by simpa [hv]⟩
       · exact ⟨d,3,_,0,hd1,Or.inr (Or.inl rfl),by simpa using hl,Nat.zero_le _,by simpa [hv]⟩
       · exact ⟨n - c+1 - d,-1,_,0,by omega,Or.inr (Or.inr rfl),by simpa using hl,Nat.zero_le _,by simpa [hv]⟩
  ·
   have hs:s=b+7:=by
    simp only[za,List.mem_cons,List.not_mem_nil,or_false] at hs7
    rcases hs7 with rfl | rfl <;> exact heds.symm
   subst hs
   rcases hstate with ⟨he,_⟩ | hf | ⟨_,k,r,z,t,hk1,hr,hzl,ht,rfl⟩ | ⟨a,ha,hc⟩
   · exact absurd he.symm (hsb 7 (by omega))
   · rcases hf with ⟨h,_⟩ | ⟨_,_,_,i,_,hik,h,_⟩ | ⟨h,_⟩ <;> omega
   ·
    have hrne:(r:ZMod p) ≠ 0:=by rcases hr with rfl | rfl | rfl <;> first | exact h4ne | exact h3ne | exact hm1ne
    have hre:(r:ZMod p) ≠ ((1:ℤ):ZMod p):=by rcases hr with rfl | rfl | rfl <;> first | exact h41 | exact h31 | exact hm1_1
    have hcur:=zd hzl ht
    rcases hstep with ⟨_,hres,rfl⟩
    simp only[za,List.mem_cons,List.not_mem_nil,or_false] at hs7
    rcases hs7 with rfl | rfl
    · by_cases hEq:t=k - 1
      · subst hEq;rw [Nat.sub_self] at hcur;rw [zc hcur] at hres
        rw [Int.cast_zero] at hres;exact absurd hres hrne
      · right;right;left;exact ⟨rfl,k,r,z,t+1,hk1,hr,hzl,by omega,
         by simp [hmid,Function.iterate_succ_apply']⟩
    · by_cases hEq:t=k - 1
      · subst hEq;rw [Nat.sub_self] at hcur;rw [zc hcur] at hres
        exact absurd hres hre
      · rw [z8 (by omega) hcur] at hres
        exact absurd hres.symm h1ne
   · rcases hc with ⟨_,t,ht,rfl⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,_,_,⟨h,_⟩ | ⟨h,_⟩⟩
     · have hbl:=z0a (p:=p) a 4 (by omega)
       have hQ:1 ≤ a+1:=Nat.succ_pos a
       have hd:dvdPow p (a+1+1) (∑ j ∈ Finset.range 3,(p:ℚ)^((j+2)*(a+1))):=
        z0d _ fun j _=>z3 (by nlinarith)
       rcases scan_exact_res_and_step h1ne hQ hd (by simp [inDelta]) (by omega)
        (by simpa using hbl.1) ht hs7 hstep with ⟨hd',ht',hv⟩ | ⟨hd',ht',hv⟩
       · right;right;right;exact ⟨a,ha,Or.inl ⟨hd',t+1,ht',hv⟩⟩
       · right;right;right;refine ⟨a,ha,Or.inr (Or.inl ⟨hd',0,Nat.zero_le _,?_⟩)⟩
         rw [hv,hmid,hbl.2.2]
         have hT:=z0G (p:=p) a 3 (by omega)
         simp only[Function.iterate_zero,id_eq];rw [hT]
     all_goals omega
  ·
   have hs:s=b+8:=by
    simp only[za,List.mem_cons,List.not_mem_nil,or_false] at hs8
    rcases hs8 with rfl | rfl <;> exact heds.symm
   subst hs
   rcases hstate with ⟨he,_⟩ | hf | ⟨h,_⟩ | ⟨a,ha,hc⟩
   · exact absurd he.symm (hsb 8 (by omega))
   · rcases hf with ⟨h,_⟩ | ⟨_,_,_,i,_,hik,h,_⟩ | ⟨h,_⟩ <;> omega
   · omega
   · rcases hc with ⟨h,_⟩ | ⟨_,t,ht,rfl⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,_,_,⟨h,_⟩ | ⟨h,_⟩⟩
     · omega
     · have hbl:=z0a (p:=p) a 3 (by omega)
       have hQ:1 ≤ a+1:=Nat.succ_pos a
       have hd:dvdPow p (a+1+1) (∑ j ∈ Finset.range 2,(p:ℚ)^((j+2)*(a+1))):=
        z0d _ fun j _=>z3 (by nlinarith)
       rcases scan_exact_res_and_step h1ne hQ hd (by simp [inDelta]) (by omega)
        (by simpa using hbl.1) ht hs8 hstep with ⟨hd',ht',hv⟩ | ⟨hd',ht',hv⟩
       · right;right;right;exact ⟨a,ha,Or.inr (Or.inl ⟨hd',t+1,ht',hv⟩)⟩
       · right;right;right;refine ⟨a,ha,Or.inr (Or.inr (Or.inl ⟨hd',0,Nat.zero_le _,?_⟩))⟩
         rw [hv,hbl.2.1];simp
     all_goals omega
  ·
   have hs:s=b+9:=by
    simp only[za,List.mem_cons,List.not_mem_nil,or_false] at hs9
    rcases hs9 with rfl | rfl <;> exact heds.symm
   subst hs
   rcases hstate with ⟨he,_⟩ | hf | ⟨h,_⟩ | ⟨a,ha,hc⟩
   · exact absurd he.symm (hsb 9 (by omega))
   · rcases hf with ⟨h,_⟩ | ⟨_,_,_,i,_,hik,h,_⟩ | ⟨h,_⟩ <;> omega
   · omega
   · rcases hc with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,t,ht,rfl⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,_,_,⟨h,_⟩ | ⟨h,_⟩⟩
     · omega
     · omega
     · obtain ⟨hSi,hSr,_,hpX,hfin⟩:=zK (p:=p) a 2 (by omega)
       have hQ:1 ≤ a+1:=Nat.succ_pos a
       have hd:dvdPow p (a+1+1) (-((p:ℚ)^(3*(a+1))/∑ j ∈ Finset.range 3,(p:ℚ)^(j*(a+1)))):=
        z0z (zI (z3 (by omega)) hSi (by rw [hSr];exact one_ne_zero))
       rcases scan_exact_res_and_step h1ne hQ hd (by simp [inDelta]) (by omega)
        (by rw [hpX];ring) ht hs9 hstep with ⟨hd',ht',hv⟩ | ⟨hd',ht',hv⟩
       · right;right;right;exact ⟨a,ha,Or.inr (Or.inr (Or.inl ⟨hd',t+1,ht',hv⟩))⟩
       · right;right;right;refine ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inl ⟨hd',0,Nat.zero_le _,?_⟩)))⟩
         rw [hv,hmid,hfin];simp
     all_goals omega
  ·
   simp only[List.mem_cons,List.not_mem_nil,or_false] at hs10
   have hs:s=b+10:=by rcases hs10 with rfl | rfl <;> exact heds.symm
   subst hs
   rcases hstate with ⟨he,_⟩ | hf | ⟨h,_⟩ | ⟨a,ha,hc⟩
   · exact absurd he.symm (hsb 10 (by omega))
   · rcases hf with ⟨h,_⟩ | ⟨_,_,_,i,_,hik,h,_⟩ | ⟨h,_⟩ <;> omega
   · omega
   · rcases hc with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,d1,hd1,rfl⟩ | ⟨h,_⟩ | ⟨_,_,_,⟨h,_⟩ | ⟨h,_⟩⟩
     · omega
     · omega
     · omega
     · obtain ⟨hSi,hSr,_,_,_⟩:=zK (p:=p) a 2 (by omega)
       set Q:=a+1
       set k:=2*Q - 1 - d1
       rcases hstep with ⟨_,hres,rfl⟩
       rcases hs10 with rfl | rfl
       · by_cases hk0:k=0
         · have hl:=zu hSi hSr 0;rw [hk0] at hres
           rw [zc hl] at hres;exact absurd hres.symm (by simpa using hm1ne)
         · right;right;right
           refine ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,d1+1,by omega,?_⟩)))⟩
           rw [hmid,show k=(2*Q - 1 - (d1+1))+1 by omega]
           exact z04 _
       · by_cases hk0:k=0
         · have hl:=zu hSi hSr 0;rw [hk0] at hres
           rw [zc hl] at hres;exact absurd hres.symm (by simpa using hm1ne)
         · set r1:=k
           have hr1:1 ≤ r1:=Nat.pos_of_ne_zero hk0
           have hr1lt:r1 < 2*Q:=by omega
           obtain ⟨heq,_,hDi,hDr⟩:=hS2_sub a r1 hr1
           right;right;right
           refine ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,r1,hr1,hr1lt,0,Nat.zero_le _,?_⟩))))⟩
           have htinv:=z0q hSi hSr hr1 (by rw [heq];exact ⟨hDi,hDr⟩)
           simpa only [Function.iterate_zero,id_eq] using htinv
     all_goals omega
  ·
   have hs:s=b+11:=by
    simp only[za,List.mem_cons,List.not_mem_nil,or_false] at hs11
    rcases hs11 with rfl | rfl <;> exact heds.symm
   subst hs
   rcases hstate with ⟨he,_⟩ | hf | ⟨h,_⟩ | ⟨a,ha,hc⟩
   · exact absurd he.symm (hsb 11 (by omega))
   · rcases hf with ⟨h,_⟩ | ⟨_,_,_,i,_,hik,h,_⟩ | ⟨h,_⟩ <;> omega
   · omega
   · rcases hc with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,r1,hr1,hr1lt,t,ht,rfl⟩ | ⟨_,_,_,⟨h,_⟩ | ⟨h,_⟩⟩
     · omega
     · omega
     · omega
     · omega
     · obtain ⟨heq,hHd,_,_⟩:=hS2_sub a r1 hr1
       have hce:=z0T (p:=p) hr1 hHd
       rw [heq] at hstep
       rcases scan_exact_res_and_step hm1ne hr1 hce.2.2.2.1 (by simp [inDelta]) (by omega)
        hce.2.2.1 ht hs11 hstep with ⟨hd',ht',hv⟩ | ⟨hd',ht',hv⟩
       · right;right;right
         refine ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hd',r1,hr1,hr1lt,
          t+1,ht',by simpa [heq] using hv⟩))))⟩
       · right;right;right
         refine ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r1,hr1,hr1lt,Or.inl ⟨hd',?_⟩⟩))))⟩
         rw [hv,hce.2.2.2.2]
         have hrc:=z1s (p:=p) a r1 hp7 hr1 hr1lt
         by_cases h1:r1=a+1
         · left;exact ⟨h1,0,Nat.zero_le _,by simp [hrc.1 h1]⟩
         · rcases lt_or_gt_of_ne h1 with hlt | hgt
           · right;left;exact ⟨hlt,0,Nat.zero_le _,by simp⟩
           · right;right;exact ⟨hgt,0,Nat.zero_le _,by simp⟩
     all_goals omega
  ·
   have hs:s=b+12:=by
    simp only[za,List.mem_cons,List.not_mem_nil,or_false] at hs12
    rcases hs12 with rfl | rfl <;> exact heds.symm
   subst hs
   rcases hstate with ⟨he,_⟩ | hf | ⟨h,_⟩ | ⟨a,ha,hc⟩
   · exact absurd he.symm (hsb 12 (by omega))
   · rcases hf with ⟨h,_⟩ | ⟨_,_,_,i,_,hik,h,_⟩ | ⟨h,_⟩ <;> omega
   · omega
   · rcases hc with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨r1,hr1,hr1lt,hc12 | ⟨h,_⟩⟩
     · omega
     · omega
     · omega
     · omega
     · omega
     · have hrc:=z1s (p:=p) a r1 hp7 hr1 hr1lt
       rcases hc12.2 with ⟨heqr,t,ht,rfl⟩ | ⟨hlt,t,ht,rfl⟩ | ⟨hgt,t,ht,rfl⟩
       · rcases zCode_scan_step (u:=b+12) (v:=b+13) (by omega) (2*(a+1) - 1) t ht hs12 hstep
          with ⟨hd',ht',hv⟩ | ⟨hd',_,hv⟩
         · right;right;right;exact ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨r1,hr1,hr1lt,Or.inl ⟨hd',Or.inl ⟨heqr,t+1,ht',hv⟩⟩⟩))))⟩
         · right;right;right;exact ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨r1,hr1,hr1lt,Or.inr ⟨hd',Or.inl ⟨heqr,0,Nat.zero_le _,by simpa using hv⟩⟩⟩))))⟩
       · obtain ⟨rem,hrem,hτ⟩:=hrc.2.1 hlt
         obtain ⟨hd',ht',hv⟩:=(zz (u:=b+12) (v:=b+13)
          hr1 hm1ne hm1_1 (by simp [inDelta]) hrem hτ).2 t ht ed hs12 v hstep
         right;right;right;exact ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨r1,hr1,hr1lt,Or.inl ⟨hd',Or.inr (Or.inl ⟨hlt,t+1,ht',hv⟩)⟩⟩))))⟩
       · obtain ⟨rem,hrem,hτ⟩:=hrc.2.2 hgt
         set Q:=a+1
         have hQ:1 ≤ Q:=Nat.succ_pos a
         have hrem':dvdPow p (Q+1) ((p:ℚ)^r1*(-1:ℚ)+rem):=
          zh (by simpa [Int.cast_neg,Int.cast_one] using zj (p:=p) (z3 (by omega)) (zf (-1)))
           (dvdPow_mono (by omega) hrem)
         have hpeel:=z0m (p:=p) hQ hτ
         rcases scan_exact_res_and_step h1ne hQ hrem' (by simp [inDelta]) (by omega)
          hpeel.1 ht hs12 hstep with ⟨hd',ht',hv⟩ | ⟨hd',_,hv⟩
         · right;right;right;exact ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨r1,hr1,hr1lt,Or.inl ⟨hd',Or.inr (Or.inr ⟨hgt,t+1,ht',hv⟩)⟩⟩))))⟩
         · right;right;right
           refine ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨r1,hr1,hr1lt,Or.inr ⟨hd',Or.inr ⟨hgt,rem/(p:ℚ)^Q,?_,0,Nat.zero_le _,?_⟩⟩⟩))))⟩
           · have:=zB (k:=Q) (m:=r1+1) (by omega) hrem
             rwa [show r1+1 - Q=r1 - Q+1 by omega] at this
           · rw [hv,hmid,hpeel.2];simp only[Function.iterate_zero,id_eq]
             congr 1;have hpQ:(p:ℚ)^Q ≠ 0:=pow_ne_zero Q hp0
             have hpow:(p:ℚ)^r1=(p:ℚ)^Q*(p:ℚ)^(r1 - Q):=by
              rw [← pow_add,Nat.add_sub_of_le hgt.le]
             rw [hpow];field_simp [hpQ];ring
     all_goals omega
  ·
   have hs:s=b+13:=by
    simp only[za,List.mem_cons,List.not_mem_nil,or_false] at hs13
    rcases hs13 with rfl | rfl <;> exact heds.symm
   subst hs
   rcases hstate with ⟨he,_⟩ | hf | ⟨h,_⟩ | ⟨a,ha,hc⟩
   · exact absurd he.symm (hsb 13 (by omega))
   · rcases hf with ⟨h,_⟩ | ⟨_,_,_,i,_,hik,h,_⟩ | ⟨h,_⟩ <;> omega
   · omega
   · rcases hc with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨r1,hr1,hr1lt,⟨h,_⟩ | hc13⟩
     · omega
     · omega
     · omega
     · omega
     · omega
     · omega
     · rcases hc13.2 with ⟨heqr,t,ht,rfl⟩ | ⟨hgt,rem,hrem,t,ht,rfl⟩
       · rcases zCode_scan_step (u:=b+13) (v:=ins.2.1) (by simp [b,z5];omega)
          (2*(a+1) - 1) t ht hs13 hstep with ⟨hd',ht',hv⟩ | ⟨hd',_,hv⟩
         · right;right;right;exact ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨r1,hr1,hr1lt,Or.inr ⟨hd',Or.inl ⟨heqr,t+1,ht',hv⟩⟩⟩))))⟩
         · left;exact ⟨hd',a,ha,by rw [hv];congr 1⟩
       · obtain ⟨hd',ht',hv⟩:=(zz (u:=b+13) (v:=ins.2.1)
          (by omega) hm1ne hm1_1 (by simp [inDelta]) hrem rfl).2 t ht ed hs13 v hstep
         right;right;right;exact ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨r1,hr1,hr1lt,Or.inr ⟨hd',Or.inr ⟨hgt,rem,hrem,t+1,ht',hv⟩⟩⟩))))⟩
     all_goals omega
def con3Inv (p b n:ℕ) (s:ℕ) (u:ℚ):Prop:=
 frontInv2 p n b 5 s u ∨
 (s=b+7 ∧ ∃ (k:ℕ) (r:ℤ) (z:ℚ) (t:ℕ),
  1 ≤ k ∧ (r=4 ∨ r=3 ∨ r = -1) ∧ zw p (k - 1) r z ∧ t ≤ k - 1 ∧ u=(dStep p 0)^[t] z) ∨
 (∃ a:ℕ,n=5*a+4 ∧
  let Q:=a+1
  let S3:ℚ:=∑ j ∈ Finset.range 4,(p:ℚ)^(j*Q)
  (s=b+7 ∧ ∃ t ≤ Q - 1,u=(dStep p 0)^[t] (mStep p 1 (-1) (XCode p a (4*Q - 1)))) ∨
  (s=b+8 ∧ ∃ t ≤ Q - 1,u=(dStep p 0)^[t] (XCode p a (3*Q - 1))) ∨
  (s=b+9 ∧ ∃ d1 ≤ 3*Q - 1,u = -((p:ℚ)^(3*Q - 1 - d1)/S3)) ∨
  (s=b+10 ∧ ∃ r1:ℕ,1 ≤ r1 ∧ r1 < 3*Q ∧
   ∃ d2 ≤ r1 - 1,u = -((p:ℚ)^(r1 - 1 - d2)/(S3 - (p:ℚ)^r1))) ∨
  (s=b+11 ∧ ∃ r1 r2:ℕ,1 ≤ r2 ∧ r2 < r1 ∧ r1 < 3*Q ∧
   ∃ t ≤ r2 - 1,u=(dStep p 0)^[t] (-((p:ℚ)^(r2 - 1)/(S3 - (p:ℚ)^r1 - (p:ℚ)^r2)))) ∨
  (∃ r1 r2:ℕ,1 ≤ r2 ∧ r2 < r1 ∧ r1 < 3*Q ∧
   let H:ℚ:=(p:ℚ)^Q+(p:ℚ)^(2*Q)+(p:ℚ)^(3*Q) - (p:ℚ)^r1 - (p:ℚ)^r2
   let τ:ℚ:=H/(1 - H)
   (s=b+12 ∧
    ((r2=Q ∧ r1=2*Q ∧ ∃ t ≤ 3*Q - 1,u=(dStep p 0)^[t] (zCode p (3*Q - 1))) ∨
     (∃ D rem,1 ≤ D ∧ dvdPow p (D+1) rem ∧ τ=(p:ℚ)^D*(-1:ℚ)+rem ∧
      ∃ t ≤ D - 1,u=(dStep p 0)^[t] (τ/(p:ℚ))) ∨
     (∃ g D rem,(g=Q ∨ g=2*Q) ∧ g < D ∧ dvdPow p (D+1) rem ∧
      τ=(p:ℚ)^g+((p:ℚ)^D*(-1:ℚ)+rem) ∧
      ∃ t ≤ g - 1,u=(dStep p 0)^[t] (τ/(p:ℚ))) ∨
     (∃ D rem,2*Q < D ∧ dvdPow p (D+1) rem ∧
      τ=(p:ℚ)^Q+((p:ℚ)^(2*Q)+((p:ℚ)^D*(-1:ℚ)+rem)) ∧
      ∃ t ≤ Q - 1,u=(dStep p 0)^[t] (τ/(p:ℚ))) ∨
     (∃ rem,dvdPow p (2*Q+1) rem ∧
      τ=(p:ℚ)^Q+((p:ℚ)^(2*Q)*(2:ℚ)+rem) ∧
      ∃ t ≤ Q - 1,u=(dStep p 0)^[t] (τ/(p:ℚ))))) ∨
   (s=b+13 ∧
    ((r2=Q ∧ r1=2*Q ∧ ∃ t ≤ 3*Q - 1,u=(dStep p 0)^[t] (zCode p (3*Q - 1))) ∨
     (∃ D' rem,1 ≤ D' ∧ dvdPow p (D'+1) rem ∧
      ∃ t ≤ D' - 1,u=(dStep p 0)^[t] (((p:ℚ)^D'*(-1:ℚ)+rem)/(p:ℚ))) ∨
     (∃ D rem,2*Q < D ∧ dvdPow p (D+1) rem ∧
      ∃ t ≤ Q - 1,u=(dStep p 0)^[t]
       (((p:ℚ)^Q+((p:ℚ)^(D - Q)*(-1:ℚ)+rem/(p:ℚ)^Q))/(p:ℚ))) ∨
     (∃ rem,dvdPow p (Q+1) rem ∧
      ∃ t ≤ Q - 1,u=(dStep p 0)^[t] (((p:ℚ)^Q*(2:ℚ)+rem)/(p:ℚ))))) ∨
   (s=b+14 ∧
    ((r2=Q ∧ r1=2*Q ∧ ∃ t ≤ 3*Q - 1,u=(dStep p 0)^[t] (zCode p (3*Q - 1))) ∨
     (∃ D' rem,1 ≤ D' ∧ dvdPow p (D'+1) rem ∧
      ∃ t ≤ D' - 1,u=(dStep p 0)^[t] (((p:ℚ)^D'*(-1:ℚ)+rem)/(p:ℚ)))))))
lemma z3p {K idx:ℕ} {ins:zD} (hp7:7 ≤ p) (hk:ins.2.2=6)
 (hsrc:ins.1 < K) (hdst:ins.2.1 < K) (n:ℕ) :
 (∀ s u,con3Inv p (z5 K idx) n s u → zV p u) ∧
 (∀ ed ∈ z4 K p idx ins,∀ s u v,
  ((s=ins.1 ∧ u=zCode p n) ∨ con3Inv p (z5 K idx) n s u) →
  ed.1=s → edgeLocalStep p ed u v →
  (ed.2.1=ins.2.1 ∧ ∃ a,n=5*a+4 ∧ v=zCode p (3*a+2)) ∨
   con3Inv p (z5 K idx) n ed.2.1 v):=by
 set b:=z5 K idx
 have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
 have h1ne:((1:ℤ):ZMod p) ≠ 0:=by simp
 have hm1ne:((-1:ℤ):ZMod p) ≠ 0:=by simp
 have h2ne:((2:ℤ):ZMod p) ≠ 0:=zS (p:=p) (n:=2) (by norm_num) (by omega)
 have h3ne:((3:ℤ):ZMod p) ≠ 0:=zS (p:=p) (n:=3) (by norm_num) (by omega)
 have h4ne:((4:ℤ):ZMod p) ≠ 0:=zS (p:=p) (n:=4) (by norm_num) (by omega)
 have hm1_1:((-1:ℤ):ZMod p) ≠ ((1:ℤ):ZMod p):=by
  intro h;have:=z09 hp7 (by simp) (by simp) h;omega
 have h21:((2:ℤ):ZMod p) ≠ ((1:ℤ):ZMod p):=by
  intro h;have:=z09 hp7 (by simp) (by simp) h;omega
 have h31:((3:ℤ):ZMod p) ≠ ((1:ℤ):ZMod p):=by
  intro h;have:=z09 hp7 (by simp) (by simp) h;omega
 have h41:((4:ℤ):ZMod p) ≠ ((1:ℤ):ZMod p):=by
  intro h;have:=z09 hp7 (by simp) (by simp) h;omega
 have hmid:∀ x,mStep p 1 0 x=x:=fun x=>by simp [mStep]
 have hS3_sub1:∀ a r1,1 ≤ r1 →
  let Q:=a+1
  let S3:ℚ:=∑ j ∈ Finset.range 4,(p:ℚ)^(j*Q)
  intAt p (S3 - (p:ℚ)^r1) ∧ res p (S3 - (p:ℚ)^r1)=1:=by
  intro a r1 hr1 Q S3
  obtain ⟨hSi,hSr,_,_,_⟩:=zK (p:=p) a 3 (by omega)
  refine ⟨z03 hSi (zF (z2 p) r1),?_⟩
  rw [z0D hSi (zF (z2 p) r1),hSr,
   zi hr1 (zv r1),sub_zero]
 have hS3_sub2:∀ a r1 r2,1 ≤ r2 → r2 < r1 →
  let Q:=a+1
  let S3:ℚ:=∑ j ∈ Finset.range 4,(p:ℚ)^(j*Q)
  let H:ℚ:=(p:ℚ)^Q+(p:ℚ)^(2*Q)+(p:ℚ)^(3*Q) - (p:ℚ)^r1 - (p:ℚ)^r2
  S3 - (p:ℚ)^r1 - (p:ℚ)^r2=1+H ∧ dvdPow p 1 H ∧ intAt p (1+H) ∧ res p (1+H)=1:=by
  intro a r1 r2 hr2 h12 Q S3 H
  have hS3_exp:S3=1+(p:ℚ)^Q+(p:ℚ)^(2*Q)+(p:ℚ)^(3*Q):=by
   simp [S3,Finset.sum_range_succ]
  have hHd:dvdPow p 1 H:=
   zE (zE (zh (zh (z3 (Nat.succ_pos a))
    (z3 (by omega))) (z3 (by omega))) (z3 (by omega))) (z3 hr2)
  refine ⟨by rw [hS3_exp];simp only[H];ring,hHd,zL zn (zW hHd),?_⟩
  rw [z0g zn (zW hHd),res_one,zi le_rfl hHd,add_zero]
 refine ⟨?_,?_⟩
 ·
  rintro s u (hf | ⟨_,k,r,z,t,hk1,hr,hzl,ht,rfl⟩ | ⟨a,_,hc⟩)
  · exact z0u hp7 hf
  · have hl:=zd hzl ht
    by_cases hEq:t=k - 1
    · subst hEq;rw [Nat.sub_self] at hl
      have hrD:inDelta r:=by rcases hr with rfl | rfl | rfl <;> simp [inDelta]
      exact ⟨zb hl,r,hrD,zc hl⟩
    · exact ⟨zb hl,0,by simp [inDelta],by rw [Int.cast_zero];exact z8 (by omega) hl⟩
  · set Q:=a+1
    have hQ:1 ≤ Q:=Nat.succ_pos a
    rcases hc with ⟨_,t,ht,rfl⟩ | ⟨_,t,ht,rfl⟩ | ⟨_,d1,_,rfl⟩ |
     ⟨_,r1,hr1,_,d2,_,rfl⟩ | ⟨_,r1,r2,hr2,h12,_,t,ht,rfl⟩ |
     ⟨r1,r2,hr2,h12,hr1lt,hc12 | hc13 | hc14⟩
    · have hbl:=z0a (p:=p) a 4 (by omega)
      have hd:dvdPow p (Q+1) (∑ j ∈ Finset.range 3,(p:ℚ)^((j+2)*Q)):=
       z0d _ fun j _=>z3 (by nlinarith)
      exact zN h1ne hQ hd (by simp [inDelta]) (by simpa only [Int.cast_one,mul_one,Nat.reduceSub] using hbl.1) t ht
    · obtain ⟨hSi,hSr,_,hpX,_⟩:=zK (p:=p) a 3 (by omega)
      have hd:dvdPow p (Q+1) (-((p:ℚ)^(4*Q)/∑ j ∈ Finset.range 4,(p:ℚ)^(j*Q))):=
       z0z (zI (z3 (by omega)) hSi (by rw [hSr];exact one_ne_zero))
      exact zN h1ne hQ hd (by simp [inDelta]) (by rw [hpX];ring) t ht
    · obtain ⟨hSi,hSr,_,_,_⟩:=zK (p:=p) a 3 (by omega)
      exact z0A hSi hSr _
    · obtain ⟨hSi,hSr⟩:=hS3_sub1 a r1 hr1
      exact z0A hSi hSr _
    · obtain ⟨heq,_,hDi,hDr⟩:=hS3_sub2 a r1 r2 hr2 h12
      have hl:=zd (zu hDi hDr (r2 - 1)) ht
      rw [← heq] at hl
      by_cases hEq:t=r2 - 1
      · subst hEq;rw [Nat.sub_self] at hl
        exact ⟨zb hl,-1,by simp [inDelta],by rw [Int.cast_neg,Int.cast_one];exact zc hl⟩
      · exact ⟨zb hl,0,by simp [inDelta],by rw [Int.cast_zero];exact z8 (by omega) hl⟩
    · rcases hc12.2 with ⟨_,_,t,ht,rfl⟩ | ⟨D,rem,hD,hrem,hτ,t,ht,rfl⟩ |
       ⟨g,D,rem,hg,hgt,hrem,hτ,t,ht,rfl⟩ | ⟨D,rem,hgt,hrem,hτ,t,ht,rfl⟩ |
       ⟨rem,hrem,hτ,t,ht,rfl⟩
      · exact z0h (3*Q - 1) t ht
      · exact (zz (u:=b+12) (v:=b+13) hD hm1ne hm1_1
         (by simp [inDelta]) hrem hτ).1 t ht
      · have hg1:1 ≤ g:=by rcases hg with rfl | rfl <;> omega
        have hrem':dvdPow p (g+1) ((p:ℚ)^D*(-1:ℚ)+rem):=
         zh (by simpa [Int.cast_neg,Int.cast_one] using zj (p:=p) (z3 (by omega)) (zf (-1)))
          (dvdPow_mono (by omega) hrem)
        have hpt:=(z0m (p:=p) hg1 hτ).1
        exact zN h1ne hg1 hrem' (by simp [inDelta]) hpt t ht
      · have hrem':dvdPow p (Q+1) ((p:ℚ)^(2*Q)+((p:ℚ)^D*(-1:ℚ)+rem)):=
         zh (z3 (by omega))
          (zh (by simpa [Int.cast_neg,Int.cast_one] using zj (p:=p) (z3 (by omega)) (zf (-1)))
           (dvdPow_mono (by omega) hrem))
        have hpt:=(z0m (p:=p) hQ hτ).1
        exact zN h1ne hQ hrem' (by simp [inDelta]) hpt t ht
      · have hrem':dvdPow p (Q+1) ((p:ℚ)^(2*Q)*(2:ℚ)+rem):=
         zh (by simpa using zj (p:=p) (z3 (by omega)) (z2 2))
          (dvdPow_mono (by omega) hrem)
        have hpt:=(z0m (p:=p) hQ hτ).1
        exact zN h1ne hQ hrem' (by simp [inDelta]) hpt t ht
    · rcases hc13.2 with ⟨_,_,t,ht,rfl⟩ | ⟨D',rem,hD',hrem,t,ht,rfl⟩ |
       ⟨D,rem,hgt,hrem,t,ht,rfl⟩ | ⟨rem,hrem,t,ht,rfl⟩
      · exact z0h (3*Q - 1) t ht
      · exact (zz (u:=b+13) (v:=b+14) hD' hm1ne hm1_1
         (by simp [inDelta]) hrem rfl).1 t ht
      · have hrem':dvdPow p (Q+1) ((p:ℚ)^(D - Q)*(-1:ℚ)+rem/(p:ℚ)^Q):=by
         have hd:=zB (k:=Q) (m:=D+1) (by omega) hrem
         rw [show D+1 - Q=D - Q+1 by omega] at hd
         exact zh (by simpa [Int.cast_neg,Int.cast_one] using zj (p:=p) (z3 (by omega)) (zf (-1)))
          (dvdPow_mono (by omega) hd)
        have hpt:(p:ℚ)*(((p:ℚ)^Q+((p:ℚ)^(D - Q)*(-1:ℚ)+rem/(p:ℚ)^Q))/(p:ℚ)) =
         (p:ℚ)^Q*(1:ℚ)+((p:ℚ)^(D - Q)*(-1:ℚ)+rem/(p:ℚ)^Q):=by
         rw [mul_div_cancel₀ _ hp0];ring
        exact zN h1ne hQ hrem' (by simp [inDelta]) hpt t ht
      · exact (zz (u:=b+13) (v:=b+14) hQ h2ne h21
         (by simp [inDelta]) hrem rfl).1 t ht
    · rcases hc14.2 with ⟨_,_,t,ht,rfl⟩ | ⟨D',rem,hD',hrem,t,ht,rfl⟩
      · exact z0h (3*Q - 1) t ht
      · exact (zz (u:=b+14) (v:=ins.2.1) hD' hm1ne hm1_1
         (by simp [inDelta]) hrem rfl).1 t ht
 ·
  intro ed hed s u v hstate heds hstep
  have hE:z4 K p idx ins =
   frontEdges ins.1 (b+7) b 5 (-1) 1 ++
   za (b+7) (b+8) 1 1 1 ++
   za (b+8) (b+9) 1 1 0 ++
   [(b+9,b+9,0,1,0),(b+9,b+10,0,1,1)] ++
   [(b+10,b+10,0,1,0),(b+10,b+11,0,1,1)] ++
   za (b+11) (b+12) (-1) 1 (-2) ++
   za (b+12) (b+13) 1 1 0 ++
   za (b+13) (b+14) 1 1 0 ++
   za (b+14) ins.2.1 1 1 0:=by
   rcases ins with ⟨si,di,ki⟩;simp only at hk;subst hk
   simp [z4,frontEdges,za,b,List.range_succ]
  have hsb:∀ i,i < 16 → ins.1 ≠ b+i:=fun i _=>by simp [b,z5];omega
  have hfront_iff:∀ s x,((s=ins.1 ∧ x=zCode p n) ∨ con3Inv p b n s x) →
   s=ins.1 ∨ (b ≤ s ∧ s ≤ b+6) →
   (s=ins.1 ∧ x=zCode p n) ∨ frontInv2 p n b 5 s x:=by
   rintro s x (h0 | hf | ⟨hs,_⟩ | ⟨a,_,hc⟩) hb'
   · exact Or.inl h0
   · exact Or.inr hf
   · rcases hb' with he | ⟨hlo,hhi⟩
     · subst he;simp [b,z5] at hs;omega
     · simp [b,z5] at hs hhi;omega
   · rcases hc with ⟨hs,_⟩ | ⟨hs,_⟩ | ⟨hs,_⟩ | ⟨hs,_⟩ | ⟨hs,_⟩ | ⟨_,_,_,_,_,⟨hs,_⟩ | ⟨hs,_⟩ | ⟨hs,_⟩⟩ <;>
      (rcases hb' with he | ⟨hlo,hhi⟩
       · subst he;simp [b,z5] at hs;omega
       · simp [b,z5] at hs hhi;omega)
  have hed_src:∀ e' ∈ frontEdges ins.1 (b+7) b 5 (-1) 1,
   e'.1=ins.1 ∨ (b ≤ e'.1 ∧ e'.1 ≤ b+6):=by
   intro e' he'
   simp only[frontEdges,List.mem_append,List.mem_flatMap,List.mem_range,
    List.mem_cons,List.not_mem_nil,or_false] at he'
   rcases he' with ((rfl | rfl | rfl | rfl) | ⟨i,hi,rfl | rfl⟩) | (rfl | rfl | rfl | rfl) <;>
    first | exact Or.inl rfl | (right;omega)
  rw [hE] at hed;simp only[List.mem_append] at hed
  rcases hed with ((((((((hf | hs7) | hs8) | hs9) | hs10) | hs11) | hs12) | hs13) | hs14)
  · have hst0:=hfront_iff s u hstate (heds ▸ hed_src ed hf)
    rcases front_sound hp7 (Or.inr (Or.inr rfl)) (by simp [b,z5];omega)
     hf hst0 heds hstep with hstay | ⟨hdst',c,hc1,hcn,hres⟩
    · exact Or.inr (Or.inl hstay)
    · rcases hres with ⟨hc4,hv⟩ | ⟨_,hlt,hgt,τ5,hτ5,hv⟩
      · right;right;right
        refine ⟨n - c,by omega,Or.inl ⟨hdst',0,Nat.zero_le _,?_⟩⟩
        rw [hv,z0L];simp
      · set d:=c - (n - c+1)
        have hQ:1 ≤ n - c+1:=Nat.succ_pos _
        have hd1:1 ≤ d:=by omega
        have hdQ:d < n - c+1:=by omega
        have hcf:=z16 (p:=p) hQ hd1 hdQ hp7 hτ5
        right;right;left;refine ⟨hdst',?_⟩
        rcases hcf with ⟨hl,_⟩ | ⟨hl,_⟩ | ⟨hl,_⟩
        · exact ⟨d,4,_,0,hd1,Or.inl rfl,by simpa using hl,Nat.zero_le _,by simpa [hv]⟩
        · exact ⟨d,3,_,0,hd1,Or.inr (Or.inl rfl),by simpa using hl,Nat.zero_le _,by simpa [hv]⟩
        · exact ⟨n - c+1 - d,-1,_,0,by omega,Or.inr (Or.inr rfl),by simpa using hl,Nat.zero_le _,by simpa [hv]⟩
  ·
   have hs:s=b+7:=by
    simp only[za,List.mem_cons,List.not_mem_nil,or_false] at hs7
    rcases hs7 with rfl | rfl <;> exact heds.symm
   subst hs
   rcases hstate with ⟨he,_⟩ | hf | ⟨_,k,r,z,t,hk1,hr,hzl,ht,rfl⟩ | ⟨a,ha,hc⟩
   · exact absurd he.symm (hsb 7 (by omega))
   · rcases hf with ⟨h,_⟩ | ⟨_,_,_,i,_,hik,h,_⟩ | ⟨h,_⟩ <;> omega
   · have hrne:(r:ZMod p) ≠ 0:=by rcases hr with rfl | rfl | rfl <;> assumption
     have hre:(r:ZMod p) ≠ ((1:ℤ):ZMod p):=by rcases hr with rfl | rfl | rfl <;> assumption
     have hcur:=zd hzl ht
     rcases hstep with ⟨_,hres,rfl⟩
     simp only[za,List.mem_cons,List.not_mem_nil,or_false] at hs7
     rcases hs7 with rfl | rfl
     · by_cases hEq:t=k - 1
       · subst hEq;rw [Nat.sub_self] at hcur;rw [zc hcur] at hres
         rw [Int.cast_zero] at hres;exact absurd hres hrne
       · right;right;left;exact ⟨rfl,k,r,z,t+1,hk1,hr,hzl,by omega,
          by simp [hmid,Function.iterate_succ_apply']⟩
     · by_cases hEq:t=k - 1
       · subst hEq;rw [Nat.sub_self] at hcur;rw [zc hcur] at hres
         exact absurd hres hre
       · rw [z8 (by omega) hcur] at hres
         exact absurd hres.symm h1ne
   · rcases hc with ⟨_,t,ht,rfl⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,_,_,_,_,⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩⟩
     · have hbl:=z0a (p:=p) a 4 (by omega)
       have hQ:1 ≤ a+1:=Nat.succ_pos a
       have hd:dvdPow p (a+1+1) (∑ j ∈ Finset.range 3,(p:ℚ)^((j+2)*(a+1))):=
        z0d _ fun j _=>z3 (by nlinarith)
       rcases scan_exact_res_and_step h1ne hQ hd (by simp [inDelta]) (by omega)
        (by simpa using hbl.1) ht hs7 hstep with ⟨hd',ht',hv⟩ | ⟨hd',_,hv⟩
       · right;right;right;exact ⟨a,ha,Or.inl ⟨hd',t+1,ht',hv⟩⟩
       · right;right;right;exact ⟨a,ha,Or.inr (Or.inl ⟨hd',0,Nat.zero_le _,by rw [hv,hbl.2.1];simp⟩)⟩
     all_goals omega
  ·
   have hs:s=b+8:=by
    simp only[za,List.mem_cons,List.not_mem_nil,or_false] at hs8
    rcases hs8 with rfl | rfl <;> exact heds.symm
   subst hs
   rcases hstate with ⟨he,_⟩ | hf | ⟨h,_⟩ | ⟨a,ha,hc⟩
   · exact absurd he.symm (hsb 8 (by omega))
   · rcases hf with ⟨h,_⟩ | ⟨_,_,_,i,_,hik,h,_⟩ | ⟨h,_⟩ <;> omega
   · omega
   · rcases hc with ⟨h,_⟩ | ⟨_,t,ht,rfl⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,_,_,_,_,⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩⟩
     · omega
     · obtain ⟨hSi,hSr,_,hpX,hfin⟩:=zK (p:=p) a 3 (by omega)
       have hQ:1 ≤ a+1:=Nat.succ_pos a
       have hd:dvdPow p (a+1+1) (-((p:ℚ)^(4*(a+1))/∑ j ∈ Finset.range 4,(p:ℚ)^(j*(a+1)))):=
        z0z (zI (z3 (by omega)) hSi (by rw [hSr];exact one_ne_zero))
       rcases scan_exact_res_and_step h1ne hQ hd (by simp [inDelta]) (by omega)
        (by rw [hpX];ring) ht hs8 hstep with ⟨hd',ht',hv⟩ | ⟨hd',_,hv⟩
       · right;right;right;exact ⟨a,ha,Or.inr (Or.inl ⟨hd',t+1,ht',hv⟩)⟩
       · right;right;right;exact ⟨a,ha,Or.inr (Or.inr (Or.inl ⟨hd',0,Nat.zero_le _,by rw [hv,hmid,hfin];simp⟩))⟩
     all_goals omega
  ·
   simp only[List.mem_cons,List.not_mem_nil,or_false] at hs9
   have hs:s=b+9:=by rcases hs9 with rfl | rfl <;> exact heds.symm
   subst hs
   rcases hstate with ⟨he,_⟩ | hf | ⟨h,_⟩ | ⟨a,ha,hc⟩
   · exact absurd he.symm (hsb 9 (by omega))
   · rcases hf with ⟨h,_⟩ | ⟨_,_,_,i,_,hik,h,_⟩ | ⟨h,_⟩ <;> omega
   · omega
   · rcases hc with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,d1,hd1,rfl⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,_,_,_,_,⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩⟩
     · omega
     · omega
     · obtain ⟨hSi,hSr,_,_,_⟩:=zK (p:=p) a 3 (by omega)
       set Q:=a+1;set k:=3*Q - 1 - d1
       rcases hstep with ⟨_,hres,rfl⟩
       rcases hs9 with rfl | rfl
       · by_cases hk0:k=0
         · have hl:=zu hSi hSr 0;rw [hk0] at hres
           rw [zc hl] at hres;exact absurd hres.symm (by simpa using hm1ne)
         · right;right;right;refine ⟨a,ha,Or.inr (Or.inr (Or.inl ⟨rfl,d1+1,by omega,?_⟩))⟩
           rw [hmid,show k=(3*Q - 1 - (d1+1))+1 by omega];exact z04 _
       · by_cases hk0:k=0
         · have hl:=zu hSi hSr 0;rw [hk0] at hres
           rw [zc hl] at hres;exact absurd hres.symm (by simpa using hm1ne)
         · set r1:=k;have hr1:1 ≤ r1:=Nat.pos_of_ne_zero hk0
           right;right;right;refine ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,r1,hr1,by omega,0,Nat.zero_le _,?_⟩)))⟩
           simpa using z0q hSi hSr hr1 (hS3_sub1 a r1 hr1)
     all_goals omega
  ·
   simp only[List.mem_cons,List.not_mem_nil,or_false] at hs10
   have hs:s=b+10:=by rcases hs10 with rfl | rfl <;> exact heds.symm
   subst hs
   rcases hstate with ⟨he,_⟩ | hf | ⟨h,_⟩ | ⟨a,ha,hc⟩
   · exact absurd he.symm (hsb 10 (by omega))
   · rcases hf with ⟨h,_⟩ | ⟨_,_,_,i,_,hik,h,_⟩ | ⟨h,_⟩ <;> omega
   · omega
   · rcases hc with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,r1,hr1,hr1lt,d2,hd2,rfl⟩ | ⟨h,_⟩ | ⟨_,_,_,_,_,⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩⟩
     · omega
     · omega
     · omega
     · obtain ⟨hSi,hSr⟩:=hS3_sub1 a r1 hr1
       set k:=r1 - 1 - d2
       rcases hstep with ⟨_,hres,rfl⟩
       rcases hs10 with rfl | rfl
       · by_cases hk0:k=0
         · have hl:=zu hSi hSr 0;rw [hk0] at hres
           rw [zc hl] at hres;exact absurd hres.symm (by simpa using hm1ne)
         · right;right;right;refine ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,r1,hr1,hr1lt,d2+1,by omega,?_⟩)))⟩
           rw [hmid,show k=(r1 - 1 - (d2+1))+1 by omega];exact z04 _
       · by_cases hk0:k=0
         · have hl:=zu hSi hSr 0;rw [hk0] at hres
           rw [zc hl] at hres;exact absurd hres.symm (by simpa using hm1ne)
         · set r2:=k;have hr2:1 ≤ r2:=Nat.pos_of_ne_zero hk0
           have h12:r2 < r1:=by omega
           obtain ⟨heq,_,hDi,hDr⟩:=hS3_sub2 a r1 r2 hr2 h12
           right;right;right;refine ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,r1,r2,hr2,h12,hr1lt,0,Nat.zero_le _,?_⟩))))⟩
           have:=z0q hSi hSr hr2 (by
            have hs':(∑ j ∈ Finset.range 4,(p:ℚ)^(j*(a+1))) - (p:ℚ)^r1 - (p:ℚ)^r2=_:=heq
            rw [hs'];exact ⟨hDi,hDr⟩)
           simpa using this
     all_goals omega
  ·
   have hs:s=b+11:=by
    simp only[za,List.mem_cons,List.not_mem_nil,or_false] at hs11
    rcases hs11 with rfl | rfl <;> exact heds.symm
   subst hs
   rcases hstate with ⟨he,_⟩ | hf | ⟨h,_⟩ | ⟨a,ha,hc⟩
   · exact absurd he.symm (hsb 11 (by omega))
   · rcases hf with ⟨h,_⟩ | ⟨_,_,_,i,_,hik,h,_⟩ | ⟨h,_⟩ <;> omega
   · omega
   · rcases hc with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,r1,r2,hr2,h12,hr1lt,t,ht,rfl⟩ | ⟨_,_,_,_,_,⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩⟩
     · omega
     · omega
     · omega
     · omega
     · obtain ⟨heq,hHd,_,_⟩:=hS3_sub2 a r1 r2 hr2 h12
       have hce:=z0T (p:=p) hr2 hHd
       rw [heq] at hstep
       rcases scan_exact_res_and_step hm1ne hr2 hce.2.2.2.1 (by simp [inDelta]) (by omega)
        hce.2.2.1 ht hs11 hstep with ⟨hd',ht',hv⟩ | ⟨hd',_,hv⟩
       · right;right;right;refine ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hd',r1,r2,hr2,h12,hr1lt,t+1,ht',?_⟩))))⟩
         simpa [heq] using hv
       · right;right;right;refine ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r1,r2,hr2,h12,hr1lt,Or.inl ⟨hd',?_⟩⟩))))⟩
         rw [hv,hce.2.2.2.2]
         have hrc:=z2Y (p:=p) a r1 r2 hp7 hr2 h12 hr1lt
         by_cases hok:r2=a+1 ∧ r1=2*(a+1)
         · left;exact ⟨hok.1,hok.2,0,Nat.zero_le _,by simp [hrc.1 hok]⟩
         · rcases hrc.2 hok with ⟨D,rem,hD,hrem,hτ⟩ | ⟨D,rem,hgt,hrem,hτ⟩ |
            ⟨D,rem,hgt,hrem,hτ⟩ | ⟨D,rem,hgt,hrem,hτ⟩ | ⟨rem,hrem,hτ⟩
           · right;left;exact ⟨D,rem,hD,hrem,hτ,0,Nat.zero_le _,by simp⟩
           · right;right;left;exact ⟨a+1,D,rem,Or.inl rfl,hgt,hrem,hτ,0,Nat.zero_le _,by simp⟩
           · right;right;left;exact ⟨2*(a+1),D,rem,Or.inr rfl,by omega,hrem,hτ,0,Nat.zero_le _,by simp⟩
           · right;right;right;left;exact ⟨D,rem,hgt,hrem,hτ,0,Nat.zero_le _,by simp⟩
           · right;right;right;right;exact ⟨rem,hrem,hτ,0,Nat.zero_le _,by simp⟩
     all_goals omega
  ·
   have hs:s=b+12:=by
    simp only[za,List.mem_cons,List.not_mem_nil,or_false] at hs12
    rcases hs12 with rfl | rfl <;> exact heds.symm
   subst hs
   rcases hstate with ⟨he,_⟩ | hf | ⟨h,_⟩ | ⟨a,ha,hc⟩
   · exact absurd he.symm (hsb 12 (by omega))
   · rcases hf with ⟨h,_⟩ | ⟨_,_,_,i,_,hik,h,_⟩ | ⟨h,_⟩ <;> omega
   · omega
   · rcases hc with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨r1,r2,hr2,h12,hr1lt,hc12 | ⟨h,_⟩ | ⟨h,_⟩⟩
     · omega
     · omega
     · omega
     · omega
     · omega
     · set Q:=a+1;have hQ:1 ≤ Q:=Nat.succ_pos a
       rcases hc12.2 with ⟨h2,h1,t,ht,rfl⟩ | ⟨D,rem,hD,hrem,hτ,t,ht,rfl⟩ |
        ⟨g,D,rem,hg,hgt,hrem,hτ,t,ht,rfl⟩ | ⟨D,rem,hgt,hrem,hτ,t,ht,rfl⟩ |
        ⟨rem,hrem,hτ,t,ht,rfl⟩
       · rcases zCode_scan_step (u:=b+12) (v:=b+13) (by omega) (3*Q - 1) t ht hs12 hstep
          with ⟨hd',ht',hv⟩ | ⟨hd',_,hv⟩
         · right;right;right;exact ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨r1,r2,hr2,h12,hr1lt,Or.inl ⟨hd',Or.inl ⟨h2,h1,t+1,ht',hv⟩⟩⟩))))⟩
         · right;right;right;exact ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨r1,r2,hr2,h12,hr1lt,Or.inr (Or.inl ⟨hd',Or.inl ⟨h2,h1,0,Nat.zero_le _,by simpa using hv⟩⟩)⟩))))⟩
       · obtain ⟨hd',ht',hv⟩:=(zz (u:=b+12) (v:=b+13)
          hD hm1ne hm1_1 (by simp [inDelta]) hrem hτ).2 t ht ed hs12 v hstep
         right;right;right;exact ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨r1,r2,hr2,h12,hr1lt,Or.inl ⟨hd',Or.inr (Or.inl ⟨D,rem,hD,hrem,hτ,t+1,ht',hv⟩)⟩⟩))))⟩
       · have hg1:1 ≤ g:=by rcases hg with rfl | rfl <;> omega
         have hrem':dvdPow p (g+1) ((p:ℚ)^D*(-1:ℚ)+rem):=
          zh (by simpa [Int.cast_neg,Int.cast_one] using zj (p:=p) (z3 (by omega)) (zf (-1)))
           (dvdPow_mono (by omega) hrem)
         have hpeel:=z0m (p:=p) hg1 hτ
         rcases scan_exact_res_and_step h1ne hg1 hrem' (by simp [inDelta]) (by omega)
          hpeel.1 ht hs12 hstep with ⟨hd',ht',hv⟩ | ⟨hd',_,hv⟩
         · right;right;right;exact ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨r1,r2,hr2,h12,hr1lt,Or.inl ⟨hd',Or.inr (Or.inr (Or.inl ⟨g,D,rem,hg,hgt,hrem,hτ,t+1,ht',hv⟩))⟩⟩))))⟩
         · right;right;right
           refine ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨r1,r2,hr2,h12,hr1lt,Or.inr (Or.inl ⟨hd',Or.inr (Or.inl ⟨D - g,rem/(p:ℚ)^g,by omega,?_,0,Nat.zero_le _,?_⟩)⟩)⟩))))⟩
           · have:=zB (k:=g) (m:=D+1) (by omega) hrem
             rwa [show D+1 - g=D - g+1 by omega] at this
           · rw [hv,hmid,hpeel.2];simp only[Function.iterate_zero,id_eq]
             congr 1;have hpg:(p:ℚ)^g ≠ 0:=pow_ne_zero g hp0
             have hpow:(p:ℚ)^D=(p:ℚ)^g*(p:ℚ)^(D - g):=by
              rw [← pow_add,Nat.add_sub_of_le hgt.le]
             rw [hpow];field_simp [hpg]
       · have hrem':dvdPow p (Q+1) ((p:ℚ)^(2*Q)+((p:ℚ)^D*(-1:ℚ)+rem)):=
          zh (z3 (by omega))
           (zh (by simpa [Int.cast_neg,Int.cast_one] using zj (p:=p) (z3 (by omega)) (zf (-1)))
            (dvdPow_mono (by omega) hrem))
         have hpeel:=z0m (p:=p) hQ hτ
         rcases scan_exact_res_and_step h1ne hQ hrem' (by simp [inDelta]) (by omega)
          hpeel.1 ht hs12 hstep with ⟨hd',ht',hv⟩ | ⟨hd',_,hv⟩
         · right;right;right;exact ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨r1,r2,hr2,h12,hr1lt,Or.inl ⟨hd',Or.inr (Or.inr (Or.inr (Or.inl ⟨D,rem,hgt,hrem,hτ,t+1,ht',hv⟩)))⟩⟩))))⟩
         · right;right;right
           refine ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨r1,r2,hr2,h12,hr1lt,Or.inr (Or.inl ⟨hd',Or.inr (Or.inr (Or.inl ⟨D,rem,hgt,hrem,0,Nat.zero_le _,?_⟩))⟩)⟩))))⟩
           rw [hv,hmid,hpeel.2];simp only[Function.iterate_zero,id_eq]
           congr 1;have hpQ:(p:ℚ)^Q ≠ 0:=pow_ne_zero Q hp0
           have e1:(p:ℚ)^(2*Q)=(p:ℚ)^Q*(p:ℚ)^Q:=by rw [← pow_add];congr 1;ring
           have e2:(p:ℚ)^D=(p:ℚ)^Q*(p:ℚ)^(D - Q):=by
            rw [← pow_add,Nat.add_sub_of_le (by omega)]
           rw [e1,e2];field_simp [hpQ];ring
       · have hrem':dvdPow p (Q+1) ((p:ℚ)^(2*Q)*(2:ℚ)+rem):=
          zh (by simpa using zj (p:=p) (z3 (by omega)) (z2 2))
           (dvdPow_mono (by omega) hrem)
         have hpeel:=z0m (p:=p) hQ hτ
         rcases scan_exact_res_and_step h1ne hQ hrem' (by simp [inDelta]) (by omega)
          hpeel.1 ht hs12 hstep with ⟨hd',ht',hv⟩ | ⟨hd',_,hv⟩
         · right;right;right;exact ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨r1,r2,hr2,h12,hr1lt,Or.inl ⟨hd',Or.inr (Or.inr (Or.inr (Or.inr ⟨rem,hrem,hτ,t+1,ht',hv⟩)))⟩⟩))))⟩
         · right;right;right
           refine ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨r1,r2,hr2,h12,hr1lt,Or.inr (Or.inl ⟨hd',Or.inr (Or.inr (Or.inr ⟨rem/(p:ℚ)^Q,?_,0,Nat.zero_le _,?_⟩))⟩)⟩))))⟩
           · have:=zB (k:=Q) (m:=2*Q+1) (by omega) hrem
             rwa [show 2*Q+1 - Q=Q+1 by omega] at this
           · rw [hv,hmid,hpeel.2];simp only[Function.iterate_zero,id_eq]
             congr 1;have hpQ:(p:ℚ)^Q ≠ 0:=pow_ne_zero Q hp0
             have e1:(p:ℚ)^(2*Q)=(p:ℚ)^Q*(p:ℚ)^Q:=by rw [← pow_add];congr 1;ring
             rw [e1];field_simp [hpQ];ring
     all_goals omega
  ·
   have hs:s=b+13:=by
    simp only[za,List.mem_cons,List.not_mem_nil,or_false] at hs13
    rcases hs13 with rfl | rfl <;> exact heds.symm
   subst hs
   rcases hstate with ⟨he,_⟩ | hf | ⟨h,_⟩ | ⟨a,ha,hc⟩
   · exact absurd he.symm (hsb 13 (by omega))
   · rcases hf with ⟨h,_⟩ | ⟨_,_,_,i,_,hik,h,_⟩ | ⟨h,_⟩ <;> omega
   · omega
   · rcases hc with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨r1,r2,hr2,h12,hr1lt,⟨h,_⟩ | hc13 | ⟨h,_⟩⟩
     · omega
     · omega
     · omega
     · omega
     · omega
     · omega
     · set Q:=a+1;have hQ:1 ≤ Q:=Nat.succ_pos a
       rcases hc13.2 with ⟨h2,h1,t,ht,rfl⟩ | ⟨D',rem,hD',hrem,t,ht,rfl⟩ |
        ⟨D,rem,hgt,hrem,t,ht,rfl⟩ | ⟨rem,hrem,t,ht,rfl⟩
       · rcases zCode_scan_step (u:=b+13) (v:=b+14) (by omega) (3*Q - 1) t ht hs13 hstep
          with ⟨hd',ht',hv⟩ | ⟨hd',_,hv⟩
         · right;right;right;exact ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨r1,r2,hr2,h12,hr1lt,Or.inr (Or.inl ⟨hd',Or.inl ⟨h2,h1,t+1,ht',hv⟩⟩)⟩))))⟩
         · right;right;right;exact ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨r1,r2,hr2,h12,hr1lt,Or.inr (Or.inr ⟨hd',Or.inl ⟨h2,h1,0,Nat.zero_le _,by simpa using hv⟩⟩)⟩))))⟩
       · obtain ⟨hd',ht',hv⟩:=(zz (u:=b+13) (v:=b+14)
          hD' hm1ne hm1_1 (by simp [inDelta]) hrem rfl).2 t ht ed hs13 v hstep
         right;right;right;exact ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨r1,r2,hr2,h12,hr1lt,Or.inr (Or.inl ⟨hd',Or.inr (Or.inl ⟨D',rem,hD',hrem,t+1,ht',hv⟩)⟩)⟩))))⟩
       · have hrem_d:dvdPow p (D - Q+1) (rem/(p:ℚ)^Q):=by
          have:=zB (k:=Q) (m:=D+1) (by omega) hrem
          rwa [show D+1 - Q=D - Q+1 by omega] at this
         have hrem':dvdPow p (Q+1) ((p:ℚ)^(D - Q)*(-1:ℚ)+rem/(p:ℚ)^Q):=
          zh (by simpa [Int.cast_neg,Int.cast_one] using zj (p:=p) (z3 (by omega)) (zf (-1)))
           (dvdPow_mono (by omega) hrem_d)
         have hpeel:=z0m (p:=p) (τ:=(p:ℚ)^Q+((p:ℚ)^(D - Q)*(-1:ℚ)+rem/(p:ℚ)^Q)) (g:=Q) (rem:=(p:ℚ)^(D - Q)*(-1:ℚ)+rem/(p:ℚ)^Q) hQ rfl
         rcases scan_exact_res_and_step h1ne hQ hrem' (by simp [inDelta]) (by omega)
          hpeel.1 ht hs13 hstep with ⟨hd',ht',hv⟩ | ⟨hd',_,hv⟩
         · right;right;right;exact ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨r1,r2,hr2,h12,hr1lt,Or.inr (Or.inl ⟨hd',Or.inr (Or.inr (Or.inl ⟨D,rem,hgt,hrem,t+1,ht',hv⟩))⟩)⟩))))⟩
         · right;right;right
           refine ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨r1,r2,hr2,h12,hr1lt,Or.inr (Or.inr ⟨hd',Or.inr ⟨D - 2*Q,rem/(p:ℚ)^Q/(p:ℚ)^Q,by omega,?_,0,Nat.zero_le _,?_⟩⟩)⟩))))⟩
           · have:=zB (k:=Q) (m:=D - Q+1) (by omega) hrem_d
             rwa [show D - Q+1 - Q=D - 2*Q+1 by omega] at this
           · rw [hv,hmid,hpeel.2];simp only[Function.iterate_zero,id_eq]
             congr 1;have hpQ:(p:ℚ)^Q ≠ 0:=pow_ne_zero Q hp0
             have hpow:(p:ℚ)^(D - Q)=(p:ℚ)^Q*(p:ℚ)^(D - 2*Q):=by
              rw [← pow_add];congr 1;omega
             rw [hpow];field_simp [hpQ]
       · obtain ⟨hd',ht',hv⟩:=(zz (u:=b+13) (v:=b+14)
          hQ h2ne h21 (by simp [inDelta]) hrem rfl).2 t ht ed hs13 v hstep
         right;right;right;exact ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨r1,r2,hr2,h12,hr1lt,Or.inr (Or.inl ⟨hd',Or.inr (Or.inr (Or.inr ⟨rem,hrem,t+1,ht',hv⟩))⟩)⟩))))⟩
     all_goals omega
  ·
   have hs:s=b+14:=by
    simp only[za,List.mem_cons,List.not_mem_nil,or_false] at hs14
    rcases hs14 with rfl | rfl <;> exact heds.symm
   subst hs
   rcases hstate with ⟨he,_⟩ | hf | ⟨h,_⟩ | ⟨a,ha,hc⟩
   · exact absurd he.symm (hsb 14 (by omega))
   · rcases hf with ⟨h,_⟩ | ⟨_,_,_,i,_,hik,h,_⟩ | ⟨h,_⟩ <;> omega
   · omega
   · rcases hc with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨r1,r2,hr2,h12,hr1lt,⟨h,_⟩ | ⟨h,_⟩ | hc14⟩
     · omega
     · omega
     · omega
     · omega
     · omega
     · omega
     · omega
     · rcases hc14.2 with ⟨h2,h1,t,ht,rfl⟩ | ⟨D',rem,hD',hrem,t,ht,rfl⟩
       · rcases zCode_scan_step (u:=b+14) (v:=ins.2.1) (by simp [b,z5];omega)
          (3*(a+1) - 1) t ht hs14 hstep with ⟨hd',ht',hv⟩ | ⟨hd',_,hv⟩
         · right;right;right;exact ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨r1,r2,hr2,h12,hr1lt,Or.inr (Or.inr ⟨hd',Or.inl ⟨h2,h1,t+1,ht',hv⟩⟩)⟩))))⟩
         · left;exact ⟨hd',a,ha,by rw [hv];congr 1⟩
       · obtain ⟨hd',ht',hv⟩:=(zz (u:=b+14) (v:=ins.2.1)
          hD' hm1ne hm1_1 (by simp [inDelta]) hrem rfl).2 t ht ed hs14 v hstep
         right;right;right;exact ⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨r1,r2,hr2,h12,hr1lt,Or.inr (Or.inr ⟨hd',Or.inr ⟨D',rem,hD',hrem,t+1,ht',hv⟩⟩)⟩))))⟩
     all_goals omega
def modInv (K p idx:ℕ) (ins:zD) (n s:ℕ) (u:ℚ):Prop:=
 let b:=z5 K idx
 match ins.2.2 with
 | ⟨0,_⟩=>incInv p b n s u
 | ⟨1,_⟩=>testInv p 2 b n s u
 | ⟨2,_⟩=>testInv p 3 b n s u
 | ⟨3,_⟩=>frontInv2 p n b 2 s u
 | ⟨4,_⟩=>frontInv2 p n b 3 s u ∨
  (s=b+5 ∧ ∃ a,n=3*a+2 ∧ ∃ t ≤ a,u=(dStep p 0)^[t] (mStep p 1 (-1) (XCode p a (2*(a+1) - 1))))
 | ⟨5,_⟩=>con2Inv p b n s u
 | ⟨6,_⟩=>con3Inv p b n s u
lemma z26 {K idx:ℕ} {ins:zD} {n s:ℕ} {u:ℚ}
 (h:modInv K p idx ins n s u):isPriv K idx s:=by
 rcases ins with ⟨si,di,ki⟩
 fin_cases ki
 · rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [isPriv]
 · rcases h with ⟨_,_,_,rfl,_⟩;simp [isPriv];omega
 · rcases h with ⟨_,_,_,rfl,_⟩;simp [isPriv];omega
 · rcases h with ⟨rfl,_⟩ | ⟨_,_,_,i,hi1,hik,rfl,_⟩ | ⟨rfl,_⟩ <;> simp [isPriv] <;> omega
 · rcases h with (⟨rfl,_⟩ | ⟨_,_,_,i,hi1,hik,rfl,_⟩ | ⟨rfl,_⟩) | ⟨rfl,_⟩ <;> simp [isPriv] <;> omega
 · rcases h with (⟨rfl,_⟩ | ⟨_,_,_,i,hi1,hik,rfl,_⟩ | ⟨rfl,_⟩) | ⟨rfl,_⟩ |
    ⟨_,_,⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨_,_,_,⟨rfl,_⟩ | ⟨rfl,_⟩⟩⟩ <;>
    simp [isPriv] <;> omega
 · rcases h with (⟨rfl,_⟩ | ⟨_,_,_,i,hi1,hik,rfl,_⟩ | ⟨rfl,_⟩) | ⟨rfl,_⟩ |
    ⟨_,_,⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨_,_,_,_,_,⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩⟩⟩ <;>
    simp [isPriv] <;> omega
lemma z3y {K idx:ℕ} {ins:zD} (hp7:7 ≤ p)
 (hsrc:ins.1 < K) (hdst:ins.2.1 < K) (n:ℕ) :
 (∀ s u,modInv K p idx ins n s u → zV p u) ∧
 (∀ ed ∈ z4 K p idx ins,∀ s u v,
  ((s=ins.1 ∧ u=zCode p n) ∨ modInv K p idx ins n s u) →
  ed.1=s → edgeLocalStep p ed u v →
  (ed.2.1=ins.2.1 ∧ ∃ m,cpStepRel ins.2.2 n m ∧ v=zCode p m) ∨
   modInv K p idx ins n ed.2.1 v):=by
 have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
 rcases ins with ⟨si,di,ki⟩
 fin_cases ki
 · obtain ⟨hres,htr⟩:=z3B (p:=p) (K:=K) (idx:=idx) (ins:=(si,di,0)) rfl hsrc hdst n
   exact ⟨hres,fun ed he s u v hs heds hst=>by
    rcases htr ed he s u v hs heds hst with ⟨hd,hv⟩ | hinv
    · exact Or.inl ⟨hd,n+1,rfl,hv⟩
    · exact Or.inr hinv⟩
 · obtain ⟨hres,htr⟩:=z35 (p:=p) (K:=K) (idx:=idx) (ins:=(si,di,1)) rfl hsrc n
   exact ⟨hres,fun ed he s u v hs heds hst=>by
    rcases htr ed he s u v hs heds hst with ⟨hd,hm,hv⟩ | hinv
    · exact Or.inl ⟨hd,n,⟨hm,rfl⟩,hv⟩
    · exact Or.inr hinv⟩
 · obtain ⟨hres,htr⟩:=z34 (p:=p) (K:=K) (idx:=idx) (ins:=(si,di,2)) rfl hsrc n
   exact ⟨hres,fun ed he s u v hs heds hst=>by
    rcases htr ed he s u v hs heds hst with ⟨hd,hm,hv⟩ | hinv
    · exact Or.inl ⟨hd,n,⟨hm,rfl⟩,hv⟩
    · exact Or.inr hinv⟩
 ·
  set b:=z5 K idx
  have hE:z4 K p idx (si,di,3)=frontEdges si di b 2 (-1) 2:=by
   simp [z4,frontEdges,b]
  refine ⟨fun _ _ hf=>z0u hp7 hf,?_⟩
  intro ed he s u v hs heds hst
  change ed ∈ z4 K p idx (si,di,3) at he
  rw [hE] at he
  rcases front_sound hp7 (Or.inl rfl) (by simp [b,z5];omega)
   he hs heds hst with hstay | ⟨hd,c,hc1,hcn,hres⟩
  · exact Or.inr hstay
  · rcases hres with ⟨hc_eq,hv⟩ | ⟨h25,_⟩
    · left;refine ⟨hd,n - c,by dsimp [cpStepRel];omega,?_⟩
      rw [hv,z2N (z18 (z20 _ _)),neg_neg]
      have hQ:1 ≤ n - c+1:=Nat.succ_pos _
      have h1:(2 - 1)*(n - c+1) - 1=n - c:=by simp
      rw [h1]
      have hT1:=z0G (p:=p) (n - c) 1 le_rfl
      simp only[one_mul,Finset.range_one,Finset.sum_singleton,Nat.zero_add,
       show n - c+1 - 1=n - c by omega] at hT1
      rw [hT1];simp only[mStep,zCode,Int.cast_one,Int.cast_neg,one_mul,neg_mul]
      rw [show -((p:ℚ)*(p:ℚ)^(n - c))+1=1 - (p:ℚ)^(n - c+1) by rw [pow_succ];ring]
    · omega
 ·
  set b:=z5 K idx
  have hE:z4 K p idx (si,di,4) =
   frontEdges si (b+5) b 3 (-1) 1++za (b+5) di 1 1 (-1):=by
   simp [z4,frontEdges,za,b,List.range_succ]
  refine ⟨?_,?_⟩
  · rintro s u (hf | ⟨_,a,_,t,ht,rfl⟩)
    · exact z0u hp7 hf
    · have hbl:=z0a (p:=p) a 2 (by omega)
      have hQ:1 ≤ a+1:=Nat.succ_pos a
      have hd:dvdPow p (a+1+1) (∑ j ∈ Finset.range 1,(p:ℚ)^((j+2)*(a+1))):=
       z0d _ fun j _=>z3 (by nlinarith)
      exact zN (e:=1) (by simp) hQ hd (by simp [inDelta]) (by simpa only [Int.cast_one,mul_one,Nat.reduceSub] using hbl.1) t ht
  · intro ed he s u v hs heds hst
    change ed ∈ z4 K p idx (si,di,4) at he
    rw [hE,List.mem_append] at he
    rcases he with hf | hs5
    · have hst0:(s=si ∧ u=zCode p n) ∨ frontInv2 p n b 3 s u:=by
       rcases hs with h0 | hf' | ⟨h5,_⟩
       · exact Or.inl h0
       · exact Or.inr hf'
       · exfalso
         simp only[frontEdges,List.mem_append,List.mem_flatMap,List.mem_range,
          List.mem_cons,List.not_mem_nil,or_false] at hf
         rcases hf with ((rfl | rfl | rfl | rfl) | ⟨i,hi,rfl | rfl⟩) | (rfl | rfl | rfl | rfl) <;>
          simp [b,z5] at heds h5 <;> omega
      rcases front_sound hp7 (Or.inr (Or.inl rfl)) (by simp [b,z5];omega)
       hf hst0 heds hst with hstay | ⟨hd,c,hc1,hcn,hres⟩
      · exact Or.inr (Or.inl hstay)
      · rcases hres with ⟨hc_eq,hv⟩ | ⟨h35,_⟩
        · right;right;refine ⟨hd,n - c,by omega,0,Nat.zero_le _,?_⟩
          rw [hv,z0L];simp
        · omega
    · have h5:s=b+5:=by
       simp only[za,List.mem_cons,List.not_mem_nil,or_false] at hs5
       rcases hs5 with rfl | rfl <;> exact heds.symm
      subst h5
      rcases hs with ⟨he',_⟩ | hf' | ⟨_,a,ha,t,ht,rfl⟩
      · simp [b,z5] at he';omega
      · rcases hf' with ⟨h,_⟩ | ⟨_,_,_,i,_,hik,h,_⟩ | ⟨h,_⟩ <;> omega
      · have hbl:=z0a (p:=p) a 2 (by omega)
        have hQ:1 ≤ a+1:=Nat.succ_pos a
        have hd:dvdPow p (a+1+1) (∑ j ∈ Finset.range 1,(p:ℚ)^((j+2)*(a+1))):=
         z0d _ fun j _=>z3 (by nlinarith)
        rcases scan_exact_res_and_step (e:=1) (by simp) hQ hd (by simp [inDelta]) (by dsimp [b,z5];simp only[Prod.mk.eta] at hdst;omega)
         (by simpa only [Int.cast_one,mul_one,Nat.reduceSub] using hbl.1) ht hs5 hst with ⟨hd',ht',hv⟩ | ⟨hd',_,hv⟩
        · right;right;exact ⟨hd',a,ha,t+1,ht',hv⟩
        · left;refine ⟨hd',a,ha,?_⟩
          rw [hv,hbl.2.2]
          simp only[Nat.reduceSub,Finset.range_one,Finset.sum_singleton,Nat.zero_add,
           one_mul,show a+1 - 1=a by omega,mStep,zCode,Int.cast_one,Int.cast_neg,
           one_mul,neg_mul]
          rw [show -((p:ℚ)*(p:ℚ)^a)+1=1 - (p:ℚ)^(a+1) by rw [pow_succ];ring]
 · obtain ⟨hres,htr⟩:=z3h (p:=p) (K:=K) (idx:=idx) (ins:=(si,di,5)) hp7 rfl hsrc hdst n
   exact ⟨hres,fun ed he s u v hs heds hst=>by
    rcases htr ed he s u v hs heds hst with ⟨hd,a,ha,hv⟩ | hinv
    · exact Or.inl ⟨hd,2*a+1,⟨a,ha,rfl⟩,hv⟩
    · exact Or.inr hinv⟩
 · obtain ⟨hres,htr⟩:=z3p (p:=p) (K:=K) (idx:=idx) (ins:=(si,di,6)) hp7 rfl hsrc hdst n
   exact ⟨hres,fun ed he s u v hs heds hst=>by
    rcases htr ed he s u v hs heds hst with ⟨hd,a,ha,hv⟩ | hinv
    · exact Or.inl ⟨hd,3*a+2,⟨a,ha,rfl⟩,hv⟩
    · exact Or.inr hinv⟩
inductive EdgePath (p:ℕ) (E:List Edge):ℕ × ℚ → ℕ × ℚ → Prop
 | refl (x:ℕ × ℚ):EdgePath p E x x
 | step {ed:Edge} {u v:ℚ} {tgt:ℕ × ℚ} :
  ed ∈ E → edgeLocalStep p ed u v → EdgePath p E (ed.2.1,v) tgt → EdgePath p E (ed.1,u) tgt
lemma EdgePath.trans {E:List Edge} {x y z:ℕ × ℚ}
 (h1:EdgePath p E x y) (h2:EdgePath p E y z):EdgePath p E x z:=by
 induction h1 with
 | refl _=>exact h2
 | step he hs _ ih=>exact EdgePath.step he hs (ih h2)
lemma EdgePath.single {E:List Edge} {ed:Edge} {u v:ℚ}
 (he:ed ∈ E) (hs:edgeLocalStep p ed u v):EdgePath p E (ed.1,u) (ed.2.1,v):=
 EdgePath.step he hs (EdgePath.refl _)
lemma EdgePath.mono {E₁ E₂:List Edge} {x y:ℕ × ℚ} (hsub:∀ e ∈ E₁,e ∈ E₂)
 (h:EdgePath p E₁ x y):EdgePath p E₂ x y:=by
 induction h with
 | refl x=>exact EdgePath.refl x
 | step he hs _ ih=>exact EdgePath.step (hsub _ he) hs ih
lemma zR {E:List Edge} {s:ℕ} {z:ℚ} (he:(s,s,0,1,0) ∈ E)
 {k:ℕ} (h:∀ j < k,intAt p ((dStep p 0)^[j] z) ∧ res p ((dStep p 0)^[j] z)=0) :
 EdgePath p E (s,z) (s,(dStep p 0)^[k] z):=by
 induction k generalizing z with
 | zero=>exact EdgePath.refl _
 | succ k ih =>
  have h0:=h 0 (Nat.succ_pos k)
  simp only[Function.iterate_zero,id_eq] at h0
  refine EdgePath.step he ⟨h0.1,by simpa using h0.2,rfl⟩ ?_
  have hmid:mStep p 1 0 (dStep p 0 z)=dStep p 0 z:=by simp [mStep]
  rw [hmid,Function.iterate_succ_apply]
  exact ih fun j hj=>by simpa [Function.iterate_succ_apply] using h (j+1) (by omega)
lemma z07 {E:List Edge} {u v:ℕ} {e a c:ℤ} {z rem:ℚ} {k:ℕ}
 (hsub:∀ ed ∈ za u v e a c,ed ∈ E)
 (he:(e:ZMod p) ≠ 0) (hk:1 ≤ k) (hrem:dvdPow p (k+1) rem)
 (hz:(p:ℚ)*z=(p:ℚ)^k*(e:ℚ)+rem) :
 EdgePath p E (u,z) (v,mStep p a c (dStep p e ((dStep p 0)^[k - 1] z))):=by
 have hlead:=z0I he hk hrem hz
 have hloop:EdgePath p E (u,z) (u,(dStep p 0)^[k - 1] z):=
  zR (hsub _ (by simp [za])) fun j hj=>by
   have hl:=zd hlead (show j ≤ k - 1 by omega)
   exact ⟨zb hl,z8 (by omega) hl⟩
 have hlast:=zd hlead (show k - 1 ≤ k - 1 by omega)
 rw [Nat.sub_self] at hlast
 exact hloop.trans (EdgePath.single (ed:=(u,v,e,a,c)) (hsub _ (by simp [za]))
  ⟨zb hlast,zc hlast,rfl⟩)
lemma z0n {E:List Edge} {u v:ℕ} (n:ℕ)
 (hsub:∀ ed ∈ za u v 1 1 0,ed ∈ E) :
 EdgePath p E (u,zCode p n) (v,zCode p n):=by
 have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
 have hl:=z0s (p:=p) n
 have hloop:EdgePath p E (u,zCode p n) (u,(dStep p 0)^[n] (zCode p n)):=
  zR (hsub _ (by simp [za])) fun j hj=>by
   have h:=zd hl (show j ≤ n by omega)
   exact ⟨zb h,z8 (by omega) h⟩
 have hlast:=zd hl (le_refl n)
 rw [Nat.sub_self] at hlast
 have hfin:mStep p 1 0 (dStep p 1 ((dStep p 0)^[n] (zCode p n)))=zCode p n:=by
  simp only[mStep,Int.cast_one,Int.cast_zero,one_mul,zero_mul,zero_add,div_one,
   zX,zCode]
  have hpt0:(p:ℚ)^n ≠ 0:=pow_ne_zero n hp0
  rw [show (p:ℚ)^n/(1 - (p:ℚ)^(n+1))/(p:ℚ)^n=1/(1 - (p:ℚ)^(n+1)) by
   field_simp [hpt0]]
  exact zp (p:=p) (n+1) (Nat.succ_pos n)
 exact hloop.trans (EdgePath.single (ed:=(u,v,1,1,0)) (hsub _ (by simp [za]))
  ⟨zb hlast,by simpa using zc hlast,hfin.symm⟩)
lemma z10 {E:List Edge} {src dst bG k:ℕ} {aLast cLast:ℤ} {a:ℕ}
 (hp7:7 ≤ p) (hk:k=2 ∨ k=3 ∨ k=5)
 (hsub:∀ ed ∈ frontEdges src dst bG k aLast cLast,ed ∈ E) :
 let Q:=a+1
 let n:=k*Q - 1
 EdgePath p E (src,zCode p n)
  (dst,mStep p aLast cLast (-(XCode p a ((k - 1)*Q - 1)))):=by
 intro Q n
 have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
 have h1ne:((1:ℤ):ZMod p) ≠ 0:=by simp
 have h2ne:((2:ℤ):ZMod p) ≠ 0:=zS (p:=p) (n:=2) (by norm_num) (by omega)
 have hQ:1 ≤ Q:=Nat.succ_pos a
 set c:=(k - 1)*Q
 have hk2:2 ≤ k:=by rcases hk with rfl | rfl | rfl <;> omega
 have hc1:1 ≤ c:=Nat.mul_pos (by omega) hQ
 have hkq:k*Q=(k - 1)*Q+Q:=by
  conv_lhs=>rw [show k=(k - 1)+1 by omega];ring
 have hcn:c ≤ n:=by simp only[c,n];omega
 have hnc:n - c=a:=by simp only[c,n,Q] at hkq ⊢;omega
 have hnp1:n+1=k*Q:=by simp only[n];exact Nat.sub_add_cancel (Nat.mul_pos (by omega) hQ)
 have hlz:=z0s (p:=p) n
 have he1:(src,bG,0,1,0) ∈ E:=hsub _ (by simp [frontEdges])
 have he2:(bG,bG,0,1,0) ∈ E:=hsub _ (by simp [frontEdges])
 have he3:(bG,bG+1,0,1,-1) ∈ E:=hsub _ (by simp [frontEdges])
 have hto_z0:EdgePath p E (src,zCode p n) (bG+1,mStep p 1 (-1) ((dStep p 0)^[c] (zCode p n))):=by
  have hlt_n:1 ≤ n:=by
   have:2 ≤ k*Q:=by nlinarith
   simp only[n];omega
  by_cases hc_eq1:c=1
  · simp only[hc_eq1,Function.iterate_one]
    exact EdgePath.single (ed:=(src,bG+1,0,1,-1)) (hsub _ (by simp [frontEdges]))
     ⟨zb hlz,by simpa using z8 hlt_n hlz,by simp⟩
  · have hc2:2 ≤ c:=by omega
    have hstep1:EdgePath p E (src,zCode p n) (bG,(dStep p 0)^[1] (zCode p n)):=
     EdgePath.single he1 ⟨zb hlz,by simpa using z8 hlt_n hlz,by simp [mStep]⟩
    have hloop:EdgePath p E (bG,(dStep p 0)^[1] (zCode p n)) (bG,(dStep p 0)^[c - 1] (zCode p n)):=by
     have:=zR (z:=(dStep p 0)^[1] (zCode p n)) he2 (k:=c - 2) fun j hj=>by
      rw [← Function.iterate_add_apply]
      have h:=zd hlz (show j+1 ≤ n by omega)
      exact ⟨zb h,z8 (by omega) h⟩
     rw [← Function.iterate_add_apply,show c - 2+1=c - 1 by omega] at this;exact this
    have hlc:=zd hlz (show c - 1 ≤ n by omega)
    have hjump:EdgePath p E (bG,(dStep p 0)^[c - 1] (zCode p n))
     (bG+1,mStep p 1 (-1) ((dStep p 0)^[c] (zCode p n))):=
     EdgePath.single he3 ⟨zb hlc,by simpa using z8 (by omega) hlc,by
      change mStep p 1 (-1) ((dStep p 0)^[c] (zCode p n)) =
       mStep p 1 (-1) (dStep p 0 ((dStep p 0)^[c - 1] (zCode p n)))
      congr 1
      conv_lhs=>rw [← Nat.sub_add_cancel hc1,Function.iterate_succ_apply']⟩
    exact (hstep1.trans hloop).trans hjump
 set z0:ℚ:=mStep p 1 (-1) ((dStep p 0)^[c] (zCode p n))
 have hz0:(p:ℚ)*z0=(p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^(k*Q)):=by
  have hcomp:=z1x (p:=p) hc1 hcn
  rw [show n - c+1=Q by omega,hnp1] at hcomp;exact hcomp
 have hexp0:=z1c (p:=p) Q (k - 1) hQ (by omega)
 rw [show k - 1+1=k by omega,show k - 1+2=k+1 by omega,show k - 1+3=k+2 by omega] at hexp0
 have hexp:dvdPow p ((k+1)*Q)
  ((p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^(k*Q)) -
   ∑ j ∈ Finset.range k,(p:ℚ)^((j+1)*Q)):=by
  have hsplit:(p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^(k*Q)) -
   ∑ j ∈ Finset.range k,(p:ℚ)^((j+1)*Q) =
   ((p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^(k*Q)) -
    ((∑ j ∈ Finset.range k,(p:ℚ)^((j+1)*Q))+2*(p:ℚ)^((k+1)*Q))) +
   (p:ℚ)^((k+1)*Q)*(2:ℚ):=by ring
  rw [hsplit]
  exact zh (dvdPow_mono (by nlinarith) hexp0)
   (zj (zv (p:=p) ((k+1)*Q)) (by simpa using zf (p:=p) 2))
 have hpeel_tau:∀ (m:ℕ),m ≤ k →
  (p:ℚ)*(fun x=>dStep p 1 ((dStep p 0)^[Q - 1] x))^[m] z0 =
   (∑ j ∈ Finset.range (k - m),(p:ℚ)^((j+1)*Q)) +
   ((p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^(k*Q)) -
    ∑ j ∈ Finset.range k,(p:ℚ)^((j+1)*Q))/(p:ℚ)^(m*Q):=by
  intro m hm
  induction m with
  | zero=>simp [hz0]
  | succ m' ihm' =>
   have hprev:=ihm' (by omega)
   have hlen:k - m'=(k - (m'+1))+1:=by omega
   rw [hlen,Finset.sum_range_succ'] at hprev
   simp only[Nat.zero_add,one_mul] at hprev
   have ha:=z0b (p:=p) (k:=Q) (e:=1) hQ
    (rem:=(∑ j ∈ Finset.range (k - (m'+1)),(p:ℚ)^((j+2)*Q)) +
     ((p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^(k*Q)) -
      ∑ j ∈ Finset.range k,(p:ℚ)^((j+1)*Q))/(p:ℚ)^(m'*Q))
    (by rw [hprev];ring)
   rw [Function.iterate_succ_apply',ha,add_div,Finset.sum_div]
   have hQ0:(p:ℚ)^Q ≠ 0:=pow_ne_zero Q hp0
   congr 1
   · refine Finset.sum_congr rfl fun j _=>?_
     rw [show (j+2)*Q=Q+(j+1)*Q by ring,pow_add];field_simp [hQ0]
   · rw [div_div,← pow_add,show m'*Q+Q=(m'+1)*Q by ring]
 have hscan_k1:∀ (m:ℕ),m ≤ k - 1 →
  EdgePath p E (bG+1,z0)
   (bG+1+m,(fun x=>dStep p 1 ((dStep p 0)^[Q - 1] x))^[m] z0):=by
  intro m hm
  induction m with
  | zero=>simp;exact EdgePath.refl _
  | succ m' ih =>
   refine (ih (by omega)).trans ?_
   have hsub_m:∀ ed ∈ za (bG+1+m') (bG+2+m') 1 1 0,ed ∈ E:=by
    intro ed hed;apply hsub;simp only[frontEdges,List.mem_append,List.mem_flatMap]
    left;right;exact ⟨m',List.mem_range.mpr (by omega),hed⟩
   have hcur:=hpeel_tau m' (by omega)
   have hlen:k - m'=(k - (m'+1))+1:=by omega
   rw [hlen,Finset.sum_range_succ'] at hcur;simp only[Nat.zero_add,one_mul] at hcur
   have hrem_d:dvdPow p (Q+1)
    ((∑ j ∈ Finset.range (k - (m'+1)),(p:ℚ)^((j+2)*Q)) +
     ((p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^(k*Q)) -
      ∑ j ∈ Finset.range k,(p:ℚ)^((j+1)*Q))/(p:ℚ)^(m'*Q)):=by
    refine zh (z0d _ fun j _=>z3 (by nlinarith)) ?_
    have hd:=zB (k:=m'*Q) (m:=(k+1)*Q) (by nlinarith) hexp
    have hsub_ge:Q+1 ≤ (k+1)*Q - m'*Q:=by
     rw [← Nat.sub_mul]
     have hkm:2 ≤ k+1 - m':=by omega
     nlinarith
    exact dvdPow_mono hsub_ge hd
   have hsc:=z07 hsub_m h1ne hQ hrem_d (by rw [hcur];ring)
   simp only[mStep,Int.cast_one,Int.cast_zero,one_mul,zero_mul,zero_add,div_one] at hsc
   rw [← Function.iterate_succ_apply' (f:=fun x=>dStep p 1 ((dStep p 0)^[Q - 1] x)) m' z0] at hsc
   simpa [show bG+1+(m'+1)=bG+2+m' by omega] using hsc
 have hto_bk:EdgePath p E (bG+1,z0)
  (bG+k,(fun x=>dStep p 1 ((dStep p 0)^[Q - 1] x))^[k - 1] z0):=by
  simpa [show bG+1+(k - 1)=bG+k by omega] using hscan_k1 (k - 1) le_rfl
 have hsub_bk:∀ ed ∈ za (bG+k) (bG+k+1) 1 1 1,ed ∈ E:=by
  intro ed hed;apply hsub
  simp only[za,List.mem_cons,List.not_mem_nil,or_false] at hed
  rcases hed with rfl | rfl <;> simp [frontEdges]
 have hcur_bk:=hpeel_tau (k - 1) (by omega)
 rw [show k - (k - 1)=1 by omega,Finset.range_one,Finset.sum_singleton,
  Nat.zero_add,one_mul] at hcur_bk
 have hrem_bk:dvdPow p (Q+1)
  (((p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^(k*Q)) -
   ∑ j ∈ Finset.range k,(p:ℚ)^((j+1)*Q))/(p:ℚ)^((k - 1)*Q)):=by
  have hd:=zB (k:=(k - 1)*Q) (m:=(k+1)*Q) (by nlinarith) hexp
  have heq:(k+1)*Q - (k - 1)*Q=2*Q:=by
   rw [← Nat.sub_mul];congr 1;omega
  rw [heq] at hd;exact dvdPow_mono (by omega) hd
 have hsc_bk:=z07 hsub_bk h1ne hQ hrem_bk (by rw [hcur_bk];ring)
 set τk:ℚ:=((p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^(k*Q)) -
  ∑ j ∈ Finset.range k,(p:ℚ)^((j+1)*Q))/(p:ℚ)^((k - 1)*Q)
 have hτk_next:(fun x=>dStep p 1 ((dStep p 0)^[Q - 1] x))^[k] z0 =
  τk/(p:ℚ)^Q/(p:ℚ):=by
  have h:=hpeel_tau k le_rfl
  simp only[Nat.sub_self,Finset.range_zero,Finset.sum_empty,zero_add] at h
  apply mul_left_cancel₀ hp0;rw [h,mul_div_cancel₀ _ hp0]
  simp only[τk,div_div,← pow_add,show (k - 1)*Q+Q=k*Q by
   calc (k - 1)*Q+Q=((k - 1)+1)*Q:=by ring
    _=k*Q:=by rw [Nat.sub_add_cancel (by omega)]]
 have hlast_val:dStep p 1 ((dStep p 0)^[Q - 1]
  ((fun x=>dStep p 1 ((dStep p 0)^[Q - 1] x))^[k - 1] z0)) =
  (p:ℚ)^Q*((∑ j ∈ Finset.range k,(p:ℚ)^(j*Q))+1) /
   (1 - (p:ℚ)^Q - (p:ℚ)^(k*Q))/(p:ℚ):=by
  rw [← Function.iterate_succ_apply' (f:=fun x=>dStep p 1 ((dStep p 0)^[Q - 1] x)) (k - 1) z0,
   show (k - 1).succ=k by omega,hτk_next]
  congr 1
  have h:=z13 (p:=p) Q k hQ (by omega)
  rw [show τk/(p:ℚ)^Q=((p:ℚ)^Q/(1 - (p:ℚ)^Q - (p:ℚ)^(k*Q)) -
   ∑ j ∈ Finset.range k,(p:ℚ)^((j+1)*Q))/(p:ℚ)^(k*Q) by
   simp only[τk,div_div,← pow_add,show (k - 1)*Q+Q=k*Q by
    calc (k - 1)*Q+Q=((k - 1)+1)*Q:=by ring
     _=k*Q:=by rw [Nat.sub_add_cancel (by omega)]]]
  exact h
 have hsub_end:∀ ed ∈ za (bG+k+1) dst 2 aLast cLast,ed ∈ E:=by
  intro ed hed;apply hsub
  simp only[za,List.mem_cons,List.not_mem_nil,or_false] at hed
  rcases hed with rfl | rfl <;> simp [frontEdges]
 have hout:=z1m (p:=p) a k (by omega)
 exact hto_z0.trans (hto_bk.trans (hsc_bk.trans (by
  rw [hlast_val]
  set x_in:=(p:ℚ)^Q*((∑ j ∈ Finset.range k,(p:ℚ)^(j*Q))+1) /
   (1 - (p:ℚ)^Q - (p:ℚ)^(k*Q))/(p:ℚ)
  set w:=mStep p 1 1 x_in
  set Hsum:=∑ j ∈ Finset.range k,(p:ℚ)^(j*Q)
  have hH_ge:dvdPow p Q (Hsum - 1):=by
   have:Hsum=1+∑ j ∈ Finset.range (k - 1),(p:ℚ)^((j+1)*Q):=by
    simp only[Hsum];conv_lhs=>rw [show k=(k - 1)+1 by omega]
    rw [Finset.sum_range_succ'];simp [add_comm]
   rw [this,add_sub_cancel_left]
   exact z0d _ fun j _=>z3 (Nat.le_mul_of_pos_left Q (Nat.succ_pos j))
  have hHi:intAt p Hsum:=hout.2.1
  have hHr:res p Hsum=1:=hout.2.2.1
  have hHne:Hsum ≠ 0:=fun h0=>by rw [h0,res_zero] at hHr;exact zero_ne_one hHr
  have hpw:(p:ℚ)*w=(p:ℚ)^Q*(2:ℚ) +
   (p:ℚ)^Q*(1 - Hsum)/Hsum:=by
   have hw_eq:(p:ℚ)*w=(p:ℚ)^Q*(Hsum+1)/Hsum:=hout.1
   rw [hw_eq];field_simp [hHne];ring
  have hrem_w:dvdPow p (Q+1) ((p:ℚ)^Q*(1 - Hsum)/Hsum):=by
   have h1:dvdPow p Q (1 - Hsum):=by
    rw [show 1 - Hsum = -(Hsum - 1) by ring];exact z0z hH_ge
   have h2:=z08 (zv Q) h1
   exact dvdPow_mono (by omega) (zI h2 hHi (by rw [hHr];exact one_ne_zero))
  have hsc:=z07 hsub_end h2ne hQ hrem_w hpw
  have hfin:=hout.2.2.2
  have hfin':dStep p 2 ((dStep p 0)^[Q - 1] w) = -(XCode p a ((k - 1)*Q - 1)):=by
   have:=congr_arg Neg.neg hfin;simpa only [neg_neg] using this
  rwa [hfin'] at hsc)))
lemma z2X {K idx:ℕ} {ins:zD} {n m:ℕ} (hp7:7 ≤ p)
 (hsrc:ins.1 < K) (hdst:ins.2.1 < K) (hstep:cpStepRel ins.2.2 n m) :
 EdgePath p (z4 K p idx ins) (ins.1,zCode p n) (ins.2.1,zCode p m):=by
 have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.out.ne_zero
 have h1ne:((1:ℤ):ZMod p) ≠ 0:=by simp
 have hm1ne:((-1:ℤ):ZMod p) ≠ 0:=by simp
 rcases ins with ⟨si,di,ki⟩
 set b:=z5 K idx
 fin_cases ki
 ·
  simp only[cpStepRel] at hstep;subst hstep
  cases n with
  | zero =>
   have h1:=EdgePath.single (E:=z4 K p idx (si,di,0))
    (ed:=(si,b+1,1,1,1 - (p:ℤ))) (by simp [z4,b])
    (u:=zCode p 0) (v:=1/(1 - (p:ℚ)^2))
    ⟨z0k 0,by simp [z05 (p:=p)],by
     have hd1:1 - (p:ℚ) ≠ 0:=by
      have hlt:(1:ℚ) < (p:ℚ):=by exact_mod_cast hp.out.one_lt
      linarith
     have hd2:1 - (p:ℚ)^2 ≠ 0:=by
      have hlt:(1:ℚ) < (p:ℚ)^2:=one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by omega)
      linarith
     have hdz:dStep p 1 (zCode p 0)=1/(1 - (p:ℚ)):=by
      simp only[dStep,zCode,pow_zero,Int.cast_one];field_simp [hp0,hd1];ring
     rw [hdz];simp only[mStep,Int.cast_sub,Int.cast_one,Int.cast_natCast,one_mul]
     field_simp [hd1,hd2];ring⟩
   have h2:=EdgePath.single (E:=z4 K p idx (si,di,0))
    (ed:=(b+1,di,1,1,0)) (by simp [z4,b])
    (u:=1/(1 - (p:ℚ)^2)) (v:=zCode p 1)
    ⟨(zb (by
     obtain ⟨hi,hr⟩:=zQ (p:=p) (k:=2) (by omega)
     simpa [hr] using zA (zq (p:=p) (k:=0) (e:=1) (by simp))
      hi (by rw [hr];exact one_ne_zero))),
     by
      obtain ⟨hi,hr⟩:=zQ (p:=p) (k:=2) (by omega)
      have hl:=zA (zq (p:=p) (k:=0) (e:=1) (by simp))
       hi (by rw [hr];exact one_ne_zero)
      simpa [hr] using zc hl,
     by simp only[mStep,Int.cast_one,Int.cast_zero,one_mul,zero_mul,zero_add,div_one]
        exact (zp (p:=p) 2 (by omega)).symm⟩
   exact h1.trans h2
  | succ k =>
   have h1:=EdgePath.single (E:=z4 K p idx (si,di,0))
    (ed:=(si,b,0,1,(p:ℤ) - (p:ℤ)*(p:ℤ))) (by simp [z4,b])
    ⟨z0k (k+1),by simp [z05],(z2d (p:=p) k).symm⟩
   have hl:∀ j,zw p j 1 ((p:ℚ)^j/(1 - (p:ℚ)^(k+3))):=fun j=>by
    obtain ⟨hi,hr⟩:=zQ (p:=p) (k:=k+3) (by omega)
    simpa [hr] using zA (zq (p:=p) (k:=j) (e:=1) (by simp))
     hi (by rw [hr];exact one_ne_zero)
   have hstep_d:∀ t ≤ k,(dStep p 0)^[t] ((p:ℚ)^k/(1 - (p:ℚ)^(k+3))) =
    (p:ℚ)^(k - t)/(1 - (p:ℚ)^(k+3)):=by
    intro t ht;induction t with
    | zero=>simp
    | succ t ih =>
     rw [Function.iterate_succ_apply',ih (by omega),
      show k - t=(k - (t+1))+1 by omega]
     exact zx _ _
   have hloop:=zR (E:=z4 K p idx (si,di,0)) (s:=b)
    (z:=(p:ℚ)^k/(1 - (p:ℚ)^(k+3))) (by simp [z4,b]) (k:=k) fun j hj=>by
     rw [hstep_d j (by omega)]
     exact ⟨zb (hl _),z8 (by omega) (hl _)⟩
   have h2:=EdgePath.single (E:=z4 K p idx (si,di,0))
    (ed:=(b,di,1,1,0)) (by simp [z4,b])
    (u:=1/(1 - (p:ℚ)^(k+3))) (v:=zCode p (k+2))
    ⟨by simpa using zb (hl 0),by simpa using zc (hl 0),
     by simp only[mStep,Int.cast_one,Int.cast_zero,one_mul,zero_mul,zero_add,div_one]
        exact (zp (p:=p) (k+3) (by omega)).symm⟩
   rw [hstep_d k le_rfl,Nat.sub_self,pow_zero] at hloop
   exact h1.trans (hloop.trans h2)
 ·
  rcases hstep with ⟨hmod,rfl⟩
  cases m with
  | zero =>
   exact EdgePath.single (ed:=(si,di,1,1,0)) (by simp [z4,b])
    ⟨z0k 0,by simp [z05 (p:=p)],
     by simp only[mStep,Int.cast_one,Int.cast_zero,one_mul,zero_mul,zero_add,div_one]
        simpa [zCode] using (zp (p:=p) 1 le_rfl).symm⟩
  | succ k =>
   have hl:∀ r ≤ k+1,zw p (k+1 - r) 1 ((p:ℚ)^(k+1 - r)/(1 - (p:ℚ)^(k+2))):=
    fun r hr=>z00 (k+1) r hr
   have h1:=EdgePath.single (E:=z4 K p idx (si,di,1))
    (ed:=(si,b+1,0,1,0)) (by simp [z4,b])
    ⟨z0k (k+1),by rw [z05 (p:=p)];simp,
     by simp only[mStep,zCode,Int.cast_one,Int.cast_zero,one_mul,zero_mul,zero_add,div_one]
        exact (zx (p:=p) k _).symm⟩
   have hrev:∀ (rem j:ℕ),rem+j=k →
    EdgePath p (z4 K p idx (si,di,1))
     (b+(j+1) % 2,(p:ℚ)^rem/(1 - (p:ℚ)^(k+2)))
     (b+(k+1) % 2,1/(1 - (p:ℚ)^(k+2))):=by
    intro rem;induction rem with
    | zero=>intro j hj;subst hj;simp;exact EdgePath.refl _
    | succ rem ih =>
     intro j hj
     have hpar:(j+1) % 2=0 ∨ (j+1) % 2=1:=by omega
     have hl':=hl (j+1) (by omega)
     rw [show k+1 - (j+1)=rem+1 by omega] at hl'
     rcases hpar with hp0' | hp1'
     · have hed:(b,b+1,0,1,0) ∈ z4 K p idx (si,di,1):=by simp [z4,b]
       have hst:=EdgePath.single hed ⟨zb hl',by simpa using z8 (by omega) hl',
        by simp only[mStep,Int.cast_one,Int.cast_zero,one_mul,zero_mul,zero_add,div_one]
           exact (zx (p:=p) rem _).symm⟩
       have hnext:=ih (j+1) (by omega)
       rw [show j+1+1=j+2 by omega,show (j+2) % 2=1 by omega] at hnext
       rw [hp0',add_zero];exact hst.trans hnext
     · have hed:(b+1,b,0,1,0) ∈ z4 K p idx (si,di,1):=by simp [z4,b]
       have hst:=EdgePath.single hed ⟨zb hl',by simpa using z8 (by omega) hl',
        by simp only[mStep,Int.cast_one,Int.cast_zero,one_mul,zero_mul,zero_add,div_one]
           exact (zx (p:=p) rem _).symm⟩
       have hnext:=ih (j+1) (by omega)
       rw [show j+1+1=j+2 by omega,show (j+2) % 2=0 by omega,add_zero] at hnext
       rw [hp1'];exact hst.trans hnext
   have hmid:=hrev k 0 (by omega)
   have hpar:(k+1) % 2=0:=by omega
   rw [hpar,add_zero] at hmid
   have hlast:EdgePath p (z4 K p idx (si,di,1))
    (b,1/(1 - (p:ℚ)^(k+2))) (di,zCode p (k+1)):=
    EdgePath.single (ed:=(b,di,1,1,0)) (by simp [z4,b])
     ⟨by simpa only [Nat.sub_self,pow_zero] using zb (hl (k+1) le_rfl),
      by have h0:=hl (k+1) le_rfl;simp only[Nat.sub_self,pow_zero] at h0;simpa using zc h0,
      by simp only[mStep,Int.cast_one,Int.cast_zero,one_mul,zero_mul,zero_add,div_one]
         exact (zp (p:=p) (k+2) (by omega)).symm⟩
   exact h1.trans (hmid.trans hlast)
 ·
  rcases hstep with ⟨hmod,rfl⟩
  cases m with
  | zero =>
   exact EdgePath.single (ed:=(si,di,1,1,0)) (by simp [z4,b])
    ⟨z0k 0,by simp [z05 (p:=p)],
     by simp only[mStep,Int.cast_one,Int.cast_zero,one_mul,zero_mul,zero_add,div_one]
        simpa [zCode] using (zp (p:=p) 1 le_rfl).symm⟩
  | succ k =>
   have hl:∀ r ≤ k+1,zw p (k+1 - r) 1 ((p:ℚ)^(k+1 - r)/(1 - (p:ℚ)^(k+2))):=
    fun r hr=>z00 (k+1) r hr
   have h1:=EdgePath.single (E:=z4 K p idx (si,di,2))
    (ed:=(si,b+1,0,1,0)) (by simp [z4,b])
    ⟨z0k (k+1),by rw [z05 (p:=p)];simp,
     by simp only[mStep,zCode,Int.cast_one,Int.cast_zero,one_mul,zero_mul,zero_add,div_one]
        exact (zx (p:=p) k _).symm⟩
   have hrev:∀ (rem j:ℕ),rem+j=k →
    EdgePath p (z4 K p idx (si,di,2))
     (b+(j+1) % 3,(p:ℚ)^rem/(1 - (p:ℚ)^(k+2)))
     (b+(k+1) % 3,1/(1 - (p:ℚ)^(k+2))):=by
    intro rem;induction rem with
    | zero=>intro j hj;subst hj;simp;exact EdgePath.refl _
    | succ rem ih =>
     intro j hj
     have hpar:(j+1) % 3=0 ∨ (j+1) % 3=1 ∨ (j+1) % 3=2:=by omega
     have hl':=hl (j+1) (by omega)
     rw [show k+1 - (j+1)=rem+1 by omega] at hl'
     rcases hpar with hp0' | hp1' | hp2'
     · have hst:=EdgePath.single (E:=z4 K p idx (si,di,2))
        (ed:=(b,b+1,0,1,0)) (by simp [z4,b])
        ⟨zb hl',by simpa using z8 (by omega) hl',
         by simp only[mStep,Int.cast_one,Int.cast_zero,one_mul,zero_mul,zero_add,div_one]
            exact (zx (p:=p) rem _).symm⟩
       have hnext:=ih (j+1) (by omega)
       rw [show j+1+1=j+2 by omega,show (j+2) % 3=1 by omega] at hnext
       rw [hp0',add_zero];exact hst.trans hnext
     · have hst:=EdgePath.single (E:=z4 K p idx (si,di,2))
        (ed:=(b+1,b+2,0,1,0)) (by simp [z4,b])
        ⟨zb hl',by simpa using z8 (by omega) hl',
         by simp only[mStep,Int.cast_one,Int.cast_zero,one_mul,zero_mul,zero_add,div_one]
            exact (zx (p:=p) rem _).symm⟩
       have hnext:=ih (j+1) (by omega)
       rw [show j+1+1=j+2 by omega,show (j+2) % 3=2 by omega] at hnext
       rw [hp1'];exact hst.trans hnext
     · have hst:=EdgePath.single (E:=z4 K p idx (si,di,2))
        (ed:=(b+2,b,0,1,0)) (by simp [z4,b])
        ⟨zb hl',by simpa using z8 (by omega) hl',
         by simp only[mStep,Int.cast_one,Int.cast_zero,one_mul,zero_mul,zero_add,div_one]
            exact (zx (p:=p) rem _).symm⟩
       have hnext:=ih (j+1) (by omega)
       rw [show j+1+1=j+2 by omega,show (j+2) % 3=0 by omega,add_zero] at hnext
       rw [hp2'];exact hst.trans hnext
   have hmid:=hrev k 0 (by omega)
   have hpar:(k+1) % 3=0 ∨ (k+1) % 3=1:=by omega
   rcases hpar with h0 | h1p
   · rw [h0,add_zero] at hmid
     have hlast:=EdgePath.single (E:=z4 K p idx (si,di,2))
      (ed:=(b,di,1,1,0)) (by simp [z4,b])
      ⟨by simpa only [Nat.sub_self,pow_zero] using zb (hl (k+1) le_rfl),
       by have h0:=hl (k+1) le_rfl;simp only[Nat.sub_self,pow_zero] at h0;simpa using zc h0,
       by simp only[mStep,Int.cast_one,Int.cast_zero,one_mul,zero_mul,zero_add,div_one]
          exact (zp (p:=p) (k+2) (by omega)).symm⟩
     exact h1.trans (hmid.trans hlast)
   · rw [h1p] at hmid
     have hlast:=EdgePath.single (E:=z4 K p idx (si,di,2))
      (ed:=(b+1,di,1,1,0)) (by simp [z4,b])
      ⟨by simpa only [Nat.sub_self,pow_zero] using zb (hl (k+1) le_rfl),
       by have h0:=hl (k+1) le_rfl;simp only[Nat.sub_self,pow_zero] at h0;simpa using zc h0,
       by simp only[mStep,Int.cast_one,Int.cast_zero,one_mul,zero_mul,zero_add,div_one]
          exact (zp (p:=p) (k+2) (by omega)).symm⟩
     exact h1.trans (hmid.trans hlast)
 ·
  simp only[cpStepRel] at hstep;subst hstep
  have hE:z4 K p idx (si,di,3)=frontEdges si di b 2 (-1) 2:=by
   simp [z4,frontEdges,b]
  have hf:=z10 (p:=p) (E:=z4 K p idx (si,di,3))
   (src:=si) (dst:=di) (bG:=b) (k:=2) (aLast:=-1) (cLast:=2) (a:=m)
   hp7 (Or.inl rfl) (fun ed he=>by rwa [hE])
  have heq_n:2*(m+1) - 1=2*m+1:=by omega
  have heq_v:mStep p (-1) 2 (-(XCode p m ((2 - 1)*(m+1) - 1)))=zCode p m:=by
   rw [z2N (z18 (z20 _ _)),neg_neg,show (2 - 1)*(m+1) - 1=m by omega]
   have hT1:=z0G (p:=p) m 1 le_rfl
   simp only[one_mul,Finset.range_one,Finset.sum_singleton,Nat.zero_add,
    show m+1 - 1=m by omega] at hT1
   rw [hT1];simp only[mStep,zCode,Int.cast_one,Int.cast_neg,one_mul,neg_mul]
   rw [show -((p:ℚ)*(p:ℚ)^m)+1=1 - (p:ℚ)^(m+1) by rw [pow_succ];ring]
  have hf':EdgePath p (z4 K p idx (si,di,3)) (si,zCode p (2*m+1)) (di,zCode p m):=by
   rw [← heq_n,← heq_v];exact hf
  exact hf'
 ·
  simp only[cpStepRel] at hstep;subst hstep
  have hE:z4 K p idx (si,di,4) =
   frontEdges si (b+5) b 3 (-1) 1++za (b+5) di 1 1 (-1):=by
   simp [z4,frontEdges,za,b,List.range_succ]
  have hf:=z10 (p:=p) (E:=z4 K p idx (si,di,4))
   (src:=si) (dst:=b+5) (bG:=b) (k:=3) (aLast:=-1) (cLast:=1) (a:=m)
   hp7 (Or.inr (Or.inl rfl)) (fun ed he=>by rw [hE];exact List.mem_append_left _ he)
  have hbl:=z0a (p:=p) m 2 (by omega)
  have hd:dvdPow p (m+1+1) (∑ j ∈ Finset.range 1,(p:ℚ)^((j+2)*(m+1))):=
   z0d _ fun j _=>z3 (by nlinarith)
  have hs5:=z07 (E:=z4 K p idx (si,di,4))
   (fun ed he=>by rw [hE];exact List.mem_append_right _ he) h1ne (Nat.succ_pos m) hd
   (by simpa using hbl.1)
  have hfin:mStep p 1 (-1) (dStep p 1 ((dStep p 0)^[m+1 - 1]
   (mStep p 1 (-1) (XCode p m (2*(m+1) - 1)))))=zCode p m:=by
   rw [hbl.2.2]
   simp only[Nat.reduceSub,Finset.range_one,Finset.sum_singleton,Nat.zero_add,
    one_mul,show m+1 - 1=m by omega,mStep,zCode,Int.cast_one,Int.cast_neg,
    one_mul,neg_mul]
   rw [show -((p:ℚ)*(p:ℚ)^m)+1=1 - (p:ℚ)^(m+1) by rw [pow_succ];ring]
  rw [hfin] at hs5
  have hfn:3*(m+1) - 1=3*m+2:=by omega
  have hfv:mStep p (-1) 1 (-(XCode p m ((3 - 1)*(m+1) - 1))) =
   mStep p 1 (-1) (XCode p m (2*(m+1) - 1)):=by rw [z0L];simp
  rw [← hfv] at hs5;rw [← hfn];exact hf.trans hs5
 ·
  rcases hstep with ⟨a,rfl,rfl⟩
  set Q:=a+1;have hQ:1 ≤ Q:=Nat.succ_pos a
  have hE:z4 K p idx (si,di,5) =
   frontEdges si (b+7) b 5 (-1) 1 ++
   za (b+7) (b+8) 1 1 0 ++
   za (b+8) (b+9) 1 1 1 ++
   za (b+9) (b+10) 1 1 0 ++
   [(b+10,b+10,0,1,0),(b+10,b+11,0,1,1)] ++
   za (b+11) (b+12) (-1) 1 (-2) ++
   za (b+12) (b+13) 1 1 0 ++
   za (b+13) di 1 1 0:=by
   simp [z4,frontEdges,za,b,List.range_succ]
  have hf:EdgePath p (z4 K p idx (si,di,5)) (si,zCode p (5*a+4))
   (b+7,mStep p 1 (-1) (XCode p a (4*Q - 1))):=by
   have:=z10 (p:=p) (E:=z4 K p idx (si,di,5))
    (src:=si) (dst:=b+7) (bG:=b) (k:=5) (aLast:=-1) (cLast:=1) (a:=a)
    hp7 (Or.inr (Or.inr rfl)) (fun ed he=>by rw [hE];simp [he])
   dsimp only at this
   have hneg:=z0L (p:=p) (-XCode p a ((5 - 1)*Q - 1))
   rw [neg_neg] at hneg
   rw [hneg] at this
   have h5:5*Q - 1=5*a+4:=by simp [Q];omega
   rw [h5] at this;exact this
  have hbl4:=z0a (p:=p) a 4 (by omega)
  have h7:=z07 (E:=z4 K p idx (si,di,5))
   (u:=b+7) (v:=b+8) (e:=1) (a:=1) (c:=0) (k:=Q)
   (fun ed he=>by rw [hE];simp [he]) h1ne hQ
   (z0d (Finset.range 3) fun j _=>z3 (show Q+1 ≤ (j+2)*Q by nlinarith))
   (by simpa only [Int.cast_one,mul_one,Nat.reduceSub] using hbl4.1)
  rw [show mStep p 1 0 (dStep p 1 ((dStep p 0)^[Q - 1] (mStep p 1 (-1) (XCode p a (4*Q - 1))))) =
   mStep p 1 (-1) (XCode p a (3*Q - 1)) by
   have h2:=z0G (p:=p) a 3 (by omega)
   have h1:dStep p 1 ((dStep p 0)^[Q - 1] (mStep p 1 (-1) (XCode p a (4*Q - 1)))) =
    ∑ j ∈ Finset.range 3,(p:ℚ)^((j+1)*Q - 1):=by
    simpa only [Nat.reduceSub] using hbl4.2.2
   change mStep p 1 0 (dStep p 1 ((dStep p 0)^[Q - 1] (mStep p 1 (-1) (XCode p a (4*Q - 1))))) =
    mStep p 1 (-1) (XCode p a (3*Q - 1))
   rw [show ∀ x,mStep p 1 0 x=x from fun x=>by simp [mStep],h1]
   exact h2.symm] at h7
  have hbl3:=z0a (p:=p) a 3 (by omega)
  have h8:=z07 (E:=z4 K p idx (si,di,5))
   (u:=b+8) (v:=b+9) (e:=1) (a:=1) (c:=1) (k:=Q)
   (fun ed he=>by rw [hE];simp [he]) h1ne hQ
   (z0d (Finset.range 2) fun j _=>z3 (show Q+1 ≤ (j+2)*Q by nlinarith))
   (by simpa only [Int.cast_one,mul_one,Nat.reduceSub] using hbl3.1)
  rw [hbl3.2.1] at h8
  obtain ⟨hSi,hSr,_,hpX,hfin9⟩:=zK (p:=p) a 2 (by omega)
  have h9:=z07 (E:=z4 K p idx (si,di,5))
   (u:=b+9) (v:=b+10) (e:=1) (a:=1) (c:=0) (k:=Q)
   (fun ed he=>by rw [hE];simp [he]) h1ne hQ
   (z0z (zI (z3 (show Q+1 ≤ 3*Q by omega)) hSi (by rw [hSr];exact one_ne_zero)))
   (by rw [hpX];simp [Int.cast_one];ring)
  rw [show mStep p 1 0 (dStep p 1 ((dStep p 0)^[Q - 1] (XCode p a (2*Q - 1)))) =
   -((p:ℚ)^(2*Q - 1)/∑ j ∈ Finset.range 3,(p:ℚ)^(j*Q)) by
   simp only[mStep,Int.cast_one,Int.cast_zero,one_mul,zero_mul,zero_add,div_one];exact hfin9] at h9
  set S2:ℚ:=∑ j ∈ Finset.range 3,(p:ℚ)^(j*Q)
  have hloop10:EdgePath p (z4 K p idx (si,di,5))
   (b+10,-((p:ℚ)^(2*Q - 1)/S2)) (b+10,-((p:ℚ)^Q/S2)):=by
   have hd:∀ t ≤ Q - 1,(dStep p 0)^[t] (-((p:ℚ)^(2*Q - 1)/S2)) =
    -((p:ℚ)^(2*Q - 1 - t)/S2):=by
    intro t ht;induction t with
    | zero=>simp
    | succ t ih =>
     rw [Function.iterate_succ_apply',ih (by omega),
      show 2*Q - 1 - t=(2*Q - 1 - (t+1))+1 by omega]
     exact z04 _
   have:=zR (E:=z4 K p idx (si,di,5)) (s:=b+10)
    (z:=-((p:ℚ)^(2*Q - 1)/S2)) (by rw [hE];simp) (k:=Q - 1) fun j hj=>by
     rw [hd j (by omega)]
     have hl:=zu hSi hSr (2*Q - 1 - j)
     exact ⟨zb hl,z8 (by omega) hl⟩
   rwa [hd (Q - 1) le_rfl,show 2*Q - 1 - (Q - 1)=Q by omega] at this
  have hH_eq:S2 - (p:ℚ)^Q=1+(p:ℚ)^(2*Q):=by
   simp [S2,Finset.sum_range_succ];ring
  have hS2Q:intAt p (S2 - (p:ℚ)^Q) ∧ res p (S2 - (p:ℚ)^Q)=1:=by
   rw [hH_eq];exact ⟨zL zn (zF (z2 p) _),by
    rw [z0g zn (zF (z2 p) _),res_one,
     zi (by omega) (zv _),add_zero]⟩
  have hj10:=EdgePath.single (E:=z4 K p idx (si,di,5))
   (ed:=(b+10,b+11,0,1,1)) (by rw [hE];simp)
   ⟨zb (zu hSi hSr Q),
    by simpa using z8 hQ (zu hSi hSr Q),
    (z0q hSi hSr hQ hS2Q).symm⟩
  have hce:=z0T (p:=p) (H:=(p:ℚ)^(2*Q)) hQ (z3 (by omega))
  have h11:=z07 (E:=z4 K p idx (si,di,5))
   (u:=b+11) (v:=b+12) (e:=-1) (a:=1) (c:=-2) (k:=Q)
   (fun ed he=>by rw [hE];simp [he]) hm1ne hQ hce.2.2.2.1 (by rw [hce.2.2.1];push_cast;ring)
  rw [show mStep p 1 (-2) _=zCode p (2*Q - 1) by
   rw [hce.2.2.2.2];simp only[zCode]
   have hpow:(p:ℚ)^(2*Q)=(p:ℚ)*(p:ℚ)^(2*Q - 1):=by
    rw [← pow_succ',show 2*Q - 1+1=2*Q by omega]
   rw [show 2*Q - 1+1=2*Q by omega,hpow];field_simp [hp0]] at h11
  have h12:=z0n (p:=p) (E:=z4 K p idx (si,di,5)) (u:=b+12) (v:=b+13) (2*Q - 1)
   (fun ed he=>by rw [hE];simp [he])
  have h13:=z0n (p:=p) (E:=z4 K p idx (si,di,5)) (u:=b+13) (v:=di) (2*Q - 1)
   (fun ed he=>by rw [hE];simp [he])
  rw [show 2*Q - 1=2*a+1 by simp [Q];omega] at h11 h12 h13
  rw [hH_eq] at hj10
  exact hf.trans (h7.trans (h8.trans (h9.trans (hloop10.trans (hj10.trans (h11.trans (h12.trans h13)))))))
 ·
  rcases hstep with ⟨a,rfl,rfl⟩
  set Q:=a+1;have hQ:1 ≤ Q:=Nat.succ_pos a
  have hE:z4 K p idx (si,di,6) =
   frontEdges si (b+7) b 5 (-1) 1 ++
   za (b+7) (b+8) 1 1 1 ++
   za (b+8) (b+9) 1 1 0 ++
   [(b+9,b+9,0,1,0),(b+9,b+10,0,1,1)] ++
   [(b+10,b+10,0,1,0),(b+10,b+11,0,1,1)] ++
   za (b+11) (b+12) (-1) 1 (-2) ++
   za (b+12) (b+13) 1 1 0 ++
   za (b+13) (b+14) 1 1 0 ++
   za (b+14) di 1 1 0:=by
   simp [z4,frontEdges,za,b,List.range_succ]
  have hf:EdgePath p (z4 K p idx (si,di,6)) (si,zCode p (5*a+4))
   (b+7,mStep p 1 (-1) (XCode p a (4*Q - 1))):=by
   have:=z10 (p:=p) (E:=z4 K p idx (si,di,6))
    (src:=si) (dst:=b+7) (bG:=b) (k:=5) (aLast:=-1) (cLast:=1) (a:=a)
    hp7 (Or.inr (Or.inr rfl)) (fun ed he=>by rw [hE];simp [he])
   dsimp only at this
   have hneg:=z0L (p:=p) (-XCode p a ((5 - 1)*Q - 1))
   rw [neg_neg] at hneg
   rw [hneg] at this
   have h5:5*Q - 1=5*a+4:=by simp [Q];omega
   rw [h5] at this;exact this
  have hbl4:=z0a (p:=p) a 4 (by omega)
  have h7:=z07 (E:=z4 K p idx (si,di,6))
   (u:=b+7) (v:=b+8) (e:=1) (a:=1) (c:=1) (k:=Q)
   (fun ed he=>by rw [hE];simp [he]) h1ne hQ
   (z0d (Finset.range 3) fun j _=>z3 (show Q+1 ≤ (j+2)*Q by nlinarith))
   (by simpa only [Int.cast_one,mul_one,Nat.reduceSub] using hbl4.1)
  rw [hbl4.2.1] at h7
  obtain ⟨hSi,hSr,_,hpX,hfin8⟩:=zK (p:=p) a 3 (by omega)
  have h8:=z07 (E:=z4 K p idx (si,di,6))
   (u:=b+8) (v:=b+9) (e:=1) (a:=1) (c:=0) (k:=Q)
   (fun ed he=>by rw [hE];simp [he]) h1ne hQ
   (z0z (zI (z3 (show Q+1 ≤ 4*Q by omega)) hSi (by rw [hSr];exact one_ne_zero)))
   (by rw [hpX];simp [Int.cast_one];ring)
  rw [show mStep p 1 0 (dStep p 1 ((dStep p 0)^[Q - 1] (XCode p a (3*Q - 1)))) =
   -((p:ℚ)^(3*Q - 1)/∑ j ∈ Finset.range 4,(p:ℚ)^(j*Q)) by
   simp only[mStep,Int.cast_one,Int.cast_zero,one_mul,zero_mul,zero_add,div_one];exact hfin8] at h8
  set S3:ℚ:=∑ j ∈ Finset.range 4,(p:ℚ)^(j*Q)
  have hloop9:EdgePath p (z4 K p idx (si,di,6))
   (b+9,-((p:ℚ)^(3*Q - 1)/S3)) (b+9,-((p:ℚ)^(2*Q)/S3)):=by
   have hd:∀ t ≤ Q - 1,(dStep p 0)^[t] (-((p:ℚ)^(3*Q - 1)/S3)) =
    -((p:ℚ)^(3*Q - 1 - t)/S3):=by
    intro t ht;induction t with
    | zero=>simp
    | succ t ih =>
     rw [Function.iterate_succ_apply',ih (by omega),
      show 3*Q - 1 - t=(3*Q - 1 - (t+1))+1 by omega]
     exact z04 _
   have:=zR (E:=z4 K p idx (si,di,6)) (s:=b+9)
    (z:=-((p:ℚ)^(3*Q - 1)/S3)) (by rw [hE];simp) (k:=Q - 1) fun j hj=>by
     rw [hd j (by omega)]
     have hl:=zu hSi hSr (3*Q - 1 - j)
     exact ⟨zb hl,z8 (by omega) hl⟩
   rwa [hd (Q - 1) le_rfl,show 3*Q - 1 - (Q - 1)=2*Q by omega] at this
  have hS3_1:intAt p (S3 - (p:ℚ)^(2*Q)) ∧ res p (S3 - (p:ℚ)^(2*Q))=1:=
   ⟨z03 hSi (zF (z2 p) _),by
    rw [z0D hSi (zF (z2 p) _),hSr,
     zi (by omega) (zv _),sub_zero]⟩
  have hj9:=EdgePath.single (E:=z4 K p idx (si,di,6))
   (ed:=(b+9,b+10,0,1,1)) (by rw [hE];simp)
   ⟨zb (zu hSi hSr (2*Q)),
    by simpa using z8 (by omega) (zu hSi hSr (2*Q)),
    (z0q hSi hSr (by omega) hS3_1).symm⟩
  have hloop10:EdgePath p (z4 K p idx (si,di,6))
   (b+10,-((p:ℚ)^(2*Q - 1)/(S3 - (p:ℚ)^(2*Q))))
   (b+10,-((p:ℚ)^Q/(S3 - (p:ℚ)^(2*Q)))):=by
   have hd:∀ t ≤ Q - 1,(dStep p 0)^[t] (-((p:ℚ)^(2*Q - 1)/(S3 - (p:ℚ)^(2*Q)))) =
    -((p:ℚ)^(2*Q - 1 - t)/(S3 - (p:ℚ)^(2*Q))):=by
    intro t ht;induction t with
    | zero=>simp
    | succ t ih =>
     rw [Function.iterate_succ_apply',ih (by omega),
      show 2*Q - 1 - t=(2*Q - 1 - (t+1))+1 by omega]
     exact z04 _
   have:=zR (E:=z4 K p idx (si,di,6)) (s:=b+10)
    (z:=-((p:ℚ)^(2*Q - 1)/(S3 - (p:ℚ)^(2*Q)))) (by rw [hE];simp) (k:=Q - 1) fun j hj=>by
     rw [hd j (by omega)]
     have hl:=zu hS3_1.1 hS3_1.2 (2*Q - 1 - j)
     exact ⟨zb hl,z8 (by omega) hl⟩
   rwa [hd (Q - 1) le_rfl,show 2*Q - 1 - (Q - 1)=Q by omega] at this
  have hH_eq:S3 - (p:ℚ)^(2*Q) - (p:ℚ)^Q=1+(p:ℚ)^(3*Q):=by
   simp [S3,Finset.sum_range_succ];ring
  have hS3_2:intAt p (S3 - (p:ℚ)^(2*Q) - (p:ℚ)^Q) ∧
   res p (S3 - (p:ℚ)^(2*Q) - (p:ℚ)^Q)=1:=by
   rw [hH_eq];exact ⟨zL zn (zF (z2 p) _),by
    rw [z0g zn (zF (z2 p) _),res_one,
     zi (by omega) (zv _),add_zero]⟩
  have hj10:=EdgePath.single (E:=z4 K p idx (si,di,6))
   (ed:=(b+10,b+11,0,1,1)) (by rw [hE];simp)
   ⟨zb (zu hS3_1.1 hS3_1.2 Q),
    by simpa using z8 hQ (zu hS3_1.1 hS3_1.2 Q),
    (z0q hS3_1.1 hS3_1.2 hQ hS3_2).symm⟩
  have hce:=z0T (p:=p) (H:=(p:ℚ)^(3*Q)) hQ (z3 (by omega))
  have h11:=z07 (E:=z4 K p idx (si,di,6))
   (u:=b+11) (v:=b+12) (e:=-1) (a:=1) (c:=-2) (k:=Q)
   (fun ed he=>by rw [hE];simp [he]) hm1ne hQ hce.2.2.2.1 (by rw [hce.2.2.1];push_cast;ring)
  rw [show mStep p 1 (-2) _=zCode p (3*Q - 1) by
   rw [hce.2.2.2.2];simp only[zCode]
   have hpow:(p:ℚ)^(3*Q)=(p:ℚ)*(p:ℚ)^(3*Q - 1):=by
    rw [← pow_succ',show 3*Q - 1+1=3*Q by omega]
   rw [show 3*Q - 1+1=3*Q by omega,hpow];field_simp [hp0]] at h11
  have h12:=z0n (p:=p) (E:=z4 K p idx (si,di,6)) (u:=b+12) (v:=b+13) (3*Q - 1)
   (fun ed he=>by rw [hE];simp [he])
  have h13:=z0n (p:=p) (E:=z4 K p idx (si,di,6)) (u:=b+13) (v:=b+14) (3*Q - 1)
   (fun ed he=>by rw [hE];simp [he])
  have h14:=z0n (p:=p) (E:=z4 K p idx (si,di,6)) (u:=b+14) (v:=di) (3*Q - 1)
   (fun ed he=>by rw [hE];simp [he])
  rw [show 3*Q - 1=3*a+2 by simp [Q];omega] at h11 h12 h13 h14
  rw [hH_eq] at hj10
  exact hf.trans (h7.trans (h8.trans (hloop9.trans (hj9.trans (hloop10.trans (hj10.trans
   (h11.trans (h12.trans (h13.trans h14)))))))))
def startMat (p qh:ℕ):ℤ × ℤ × ℤ × ℤ:=
 let c0:ℤ:=1+(1 - (p:ℤ))*shiftOf qh
 let c1:ℤ:=1 - (p:ℤ)
 let r0:ℤ:=1 - (p:ℤ)*(p:ℤ)
 let r1:ℤ:=-((p:ℤ)+(1 - (p:ℤ)*(p:ℤ))*shiftOf 0)
 (c0*r0,c0*r1,c1*r0,c1*r1)
lemma z1O {E:List Edge} (hprop:∀ ed ∈ E,ed.2.2.2.1=1 ∨ ed.2.2.2.1 = -1)
 {x y:ℕ × ℚ} (h:EdgePath p E x y) :
 ∃ w:List (Fin E.length),
  act (w.map fun i=>toMat (edgeMat p (E.get i))).prod (.pt (x.2+shiftOf x.1)) =
   .pt (y.2+shiftOf y.1):=by
 induction h with
 | refl x =>
  exact ⟨[],by simp [act]⟩
 | @step ed u' v' tgt hed hst _ ih =>
  obtain ⟨w,hw⟩:=ih
  obtain ⟨idx,hidx⟩:∃ idx:Fin E.length,E.get idx=ed:=by
   rw [List.mem_iff_get] at hed;exact hed
  refine ⟨w++[idx],?_⟩
  have ha:=hprop ed hed
  have hdet:(toMat (edgeMat p ed)).det ≠ 0:=z06 _ _ _ ha _
  have hdet_w:(w.map fun i=>toMat (edgeMat p (E.get i))).prod.det ≠ 0:=by
   clear hw;induction w with
   | nil=>simp
   | cons a as iha =>
    simp only[List.map_cons,List.prod_cons,Matrix.det_mul]
    exact mul_ne_zero (z06 _ _ _ (hprop _ (List.get_mem _ _)) _) iha
  simp only[List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,hidx]
  rw [z1T _ _ hdet]
  have hstep_act:act (toMat (edgeMat p ed)) (.pt (u'+shiftOf ed.1)) =
   .pt (v'+shiftOf ed.2.1):=by
   rcases hst with ⟨hui,hur,hv⟩
   have hi:intAt p (u'+shiftOf ed.1):=zL hui (zf _)
   have hsub:u'+shiftOf ed.1 - shiftOf ed.1=u':=by ring
   rw [edgeMat,z22 _ _ _ ha _ hi (by rw [hsub];exact hur),hsub,hv]
  rw [hstep_act,hw]
theorem z1w {K qh:ℕ} {prog:List zD}
 (hprog:∀ ins ∈ prog,ins.1 < K ∧ ins.2.1 < K) (hqh:qh < K)
 (hp7:7 ≤ p) (hpN:6*(K+16*prog.length)+6 < p) :
 Mortal (startMat p qh :: (allEdges K p prog).map (edgeMat p)) ↔
  CPReach prog (qh,0) (0,1):=by
 set E:=allEdges K p prog
 set G:=E.map (edgeMat p)
 set N:=K+16*prog.length
 have hG_len:G.length=E.length:=by simp [G]
 have hp_pos:(0:ℤ) < p:=by omega
 let c:Fin 2 → ℤ:=![1+(1 - (p:ℤ))*shiftOf qh,1 - (p:ℤ)]
 let r:Fin 2 → ℤ:=![1 - (p:ℤ)*(p:ℤ),-((p:ℤ)+(1 - (p:ℤ)*(p:ℤ))*shiftOf 0)]
 have hc_ne:c 1 ≠ 0:=by simp [c];omega
 have hr_ne:r 0 ≠ 0:=by simp [r];nlinarith
 have hS_eq:startMat p qh=(c 0*r 0,c 0*r 1,c 1*r 0,c 1*r 1):=by
  simp [startMat,c,r]
 have hE_prop:∀ ed ∈ E,ed.2.2.2.1=1 ∨ ed.2.2.2.1 = -1:=by
  intro ed hed;obtain ⟨i,hi,hmem⟩:=mem_allEdges_iff.mp hed
  have hp':=hprog prog[i] (List.getElem_mem hi)
  exact (z0y hp'.1 hp'.2 hmem).2.2.2
 have hE_src_lt:∀ ed ∈ E,ed.1 < N:=by
  intro ed hed;obtain ⟨i,hi,hmem⟩:=mem_allEdges_iff.mp hed
  have hp':=hprog prog[i] (List.getElem_mem hi)
  rcases (z0y hp'.1 hp'.2 hmem).1 with h1 | ⟨_,h2⟩
  · rw [h1];exact Nat.lt_of_lt_of_le hp'.1 (Nat.le_add_right _ _)
  · simp only[z5] at h2;omega
 have hE_dst_lt:∀ ed ∈ E,ed.2.1 < N:=by
  intro ed hed;obtain ⟨i,hi,hmem⟩:=mem_allEdges_iff.mp hed
  have hp':=hprog prog[i] (List.getElem_mem hi)
  rcases (z0y hp'.1 hp'.2 hmem).2.1 with h1 | ⟨_,h2⟩
  · rw [h1];exact Nat.lt_of_lt_of_le hp'.2 (Nat.le_add_right _ _)
  · simp only[z5] at h2;omega
 have hdot_iff:∀ (W:Matrix (Fin 2) (Fin 2) ℤ),W.det ≠ 0 →
  ((∑ i:Fin 2,r i*(∑ j:Fin 2,W i j*c j))=0 ↔
   act W (.pt (zCode p 0+shiftOf qh))=.pt (zCode p 1+shiftOf 0)):=by
  intro W hW
  have hd1:1 - (p:ℚ) ≠ 0:=by
   have hlt:(1:ℚ) < (p:ℚ):=by exact_mod_cast hp.out.one_lt
   linarith
  have hd2:1 - (p:ℚ)^2 ≠ 0:=by
   have hlt:(1:ℚ) < (p:ℚ)^2:=one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by omega)
   linarith
  have hc_eq:(c 0:ℚ)=(zCode p 0+shiftOf qh)*(c 1:ℚ):=by
   simp only[c,zCode,pow_zero,Matrix.cons_val_zero,Matrix.cons_val_one]
   push_cast;field_simp [hd1]
  have hc1_q:(c 1:ℚ) ≠ 0:=by exact_mod_cast hc_ne
  have hnum_eq:(W 0 0:ℚ)*(zCode p 0+shiftOf qh)+W 0 1 =
   ((W 0 0*c 0+W 0 1*c 1:ℤ):ℚ)/(c 1:ℚ):=by
   push_cast;rw [hc_eq];field_simp [hc1_q]
  have hden_eq:(W 1 0:ℚ)*(zCode p 0+shiftOf qh)+W 1 1 =
   ((W 1 0*c 0+W 1 1*c 1:ℤ):ℚ)/(c 1:ℚ):=by
   push_cast;rw [hc_eq];field_simp [hc1_q]
  have hsum_eq:(∑ i:Fin 2,r i*(∑ j:Fin 2,W i j*c j)) =
   r 0*(W 0 0*c 0+W 0 1*c 1)+r 1*(W 1 0*c 0+W 1 1*c 1):=by
   simp [Fin.sum_univ_two]
  set X:ℤ:=W 0 0*c 0+W 0 1*c 1
  set Y:ℤ:=W 1 0*c 0+W 1 1*c 1
  have hXY_ne:¬ (X=0 ∧ Y=0):=by
   rintro ⟨hX,hY⟩
   have hWc:W.mulVec c=0:=by
    ext i;fin_cases i
    · simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two,X] using hX
    · simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Y] using hY
   have hadj:(W.adjugate*W).mulVec c=W.adjugate.mulVec (W.mulVec c):=
    (Matrix.mulVec_mulVec c W.adjugate W).symm
   rw [Matrix.adjugate_mul,hWc,Matrix.mulVec_zero,Matrix.smul_mulVec,Matrix.one_mulVec] at hadj
   have hc1_0:W.det*c 1=0:=by
    have:=congr_fun hadj.symm 1;simpa using this
   exact (mul_ne_zero hW hc_ne) hc1_0
  have hact_eq:act W (.pt (zCode p 0+shiftOf qh)) =
   if Y=0 then .inf else .pt ((X:ℚ)/(Y:ℚ)):=by
   simp only[act,hnum_eq,hden_eq]
   by_cases hY:Y=0
   · simp [hY]
   · have hYq:(Y:ℚ) ≠ 0:=by exact_mod_cast hY
     simp [hY,div_ne_zero hYq hc1_q,div_div_div_cancel_right₀ hc1_q]
  have hz1_eq:zCode p 1+shiftOf 0=(-(r 1:ℚ))/(r 0:ℚ):=by
   simp only[r,zCode,pow_one,Matrix.cons_val_zero,Matrix.cons_val_one]
   push_cast;field_simp [hd2]
  rw [hsum_eq,hact_eq]
  by_cases hY:Y=0
  · simp only[hY,mul_zero,add_zero,↓reduceIte]
    have hX:X ≠ 0:=fun h=>hXY_ne ⟨h,hY⟩
    simp [mul_ne_zero hr_ne hX]
  · simp only[hY,↓reduceIte,P1.pt.injEq,hz1_eq]
    have hYq:(Y:ℚ) ≠ 0:=by exact_mod_cast hY
    have hr0q:(r 0:ℚ) ≠ 0:=by exact_mod_cast hr_ne
    rw [div_eq_div_iff hYq hr0q]
    constructor
    · intro h;have hq:((r 0*X+r 1*Y:ℤ):ℚ)=0:=by exact_mod_cast h
      push_cast at hq;linarith
    · intro h;have hq:((r 0*X+r 1*Y:ℤ):ℚ)=0:=by push_cast;linarith
      exact_mod_cast hq
 unfold Mortal
 rw [hS_eq]
 rw [show (∃ w:List (Fin ((c 0*r 0,c 0*r 1,c 1*r 0,c 1*r 1) :: G).length),w ≠ [] ∧
  (w.map fun i=>toMat (((c 0*r 0,c 0*r 1,c 1*r 0,c 1*r 1) :: G).get i)).prod=0) ↔
  (∃ w:List (Fin (G.length+1)),w ≠ [] ∧
  (w.map fun i=>toMat (((c 0*r 0,c 0*r 1,c 1*r 0,c 1*r 1) :: G).get i)).prod=0) from Iff.rfl]
 rw [z1M c r (fun h=>hc_ne (congr_fun h 1)) (fun h=>hr_ne (congr_fun h 0)) G]
 constructor
 ·
  rintro ⟨w,hval⟩
  have hdet_prod:∀ l:List (Fin G.length),
   (l.map fun k=>toMat (G.get k)).prod.det ≠ 0:=fun l=>by
   induction l with
   | nil=>simp
   | cons a as ih =>
    simp only[List.map_cons,List.prod_cons,Matrix.det_mul]
    have ha:=hE_prop (E.get (a.cast hG_len)) (List.get_mem _ _)
    have hGget:G.get a=edgeMat p (E.get (a.cast hG_len)):=by
     simp [G,List.get_eq_getElem]
    rw [hGget]
    exact mul_ne_zero (z06 _ _ _ ha _) ih
  have hact:=(hdot_iff _ (hdet_prod w)).mp hval
  have hwalk:∀ (l:List (Fin E.length)) (s:ℕ) (n:ℕ),
   s < K →
   act (l.reverse.map fun i=>toMat (edgeMat p (E.get i))).prod (.pt (zCode p n+shiftOf s)) =
    .pt (zCode p 1+shiftOf 0) →
   CPReach prog (s,n) (0,1):=by
   intro l
   induction hlen:l.length using Nat.strong_induction_on generalizing l with
   | h len ih =>
    intro s n hs hact
    cases l with
    | nil =>
     simp only[List.reverse_nil,List.map_nil,List.prod_nil,z39,P1.pt.injEq] at hact
     have heq:=z0J (s1:=s) (s2:=0) (d1:=if n=0 then 1 else 0) (d2:=0)
      (u1:=zCode p n) hpN (Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _))
      (show 0 < N by dsimp only[N];omega) (by split_ifs <;> simp [inDelta])
      (by simp [inDelta]) (z0k n)
      (by rw [z05];split_ifs <;> simp)
      (by have:=congr_arg (res p) (show zCode p n+shiftOf s - shiftOf 0=zCode p 1 by linarith)
          simpa [z05] using this)
     have hz_eq:zCode p n=zCode p 1:=by
      have:=heq.1;subst this;linarith
     have hn1:n=1:=z3D hz_eq
     have hs0:s=0:=heq.1
     subst hs0 hn1;exact CPReach.refl _
    | cons a rest =>
     set ed:=E.get a
     have hed:ed ∈ E:=List.get_mem E a
     obtain ⟨idx,hidx_lt,hmod⟩:=mem_allEdges_iff.mp hed
     have hp_idx:=hprog prog[idx] (List.getElem_mem hidx_lt)
     have hprops:=z0y hp_idx.1 hp_idx.2 hmod
     have hact':act (rest.reverse.map fun i=>toMat (edgeMat p (E.get i))).prod
      (act (toMat (edgeMat p ed)) (.pt (zCode p n+shiftOf s))) =
      .pt (zCode p 1+shiftOf 0):=by
      have hdet_a:(toMat (edgeMat p ed)).det ≠ 0:=z06 _ _ _ hprops.2.2.2 _
      rw [List.reverse_cons,List.map_append,List.prod_append,List.map_singleton,
       List.prod_singleton,z1T _ _ hdet_a] at hact
      exact hact
     have hstay_V:∀ (l':List (Fin E.length)) (x:P1),
      act (l'.map fun i=>toMat (edgeMat p (E.get i))).prod x =
       .pt (zCode p 1+shiftOf 0) → isV p x:=by
      intro l' x hx
      have hpres:∀ (ll:List (Fin E.length)) (y:P1),isE p y →
       isE p (act (ll.map fun i=>toMat (edgeMat p (E.get i))).prod y):=by
       intro ll;induction ll with
       | nil=>intro y hy;simpa [z39] using hy
       | cons c' cs ihc =>
        intro y hy
        have hc':=hE_prop (E.get c') (List.get_mem _ _)
        have hdet_cs:(cs.map fun i=>toMat (edgeMat p (E.get i))).prod.det ≠ 0:=by
         clear ihc;induction cs with
         | nil=>simp
         | cons d ds ihd =>
          simp only[List.map_cons,List.prod_cons,Matrix.det_mul]
          exact mul_ne_zero (z06 _ _ _ (hE_prop _ (List.get_mem _ _)) _) ihd
        simp only[List.map_cons,List.prod_cons]
        rw [z1T _ _ hdet_cs]
        exact z0X _ _ _ hc' _ (ihc y hy)
      by_contra hE
      have hbad:=hpres l' x hE
      rw [hx] at hbad
      exact hbad (zL (z0k 1) (zf _))
     have hguard:=z1b (p:=p) (shiftOf ed.1) (shiftOf ed.2.1)
      ed.2.2.1 hprops.2.2.2 ed.2.2.2.2 (hstay_V rest.reverse _ hact')
     obtain ⟨z_in,hz_eq,hz_i,hz_res,hact_step⟩:=hguard
     have hz_val:z_in=zCode p n+shiftOf s:=P1.pt.inj hz_eq |>.symm
     subst hz_val
     have hs_eq:ed.1=s:=by
      have hsu:=z0J (s1:=s) (s2:=ed.1)
       (d1:=if n=0 then 1 else 0) (d2:=ed.2.2.1) (u1:=zCode p n)
       hpN (Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _)) (hE_src_lt ed hed)
       (by split_ifs <;> simp [inDelta]) hprops.2.2.1 (z0k n)
       (by rw [z05];split_ifs <;> simp)
       (by simpa [sub_eq_add_neg,add_assoc] using hz_res)
      exact hsu.1.symm
     have hstep0:edgeLocalStep p ed (zCode p n)
      (mStep p ed.2.2.2.1 ed.2.2.2.2 (dStep p ed.2.2.1 (zCode p n))):=
      ⟨z0k n,by simpa [hs_eq] using hz_res,rfl⟩
     obtain ⟨hinv_res,hinv_tr⟩:=z3y (p:=p) (K:=K) (idx:=idx) hp7 hp_idx.1 hp_idx.2 n
     have hsrc_eq:ed.1=prog[idx].1:=by
      rcases hprops.1 with h1 | ⟨hlo,_⟩
      · exact h1
      · simp only[z5] at hlo;omega
     have hmod_step0:=hinv_tr ed hmod s (zCode p n) _ (Or.inl ⟨hs_eq.symm.trans hsrc_eq,rfl⟩)
      hs_eq hstep0
     have hrun_mod:∀ (l':List (Fin E.length)) (st:ℕ) (u:ℚ),
      modInv K p idx prog[idx] n st u →
      act (l'.reverse.map fun i=>toMat (edgeMat p (E.get i))).prod (.pt (u+shiftOf st)) =
       .pt (zCode p 1+shiftOf 0) →
      ∃ (rem:List (Fin E.length)) (m:ℕ),
       rem.length < l'.length ∧ cpStepRel prog[idx].2.2 n m ∧
       act (rem.reverse.map fun i=>toMat (edgeMat p (E.get i))).prod
        (.pt (zCode p m+shiftOf prog[idx].2.1))=.pt (zCode p 1+shiftOf 0):=by
      intro l'
      induction l' with
      | nil =>
       intro st u hinv hax
       simp only[List.reverse_nil,List.map_nil,List.prod_nil,z39,P1.pt.injEq] at hax
       have hpst:=z26 hinv
       obtain ⟨hiu,d,hd,hru⟩:=hinv_res st u hinv
       have hsu:=z0J (s1:=st) (s2:=0) (d1:=d) (d2:=0) (u1:=u)
        hpN (by dsimp only[N];simp [isPriv,z5] at hpst;omega)
        (by dsimp only[N];omega) hd (by simp [inDelta]) hiu hru
        (by have:=congr_arg (res p) (show u+shiftOf st - shiftOf 0=zCode p 1 by linarith)
            simpa [z05] using this)
       simp [isPriv,z5] at hpst;omega
      | cons b bs ihb =>
       intro st u hinv hax
       set ed':=E.get b
       have hed':ed' ∈ E:=List.get_mem E b
       have hpst:=z26 hinv
       have hprop':=hE_prop ed' hed'
       have hdet_b:(toMat (edgeMat p ed')).det ≠ 0:=z06 _ _ _ hprop' _
       have hax':act (bs.reverse.map fun i=>toMat (edgeMat p (E.get i))).prod
        (act (toMat (edgeMat p ed')) (.pt (u+shiftOf st))) =
        .pt (zCode p 1+shiftOf 0):=by
        rw [List.reverse_cons,List.map_append,List.prod_append,List.map_singleton,
         List.prod_singleton,z1T _ _ hdet_b] at hax
        exact hax
       have hg':=z1b (p:=p) (shiftOf ed'.1) (shiftOf ed'.2.1)
        ed'.2.2.1 hprop' ed'.2.2.2.2 (hstay_V bs.reverse _ hax')
       obtain ⟨z',hz'eq,_,hz'r,hact'step⟩:=hg'
       have hz'v:z'=u+shiftOf st:=P1.pt.inj hz'eq |>.symm;subst hz'v
       obtain ⟨hiu,d,hd,hru⟩:=hinv_res st u hinv
       obtain ⟨idx',hidx'_lt,hmod'⟩:=mem_allEdges_iff.mp hed'
       have hp_idx':=hprog prog[idx'] (List.getElem_mem hidx'_lt)
       have hprops':=z0y hp_idx'.1 hp_idx'.2 hmod'
       have hsu:=z0J (s1:=st) (s2:=ed'.1) (d1:=d) (d2:=ed'.2.2.1) (u1:=u)
        hpN (by dsimp only[N];simp [isPriv,z5] at hpst;omega)
        (hE_src_lt ed' hed') hd hprops'.2.2.1 hiu hru
        (by simpa [sub_eq_add_neg,add_assoc] using hz'r)
       have hst_eq:ed'.1=st:=hsu.1.symm
       have hidx_eq:idx'=idx:=by
        rcases hprops'.1 with h1 | ⟨hlo,hhi⟩
        · simp [isPriv,z5] at hpst;omega
        · simp [isPriv,z5] at hpst hlo hhi;omega
       subst hidx_eq
       have hstep':edgeLocalStep p ed' u (mStep p ed'.2.2.2.1 ed'.2.2.2.2 (dStep p ed'.2.2.1 u)):=
        ⟨hiu,by simpa [hst_eq] using hz'r,rfl⟩
       rw [edgeMat,hact'step,show u+shiftOf st - shiftOf ed'.1=u by rw [hst_eq];ring] at hax'
       rcases hinv_tr ed' hmod' st u _ (Or.inr hinv) hst_eq hstep' with ⟨hd',m,hm_rel,hv_eq⟩ | hinv'
       · exact ⟨bs,m,Nat.lt_succ_self _,hm_rel,by simpa [hv_eq,hd'] using hax'⟩
       · obtain ⟨rem,m,hlt,hm_rel,hrem⟩:=ihb _ _ hinv' hax'
         exact ⟨rem,m,Nat.lt_trans hlt (Nat.lt_succ_self _),hm_rel,hrem⟩
     rw [edgeMat,hact_step,show zCode p n+shiftOf s - shiftOf ed.1=zCode p n by rw [hs_eq];ring] at hact'
     rcases hmod_step0 with ⟨hd',m,hm_rel,hv_eq⟩ | hinv0
     · have hih:=ih rest.length (by simp [← hlen]) rest rfl prog[idx].2.1 m hp_idx.2
        (by simpa [hv_eq,hd'] using hact')
       have hs_src:s=prog[idx].1:=hs_eq.symm.trans hsrc_eq
       subst hs_src
       exact CPReach.step (List.getElem_mem hidx_lt) hm_rel hih
     · obtain ⟨rem,m,hlt,hm_rel,hrem⟩:=hrun_mod rest _ _ hinv0 hact'
       have hih:=ih rem.length (by simp [← hlen];omega) rem rfl prog[idx].2.1 m hp_idx.2 hrem
       have hs_src:s=prog[idx].1:=hs_eq.symm.trans hsrc_eq
       subst hs_src
       exact CPReach.step (List.getElem_mem hidx_lt) hm_rel hih
  let wE:List (Fin E.length):=w.map (fun i=>i.cast hG_len)
  have hact_rev:act (wE.reverse.reverse.map fun i=>toMat (edgeMat p (E.get i))).prod
   (.pt (zCode p 0+shiftOf qh))=.pt (zCode p 1+shiftOf 0):=by
   simpa [wE,G,List.map_map,Function.comp_def,List.get_eq_getElem] using hact
  exact hwalk wE.reverse qh 0 hqh hact_rev
 ·
  intro hreach
  have hpath:∀ {x y:ℕ × ℕ},CPReach prog x y →
   EdgePath p E (x.1,zCode p x.2) (y.1,zCode p y.2):=by
   intro x y hr
   induction hr with
   | refl _=>exact EdgePath.refl _
   | @step q r k n m tgt hmem hst _ ih =>
    obtain ⟨idx,hidx,hget⟩:=List.getElem_of_mem hmem
    have hp':=hprog prog[idx] (List.getElem_mem hidx)
    have hm:=z2X (p:=p) (K:=K) (idx:=idx) hp7 hp'.1 hp'.2 (by simpa [hget] using hst)
    have hsub:∀ ed ∈ z4 K p idx prog[idx],ed ∈ E:=
     fun ed he=>mem_allEdges_iff.mpr ⟨idx,hidx,he⟩
    have hm':=hm.mono hsub
    have hm'':=hm';rw [hget] at hm'';exact hm''.trans ih
  obtain ⟨wE,hwE⟩:=z1O hE_prop (hpath hreach)
  let wG:List (Fin G.length):=wE.map (fun i=>i.cast hG_len.symm)
  refine ⟨wG,(hdot_iff _ ?_).mpr ?_⟩
  · induction wG with
    | nil=>simp
    | cons a as ih =>
     simp only[List.map_cons,List.prod_cons,Matrix.det_mul]
     have ha:=hE_prop (E.get (a.cast hG_len)) (List.get_mem _ _)
     have hGget:G.get a=edgeMat p (E.get (a.cast hG_len)):=by
      simp [G,List.get_eq_getElem]
     rw [hGget]
     exact mul_ne_zero (z06 _ _ _ ha _) ih
  · simpa [wG,G,List.map_map,Function.comp_def,List.get_eq_getElem] using hwE
end FinalModules
section RMReduction
abbrev z6:=(ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)
def rmShiftPC (k:ℕ):z6 → z6
 | .inl (r,q)=>.inl (r,q+k)
 | .inr (r,qz,qp)=>.inr (r,qz+k,qp+k)
def rmShiftReg (d:ℕ):z6 → z6
 | .inl (r,q)=>.inl (r+d,q)
 | .inr (r,qz,qp)=>.inr (r+d,qz,qp)
def rmSeq (p1 p2:List z6):List z6:=
 p1++p2.map (rmShiftPC p1.length)
@[simp] lemma rmSeq_length (p1 p2:List z6):(rmSeq p1 p2).length=p1.length+p2.length:=by
 simp [rmSeq]
def rmMaxReg (p:List z6):ℕ:=
 p.foldl (fun m i=>max m (match i with | .inl (r,_)=>r+1 | .inr (r,_,_)=>r+1)) 2
def rmWellFormed (rm:List z6):Prop:=
 ∀ ins ∈ rm,match ins with
  | .inl (_,q)=>q ≤ rm.length
  | .inr (_,qz,qp)=>qz ≤ rm.length ∧ qp ≤ rm.length
def rmStep (prog:List z6) (s t:ℕ × (ℕ → ℕ)):Prop:=
 match prog[s.1]? with
 | some (.inl (r,q))=>t=(q,update s.2 r (s.2 r+1))
 | some (.inr (r,qz,qp)) =>
  if s.2 r=0 then t=(qz,s.2)
  else t=(qp,update s.2 r (s.2 r - 1))
 | none=>False
def ze (prog:List z6):ℕ × (ℕ → ℕ) → ℕ × (ℕ → ℕ) → Prop:=
 ReflTransGen (rmStep prog)
lemma z0C {prog:List z6} {s t:ℕ × (ℕ → ℕ)} (h:rmStep prog s t) :
 s.1 < prog.length:=by
 by_contra hge;simp [rmStep,List.getElem?_eq_none (by omega:prog.length ≤ s.1)] at h
lemma z0w {prog:List z6} {s t1 t2:ℕ × (ℕ → ℕ)}
 (h1:rmStep prog s t1) (h2:rmStep prog s t2):t1=t2:=by
 simp only[rmStep] at h1 h2
 cases hp:prog[s.1]? with
 | none=>simp [hp] at h1
 | some ins =>
  simp [hp] at h1 h2
  cases ins with
  | inl _=>exact h1.trans h2.symm
  | inr p=>by_cases hr:s.2 p.1=0 <;> simp [hr] at h1 h2 <;> exact h1.trans h2.symm
lemma zO {prog:List z6} {s:ℕ × (ℕ → ℕ)} {f1 f2:ℕ → ℕ}
 (h1:ze prog s (prog.length,f1)) (h2:ze prog s (prog.length,f2)):f1=f2:=by
 induction h1 using ReflTransGen.head_induction_on with
 | refl =>
  cases h2 using ReflTransGen.head_induction_on with
  | refl=>rfl
  | head hstep _=>exact absurd (z0C hstep) (by omega)
 | head hstep _ ih =>
  cases h2 using ReflTransGen.head_induction_on with
  | refl=>exact absurd (z0C hstep) (by omega)
  | head hstep2 hrest2 =>
   have:=z0w hstep hstep2;subst this;exact ih hrest2
lemma z2k {p big:List z6} {off:ℕ}
 (hsub:∀ i (hi:i < p.length),big[i+off]?=some (rmShiftPC off p[i]))
 {s t:ℕ × (ℕ → ℕ)} (h:rmStep p s t) :
 rmStep big (s.1+off,s.2) (t.1+off,t.2):=by
 have hs:=z0C h
 simp only[rmStep] at h ⊢
 rw [hsub s.1 hs]
 simp [hs] at h
 cases hp:p[s.1] with
 | inl rq=>simp [hp] at h;subst h;simp [rmShiftPC]
 | inr rqq =>
  simp [hp] at h;simp only[rmShiftPC]
  by_cases hr:s.2 rqq.1=0 <;> simp [hr] at h ⊢ <;> subst h <;> exact ⟨rfl,rfl⟩
lemma z0f {p big:List z6} {off:ℕ}
 (hsub:∀ i (hi:i < p.length),big[i+off]?=some (rmShiftPC off p[i]))
 {s t:ℕ × (ℕ → ℕ)} (h:ze p s t) :
 ze big (s.1+off,s.2) (t.1+off,t.2):=by
 induction h with
 | refl=>exact ReflTransGen.refl
 | tail _ hstep ih=>exact ih.tail (z2k hsub hstep)
lemma z9 {p1 p2:List z6} {f1 f2 f3:ℕ → ℕ}
 (h1:ze p1 (0,f1) (p1.length,f2))
 (h2:ze p2 (0,f2) (p2.length,f3)) :
 ze (rmSeq p1 p2) (0,f1) ((rmSeq p1 p2).length,f3):=by
 have ha:ze (rmSeq p1 p2) (0,f1) (p1.length,f2):=by
  have:=z0f (p:=p1) (big:=rmSeq p1 p2) (off:=0)
   (fun i hi=>by simp [rmSeq,List.getElem?_append_left hi,hi,rmShiftPC];cases p1[i] <;> rfl) h1
  simpa using this
 have hb:ze (rmSeq p1 p2) (p1.length,f2) (p2.length+p1.length,f3):=by
  have:=z0f (p:=p2) (big:=rmSeq p1 p2) (off:=p1.length)
   (fun i hi=>by simp [rmSeq,List.getElem?_append_right (by omega:p1.length ≤ i+p1.length),hi]) h2
  simpa using this
 rw [rmSeq_length,add_comm p1.length p2.length]
 exact ha.trans hb
lemma zy {p1 p2:List z6} {f1 f2 f3:ℕ → ℕ}
 (h1:ze p1 (0,f1) (p1.length,f2)) :
 ze (rmSeq p1 p2) (0,f1) ((rmSeq p1 p2).length,f3) ↔
  ze p2 (0,f2) (p2.length,f3):=by
 constructor
 · intro htot
   have hlift:∀ {a b:ℕ × (ℕ → ℕ)},ze p1 a b →
    ze (rmSeq p1 p2) a ((rmSeq p1 p2).length,f3) →
    ze (rmSeq p1 p2) b ((rmSeq p1 p2).length,f3):=by
    intro a b hab
    induction hab using ReflTransGen.head_induction_on with
    | refl=>exact id
    | @head x y hxy _ ih =>
     intro hx
     cases hx using ReflTransGen.head_induction_on with
     | refl=>have:=z0C hxy;rw [rmSeq_length] at *;omega
     | head hstep hrest =>
      have hsub:=z2k (p:=p1) (big:=rmSeq p1 p2) (off:=0)
       (fun i hi=>by simp [rmSeq,List.getElem?_append_left hi,hi,rmShiftPC];cases p1[i] <;> rfl) hxy
      simp only[add_zero] at hsub
      have:=z0w hsub hstep;subst this;exact ih hrest
   have htail:ze (rmSeq p1 p2) (p1.length,f2) ((rmSeq p1 p2).length,f3):=hlift h1 htot
   have hrefl:∀ {a b:ℕ × (ℕ → ℕ)},ze (rmSeq p1 p2) a b →
    p1.length ≤ a.1 →
    ze p2 (a.1 - p1.length,a.2) (b.1 - p1.length,b.2) ∧ p1.length ≤ b.1:=by
    intro a b hab
    induction hab with
    | refl=>intro ha;exact ⟨ReflTransGen.refl,ha⟩
    | @tail x y _ hxy ih =>
     intro ha;obtain ⟨hp,hxge⟩:=ih ha
     have hget:(rmSeq p1 p2)[x.1]?=(p2[x.1 - p1.length]?).map (rmShiftPC p1.length):=by
      simp only[rmSeq];rw [List.getElem?_append_right hxge];simp
     simp only[rmStep,hget] at hxy
     cases h:p2[x.1 - p1.length]? with
     | none=>simp [h] at hxy
     | some ins =>
      simp [h] at hxy
      cases ins with
      | inl rq=>simp [rmShiftPC] at hxy;subst hxy;exact ⟨hp.tail (by simp [rmStep,h]),by omega⟩
      | inr rqq =>
       simp [rmShiftPC] at hxy
       by_cases hr:x.2 rqq.1=0 <;> simp [hr] at hxy <;> subst hxy <;>
        exact ⟨hp.tail (by simp [rmStep,h,hr]),by omega⟩
   simpa [rmSeq_length] using (hrefl htail le_rfl).1
 · exact z9 h1
lemma z2p {p:List z6} (d:ℕ) {f1 f2:ℕ → ℕ}
 (h:ze p (0,fun r=>f1 (r+d)) (p.length,f2)) :
 ze (p.map (rmShiftReg d)) (0,f1)
  (p.length,fun r=>if r < d then f1 r else f2 (r - d)):=by
 have hgen:∀ {a b:ℕ × (ℕ → ℕ)},ze p a b →
  ∀ g:ℕ → ℕ,(∀ r,g (r+d)=a.2 r) →
  ze (p.map (rmShiftReg d)) (a.1,g)
   (b.1,fun r=>if r < d then g r else b.2 (r - d)):=by
  intro a b hab
  induction hab with
  | refl =>
   intro g hg
   have:(fun r=>if r < d then g r else a.2 (r - d))=g:=by
    ext r;split_ifs with hlt
    · rfl
    · rw [← hg (r - d),Nat.sub_add_cancel (by omega)]
   rw [this];exact ReflTransGen.refl
  | @tail x y _ hxy ih =>
   intro g hg
   have hx:=z0C hxy
   set g':ℕ → ℕ:=fun r=>if r < d then g r else x.2 (r - d)
   have hg':∀ r,g' (r+d)=x.2 r:=by intro r;simp [g',show ¬ r+d < d by omega]
   refine (ih g hg).tail ?_
   simp only[rmStep] at hxy ⊢
   rw [show (p.map (rmShiftReg d))[x.1]?=some (rmShiftReg d p[x.1]) by simp [hx]]
   simp [hx] at hxy
   cases hp:p[x.1] with
   | inl rq =>
    simp [hp] at hxy;subst hxy;simp only[rmShiftReg]
    congr 1;ext r;simp only[g',update_apply]
    by_cases h1:r=rq.1+d
    · subst h1;simp [show ¬ rq.1+d < d by omega]
    · by_cases h2:r < d
      · simp [h1,h2]
      · simp [h1,h2,show r - d ≠ rq.1 by omega]
   | inr rqq =>
    simp [hp] at hxy;simp only[rmShiftReg]
    have heqr:g' (rqq.1+d)=x.2 rqq.1:=hg' rqq.1
    by_cases hr0:x.2 rqq.1=0
    · simp [hr0] at hxy;subst hxy;simp [heqr,hr0,g']
    · simp [hr0] at hxy;subst hxy;simp [heqr,hr0]
      congr 1;ext r;simp only[g',update_apply]
      by_cases h1:r=rqq.1+d
      · subst h1;simp [show ¬ rqq.1+d < d by omega]
      · by_cases h2:r < d
        · simp [h1,h2]
        · simp [h1,h2,show r - d ≠ rqq.1 by omega]
 simpa using hgen h f1 (fun _=>rfl)
def rmClear (r:ℕ):List z6:=[.inr (r,1,0)]
lemma zm (r:ℕ) (f:ℕ → ℕ) :
 ze (rmClear r) (0,f) ((rmClear r).length,update f r 0):=by
 have h:∀ k g,g r=k → ze (rmClear r) (0,g) (1,update g r 0):=by
  intro k;induction k with
  | zero =>
   intro g hg
   rw [show update g r 0=g by ext x;by_cases h:x=r <;> simp [h,hg]]
   exact ReflTransGen.single (by simp [rmStep,rmClear,hg])
  | succ k ih =>
   intro g hg
   have hr:=ih (update g r k) (by simp)
   rw [update_idem] at hr
   exact ReflTransGen.head (b:=(0,update g r k)) (by simp [rmStep,rmClear,hg]) hr
 exact h (f r) f rfl
def rmMove (a b:ℕ):List z6:=[.inr (a,2,1),.inl (b,0)]
lemma z0o {a b:ℕ} (hab:a ≠ b) (f:ℕ → ℕ) :
 ze (rmMove a b) (0,f)
  ((rmMove a b).length,update (update f a 0) b (f b+f a)):=by
 have h:∀ k g,g a=k →
  ze (rmMove a b) (0,g)
   (2,update (update g a 0) b (g b+k)):=by
  intro k;induction k with
  | zero =>
   intro g hg
   have:update (update g a 0) b (g b+0)=g:=by
    ext x;by_cases h1:x=b
    · subst h1;simp [hab.symm]
    · by_cases h2:x=a
      · subst h2;simp [h1,hg]
      · simp [h1,h2]
   rw [this];exact ReflTransGen.single (by simp [rmStep,rmMove,hg])
  | succ k ih =>
   intro g hg
   have h1:rmStep (rmMove a b) (0,g) (1,update g a k):=by
    simp [rmStep,rmMove,hg]
   have h2:rmStep (rmMove a b) (1,update g a k)
    (0,update (update g a k) b (g b+1)):=by
    simp [rmStep,rmMove,hab.symm]
   have hr:=ih (update (update g a k) b (g b+1)) (by simp [hab])
   have heq:update
    (update (update (update g a k) b (g b+1)) a 0)
    b (update (update g a k) b (g b+1) b+k) =
    update (update g a 0) b (g b+(k+1)):=by
    ext x;by_cases h1:x=b
    · subst h1;simp;omega
    · by_cases h2:x=a <;> simp [h1,h2,hab]
   rw [heq] at hr
   exact ReflTransGen.head h1 (ReflTransGen.head h2 hr)
 exact h (f a) f rfl
def rmAddTo (a b t:ℕ):List z6:=
 rmSeq [.inr (a,3,1),.inl (b,2),.inl (t,0)] (rmMove t a)
lemma z0t {a b t:ℕ} (hab:a ≠ b) (hat:a ≠ t) (hbt:b ≠ t)
 {f:ℕ → ℕ} (hft:f t=0) :
 ze (rmAddTo a b t) (0,f)
  ((rmAddTo a b t).length,update f b (f b+f a)):=by
 let loop:List z6:=[.inr (a,3,1),.inl (b,2),.inl (t,0)]
 have hl:∀ k g,g a=k →
  ze loop (0,g)
   (3,update (update (update g a 0) b (g b+k)) t (g t+k)):=by
  intro k;induction k with
  | zero =>
   intro g hg
   have:update (update (update g a 0) b (g b+0)) t (g t+0)=g:=by
    ext x;by_cases h1:x=t
    · subst h1;simp [hat.symm,hbt.symm]
    · by_cases h2:x=b
      · subst h2;simp [h1,hab.symm]
      · by_cases h3:x=a
        · subst h3;simp [h1,h2,hg]
        · simp [h1,h2,h3]
   rw [this];exact ReflTransGen.single (by simp [rmStep,loop,hg])
  | succ k ih =>
   intro g hg
   have h1:rmStep loop (0,g) (1,update g a k):=by simp [rmStep,loop,hg]
   have h2:rmStep loop (1,update g a k)
    (2,update (update g a k) b (g b+1)):=by
    simp [rmStep,loop,hab.symm]
   have h3:rmStep loop (2,update (update g a k) b (g b+1))
    (0,update (update (update g a k) b (g b+1)) t (g t+1)):=by
    simp [rmStep,loop,hat.symm,hbt.symm]
   have hr:=ih (update (update (update g a k) b (g b+1)) t (g t+1)) (by simp [hab,hat,hg])
   have heq:update
    (update (update (update (update (update g a k)
     b (g b+1)) t (g t+1)) a 0) b (g b+1+k)) t (g t+1+k) =
    update (update (update g a 0) b (g b+(k+1))) t (g t+(k+1)):=by
    ext x;by_cases h1:x=t
    · subst h1;simp;omega
    · by_cases h2:x=b
      · subst h2;simp [hbt];omega
      · by_cases h3:x=a
        · subst h3;simp [h1,h2,hab,hat]
        · simp [h1,h2,h3]
   simp only[update_self,update_of_ne hbt,update_of_ne hat.symm,
    update_of_ne hbt.symm,update_of_ne hab.symm,update_of_ne hab] at hr
   rw [heq] at hr
   exact ReflTransGen.head h1 (ReflTransGen.head h2 (ReflTransGen.head h3 hr))
 have hm:=z0o (a:=t) (b:=a) hat.symm
  (update (update (update f a 0) b (f b+f a)) t (f t+f a))
 have hfin:=z9 (hl (f a) f rfl) hm
 have heq:update
  (update (update (update (update f a 0) b (f b+f a)) t (f t+f a)) t 0)
  a (update (update (update f a 0) b (f b+f a)) t (f t+f a) a +
   update (update (update f a 0) b (f b+f a)) t (f t+f a) t) =
  update f b (f b+f a):=by
  ext x;by_cases h1:x=a
  · subst h1;simp [hab,hat,hbt,hft]
  · by_cases h2:x=t
    · subst h2;simp [hat.symm,hbt.symm,hft]
    · by_cases h3:x=b
      · subst h3;simp [h1,h2,hab.symm,hbt,hft]
      · simp [h1,h2,h3]
 rwa [heq] at hfin
def rmCopy (a b t:ℕ):List z6:=rmSeq (rmClear b) (rmAddTo a b t)
lemma zT {a b t:ℕ} (hab:a ≠ b) (hat:a ≠ t) (hbt:b ≠ t)
 {f:ℕ → ℕ} (hft:f t=0) :
 ze (rmCopy a b t) (0,f) ((rmCopy a b t).length,update f b (f a)):=by
 have h:=z9 (zm b f)
  (z0t hab hat hbt (f:=update f b 0) (by simp [hbt.symm,hft]))
 rw [rmCopy,rmSeq_length];simpa [update_idem,hab] using h
def rmMul (a b out t1 t2:ℕ):List z6:=
 let add:=rmAddTo b out t2
 let loop:List z6:=
  [.inr (a,add.length+3,1),.inl (t1,2)] ++
  add.map (rmShiftPC 2) ++
  [.inr (t2,0,0)]
 rmSeq (rmClear out) (rmSeq loop (rmMove t1 a))
lemma z3n {a b out t1 t2:ℕ}
 (hab:a ≠ b) (hao:a ≠ out) (hat1:a ≠ t1) (hat2:a ≠ t2)
 (hbo:b ≠ out) (hbt1:b ≠ t1) (hbt2:b ≠ t2)
 (hot1:out ≠ t1) (hot2:out ≠ t2) (ht12:t1 ≠ t2)
 {f:ℕ → ℕ} (ht1:f t1=0) (ht2:f t2=0) :
 ze (rmMul a b out t1 t2) (0,f)
  ((rmMul a b out t1 t2).length,update f out (f a*f b)):=by
 let add:=rmAddTo b out t2
 let loop:List z6:=
  [.inr (a,add.length+3,1),.inl (t1,2)] ++
  add.map (rmShiftPC 2) ++
  [.inr (t2,0,0)]
 have hloop_len:loop.length=add.length+3:=by simp [loop]
 have hsub:∀ i (hi:i < add.length),loop[i+2]?=some (rmShiftPC 2 add[i]):=by
  intro i hi
  have h1:loop[i+2]?=(add.map (rmShiftPC 2)++[.inr (t2,0,0)])[i]?:=by
   simp only[loop]
   rw [List.append_assoc,List.getElem?_append_right (by simp)]
   simp
  rw [h1,List.getElem?_append_left (by simp [hi])];simp [hi]
 have hl:∀ k g,g a=k → g b=f b → g t2=0 →
  ze loop (0,g)
   (loop.length,update (update (update g a 0) out (g out+k*f b))
    t1 (g t1+k)):=by
  intro k;induction k with
  | zero =>
   intro g hg _ _
   have heq:update (update (update g a 0) out (g out+0*f b))
    t1 (g t1+0)=g:=by
    ext x;by_cases h1:x=t1
    · subst h1;simp
    · by_cases h2:x=out
      · subst h2;simp [hot1]
      · by_cases h3:x=a
        · subst h3;simp [h1,h2,hg]
        · simp [h1,h2,h3]
   rw [heq,hloop_len]
   exact ReflTransGen.single (by simp [rmStep,loop,hg])
  | succ k ih =>
   intro g hg hgb hgt2
   have h1:rmStep loop (0,g) (1,update g a k):=by simp [rmStep,loop,hg]
   have h2:rmStep loop (1,update g a k)
    (2,update (update g a k) t1 (g t1+1)):=by
    simp [rmStep,loop,hat1.symm]
   have hadd:=z0f hsub (z0t hbo hbt2 hot2
    (f:=update (update g a k) t1 (g t1+1))
    (by simp [hat2.symm,ht12.symm,hgt2]))
   simp only[zero_add] at hadd
   have hjump:rmStep loop (add.length+2,
    update (update (update g a k) t1 (g t1+1)) out
     (g out+f b)) (0,update (update (update g a k) t1 (g t1+1)) out (g out+f b)):=by
    simp only[rmStep]
    rw [show loop[add.length+2]?=some (.inr (t2,0,0)) by
     simp only[loop,List.append_assoc]
     rw [List.getElem?_append_right (by simp)]
     simp [show add.length+2 - 2 - add.length=0 by omega]]
    simp [hot2.symm,ht12.symm,hat2.symm,hgt2]
   have hadd':ze loop (2,update (update g a k) t1 (g t1+1))
    (add.length+2,update (update (update g a k) t1 (g t1+1)) out (g out+f b)):=by
    have hval:update (update g a k) t1 (g t1+1) out +
     update (update g a k) t1 (g t1+1) b=g out+f b:=by
     simp [hot1,hao.symm,hbt1.symm,hab.symm,hgb,hbo,hat1,hbt1,hao,hab]
    rw [hval] at hadd
    exact hadd
   have hr:=ih (update (update (update g a k) t1 (g t1+1)) out (g out+f b))
    (by simp [hao,hat1]) (by simp [hbo,hbt1,hab.symm,hgb])
    (by simp [hot2.symm,ht12.symm,hat2.symm,hgt2])
   have heq:update
    (update (update
     (update (update (update g a k) t1 (g t1+1)) out (g out+f b))
     a 0) out (update (update (update g a k) t1 (g t1+1)) out (g out+f b) out+k*f b))
    t1 (update (update (update g a k) t1 (g t1+1)) out (g out+f b) t1+k) =
    update (update (update g a 0) out (g out+(k+1)*f b)) t1 (g t1+(k+1)):=by
    ext x;by_cases h1:x=t1
    · subst h1;simp [hot1,hot1.symm,hat1.symm];omega
    · by_cases h2:x=out
      · subst h2;simp [hot1,hao.symm];ring
      · by_cases h3:x=a <;> simp [h1,h2,h3,hao,hat1]
   rw [heq] at hr
   exact ReflTransGen.head h1 (ReflTransGen.head h2 (hadd'.trans (ReflTransGen.head hjump hr)))
 have hc:=zm out f
 have hL:=hl (f a) (update f out 0) (by simp [hao]) (by simp [hbo]) (by simp [hot2.symm,ht2])
 have hm:=z0o (a:=t1) (b:=a) hat1.symm
  (update (update (update (update f out 0) a 0) out (0+f a*f b))
   t1 (0+f a))
 have hL':ze loop (0,update f out 0)
  (loop.length,update (update (update (update f out 0) a 0) out (0+f a*f b))
   t1 (0+f a)):=by
  simpa [hao,hot1.symm,hat1,ht1] using hL
 have hfin:=z9 hc (z9 hL' hm)
 have heq:update
  (update
   (update (update (update (update f out 0) a 0) out (0+f a*f b))
    t1 (0+f a)) t1 0)
  a (update (update (update (update f out 0) a 0) out (0+f a*f b))
   t1 (0+f a) a +
   update (update (update (update f out 0) a 0) out (0+f a*f b))
    t1 (0+f a) t1) =
  update f out (f a*f b):=by
  ext x;by_cases h1:x=a
  · subst h1;simp [hao,hat1]
  · by_cases h2:x=t1
    · subst h2;simp [hat1.symm,hot1.symm,ht1]
    · by_cases h3:x=out
      · subst h3;simp [h1,h2,hot1.symm,hao.symm,ht1]
      · simp [h1,h2,h3]
 rwa [heq] at hfin
end RMReduction
section RMCombinators
def rmSubTo (a b t:ℕ):List z6:=
 rmSeq [.inr (b,3,1),.inl (t,2),.inr (a,3,0)] (rmMove t b)
lemma z1E {a b t:ℕ} (hab:a ≠ b) (hat:a ≠ t) (hbt:b ≠ t)
 {f:ℕ → ℕ} (hft:f t=0) :
 ze (rmSubTo a b t) (0,f)
  ((rmSubTo a b t).length,update f a (f a - f b)):=by
 let loop:List z6:=[.inr (b,3,1),.inl (t,2),.inr (a,3,0)]
 have hl:∀ kb g,g b=kb → ∃ kt:ℕ,
  ze loop (0,g)
   (3,update (update (update g a (g a - kb)) b (kb - kt)) t (g t+kt)) ∧
  kt ≤ kb:=by
  intro kb;induction kb with
  | zero =>
   intro g hgb;refine ⟨0,?_,le_rfl⟩
   have heq:update (update (update g a (g a - 0)) b (0 - 0)) t (g t+0)=g:=by
    ext x;by_cases h1:x=t
    · subst h1;simp
    · by_cases h2:x=b
      · subst h2;simp [hbt,hab,hgb]
      · by_cases h3:x=a
        · subst h3;simp [h1,h2]
        · simp [h1,h2,h3]
   rw [heq];exact ReflTransGen.single (by simp [rmStep,loop,hgb])
  | succ kb ih =>
   intro g hgb
   have h1:rmStep loop (0,g) (1,update g b kb):=by simp [rmStep,loop,hgb]
   have h2:rmStep loop (1,update g b kb)
    (2,update (update g b kb) t (g t+1)):=by
    simp [rmStep,loop,hbt.symm]
   cases hga:g a with
   | zero =>
    refine ⟨1,?_,Nat.succ_pos kb⟩
    have h3:rmStep loop (2,update (update g b kb) t (g t+1))
     (3,update (update g b kb) t (g t+1)):=by
     simp [rmStep,loop,hab,hat,hga]
    have heq:update (update g b kb) t (g t+1) =
     update (update (update g a (g a - (kb+1))) b (kb+1 - 1)) t (g t+1):=by
     ext x;by_cases h1:x=t;· subst h1;simp
     · by_cases h2:x=b;· subst h2;simp [hbt]
       · by_cases h3:x=a
         · subst h3;simp [hat,hab,hga]
         · simp [h1,h2,h3]
    have h3':rmStep loop (2,update (update g b kb) t (g t+1))
     (3,update (update (update g a (g a - (kb+1))) b (kb+1 - 1)) t (g t+1)):=by
     rw [← heq];exact h3
    rw [hga] at h3'
    exact ReflTransGen.head h1 (ReflTransGen.head h2 (ReflTransGen.single (by simp only[Nat.zero_sub] at h3' ⊢;exact h3')))
   | succ ka =>
    have h3:rmStep loop (2,update (update g b kb) t (g t+1))
     (0,update (update (update g b kb) t (g t+1)) a ka):=by
     simp [rmStep,loop,hab,hat,hga]
    obtain ⟨kt,hr,hkt⟩:=ih (update (update (update g b kb) t (g t+1)) a ka)
     (by simp only[update_of_ne hab.symm,update_of_ne hbt,update_self])
    refine ⟨kt+1,?_,by omega⟩
    have heq:update
     (update
      (update (update (update (update g b kb) t (g t+1)) a ka)
       a (update (update (update g b kb) t (g t+1)) a ka a - kb))
      b (kb - kt))
     t (update (update (update g b kb) t (g t+1)) a ka t+kt) =
     update (update (update g a (g a - (kb+1))) b (kb+1 - (kt+1))) t (g t+(kt+1)):=by
     ext x
     by_cases hx1:x=t
     · subst hx1;simp [hat.symm,hbt.symm];omega
     · by_cases hx2:x=b
       · subst hx2;simp [hbt,hab.symm]
       · by_cases hx3:x=a
         · subst hx3;simp [hab,hat,hga]
         · simp [hx1,hx2,hx3]
    rw [hga] at heq;rw [heq] at hr
    exact ReflTransGen.head h1 (ReflTransGen.head h2 (ReflTransGen.head h3 hr))
 obtain ⟨kt,hlp,hkt⟩:=hl (f b) f rfl
 have hm:=z0o (a:=t) (b:=b) hbt.symm
  (update (update (update f a (f a - f b)) b (f b - kt)) t (f t+kt))
 have hfin:=z9 hlp hm
 have heq:update
  (update
   (update (update (update f a (f a - f b)) b (f b - kt)) t (f t+kt)) t 0)
  b (update (update (update f a (f a - f b)) b (f b - kt)) t (f t+kt) b +
   update (update (update f a (f a - f b)) b (f b - kt)) t (f t+kt) t) =
  update f a (f a - f b):=by
  ext x
  by_cases h1:x=b
  · subst h1;simp [hbt,hft,hab.symm,hat.symm];omega
  · by_cases h2:x=t
    · subst h2;simp [hbt.symm,hat.symm,hft]
    · by_cases h3:x=a;· subst h3;simp [h1,h2]
      · simp [h1,h2,h3]
 rwa [heq] at hfin
def rmIfZero (r z:ℕ) (pT pE:List z6):List z6:=
 [.inr (r,pE.length+3,1),.inl (r,2)] ++
 pE.map (rmShiftPC 2) ++
 [.inr (z,pE.length+3+pT.length,pE.length+3+pT.length)] ++
 pT.map (rmShiftPC (pE.length+3))
@[simp] lemma rmIfZero_length (r z:ℕ) (pT pE:List z6) :
 (rmIfZero r z pT pE).length=pE.length+pT.length+3:=by
 simp [rmIfZero];omega
lemma z1l {r z:ℕ} {pT pE:List z6} {f g:ℕ → ℕ}
 (hfr:f r=0) (hT:ze pT (0,f) (pT.length,g)) :
 ze (rmIfZero r z pT pE) (0,f) ((rmIfZero r z pT pE).length,g):=by
 have h1:rmStep (rmIfZero r z pT pE) (0,f) (pE.length+3,f):=by
  simp [rmStep,rmIfZero,hfr]
 have hsub:∀ i (hi:i < pT.length),(rmIfZero r z pT pE)[i+(pE.length+3)]? =
  some (rmShiftPC (pE.length+3) pT[i]):=by
  intro i hi
  simp only[rmIfZero]
  rw [List.getElem?_append_right (by simp)]
  simp [show i+(pE.length+3) - (2+pE.length+1)=i by omega,hi]
 have hr:=z0f hsub hT
 simp only[zero_add] at hr
 rw [rmIfZero_length,show pE.length+pT.length+3=pT.length+(pE.length+3) by omega]
 exact ReflTransGen.head h1 hr
lemma z1e {r z:ℕ} {pT pE:List z6} {f g:ℕ → ℕ}
 (hfr:f r ≠ 0) (hgz:g z=0) (hE:ze pE (0,f) (pE.length,g)) :
 ze (rmIfZero r z pT pE) (0,f) ((rmIfZero r z pT pE).length,g):=by
 obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero hfr
 have h1:rmStep (rmIfZero r z pT pE) (0,f) (1,update f r k):=by
  simp [rmStep,rmIfZero,hk]
 have h2:rmStep (rmIfZero r z pT pE) (1,update f r k) (2,f):=by
  simp [rmStep,rmIfZero,show update (update f r k) r (k+1)=f by
   ext x;by_cases hx:x=r
   · subst hx;simp [hk]
   · simp [hx]]
 have hsub:∀ i (hi:i < pE.length),(rmIfZero r z pT pE)[i+2]?=some (rmShiftPC 2 pE[i]):=by
  intro i hi
  simp only[rmIfZero,List.append_assoc]
  rw [List.getElem?_append_right (by simp)]
  simp only[List.length_cons,List.length_nil,Nat.add_sub_cancel]
  rw [List.getElem?_append_left (by simp [hi])];simp [hi]
 have hr:=z0f hsub hE
 simp only[zero_add] at hr
 have hjmp:rmStep (rmIfZero r z pT pE) (pE.length+2,g) (pE.length+3+pT.length,g):=by
  simp only[rmStep]
  rw [show (rmIfZero r z pT pE)[pE.length+2]? =
   some (.inr (z,pE.length+3+pT.length,pE.length+3+pT.length)) by
   simp only[rmIfZero,List.append_assoc]
   rw [List.getElem?_append_right (by simp)]
   simp]
  simp [hgz]
 rw [rmIfZero_length,show pE.length+pT.length+3=pE.length+3+pT.length by omega]
 exact ReflTransGen.head h1 (ReflTransGen.head h2 (hr.tail hjmp))
def rmLt (a b out t1 t2:ℕ):List z6:=
 rmSeq (rmCopy b t1 t2)
  (rmSeq (rmSubTo t1 a t2)
   (rmSeq (rmClear out)
    (rmSeq (rmIfZero t1 t2 [] [.inl (out,1)]) (rmClear t1))))
lemma z2x {a b out t1 t2:ℕ}
 (hab:a ≠ b) (hao:a ≠ out) (hat1:a ≠ t1) (hat2:a ≠ t2)
 (hbo:b ≠ out) (hbt1:b ≠ t1) (hbt2:b ≠ t2)
 (hot1:out ≠ t1) (hot2:out ≠ t2) (ht12:t1 ≠ t2)
 {f:ℕ → ℕ} (ht1:f t1=0) (ht2:f t2=0) :
 ze (rmLt a b out t1 t2) (0,f)
  ((rmLt a b out t1 t2).length,update f out (if f a < f b then 1 else 0)):=by
 have hc:=zT hbt1 hbt2 ht12 ht2
 have hs:ze (rmSubTo t1 a t2) (0,update f t1 (f b))
  ((rmSubTo t1 a t2).length,update f t1 (f b - f a)):=by
  simpa [hat1] using z1E hat1.symm ht12 hat2 (f:=update f t1 (f b))
   (by simp [hbt2.symm,ht12.symm,ht2])
 have hcl:ze (rmClear out) (0,update f t1 (f b - f a))
  ((rmClear out).length,update (update f out 0) t1 (f b - f a)):=by
  have:=zm out (update f t1 (f b - f a))
  rwa [Function.update_comm (a:=t1) (b:=out) hot1.symm] at this
 let g0:=update (update f out 0) t1 (f b - f a)
 have hif:ze (rmIfZero t1 t2 [] [.inl (out,1)]) (0,g0)
  ((rmIfZero t1 t2 [] [.inl (out,1)]).length,
   update (update f out (if f a < f b then 1 else 0)) t1 (f b - f a)):=by
  by_cases hlt:f a < f b
  · have hne:g0 t1 ≠ 0:=by simp [g0];omega
    have hbody:ze [.inl (out,1)] (0,g0) (1,update g0 out 1):=
     ReflTransGen.single (by simp [rmStep,g0,hot1])
    have heq:update g0 out 1 =
     update (update f out 1) t1 (f b - f a):=by
     ext x;by_cases h1:x=t1
     · subst h1;simp [g0,hot1.symm,hot1]
     · by_cases h2:x=out
       · subst h2;simp [g0,hot1]
       · simp [g0,h1,h2]
    rw [if_pos hlt,← heq]
    exact z1e hne (by simp [g0,hot2.symm,ht12.symm,ht2]) hbody
  · have h0:g0 t1=0:=by simp [g0];omega
    rw [if_neg hlt];exact z1l h0 ReflTransGen.refl
 have hcl2:=zm t1
  (update (update f out (if f a < f b then 1 else 0)) t1 (f b - f a))
 have heq:update (update (update f out (if f a < f b then 1 else 0)) t1 (f b - f a)) t1 0 =
  update f out (if f a < f b then 1 else 0):=by
  ext x;by_cases hx:x=t1;· subst hx;simp [hot1.symm,ht1]
  · simp [hx]
 exact z9 hc (z9 hs (z9 hcl (z9 hif (by rwa [heq] at hcl2))))
def rmSq (a out s1 s2 s3:ℕ):List z6:=
 rmSeq (rmCopy a s1 s3) (rmSeq (rmMul a s1 out s2 s3) (rmClear s1))
lemma z23 {a out s1 s2 s3:ℕ}
 (hao:a ≠ out) (has1:a ≠ s1) (has2:a ≠ s2) (has3:a ≠ s3)
 (hos1:out ≠ s1) (hos2:out ≠ s2) (hos3:out ≠ s3)
 (hs12:s1 ≠ s2) (hs13:s1 ≠ s3) (hs23:s2 ≠ s3)
 {f:ℕ → ℕ} (h1:f s1=0) (h2:f s2=0) (h3:f s3=0) :
 ze (rmSq a out s1 s2 s3) (0,f)
  ((rmSq a out s1 s2 s3).length,update f out (f a*f a)):=by
 have hc:=zT has1 has3 hs13 h3
 have hm:=z3n has1 hao has2 has3 hos1.symm hs12 hs13 hos2 hos3 hs23
  (f:=update f s1 (f a)) (by simp [hs12.symm,h2]) (by simp [hs13.symm,h3])
 have hm':ze (rmMul a s1 out s2 s3) (0,update f s1 (f a))
  ((rmMul a s1 out s2 s3).length,update (update f s1 (f a)) out (f a*f a)):=by
  simpa [has1] using hm
 have hcl:=zm s1 (update (update f s1 (f a)) out (f a*f a))
 have heq:update (update (update f s1 (f a)) out (f a*f a)) s1 0 =
  update f out (f a*f a):=by
  ext x;by_cases hx:x=s1
  · subst hx;simp [hos1.symm,has1.symm,h1]
  · by_cases hy:x=out
    · subst hy;simp [hx,hos1]
    · simp [hx,hy]
 exact z9 hc (z9 hm' (by rwa [heq] at hcl))
def rmPair (a b out base:ℕ):List z6:=
 let c:=base;let s1:=base+1;let s2:=base+2;let s3:=base+3
 let thenP:=rmSeq (rmSq b out s1 s2 s3) (rmAddTo a out s1)
 let elseP:=rmSeq (rmSq a out s1 s2 s3) (rmSeq (rmAddTo a out s1) (rmAddTo b out s1))
 rmSeq (rmLt a b c s1 s2) (rmSeq (rmIfZero c s3 elseP thenP) (rmClear c))
lemma z0O {a b out base:ℕ}
 (hab:a ≠ b) (hao:a ≠ out) (hbo:b ≠ out)
 (ha:a < base) (hb:b < base) (ho:out < base)
 {f:ℕ → ℕ} (hscr:∀ r,base ≤ r → f r=0) :
 ze (rmPair a b out base) (0,f)
  ((rmPair a b out base).length,update f out (Nat.pair (f a) (f b))):=by
 let c:=base;let s1:=base+1;let s2:=base+2;let s3:=base+3
 have hlt:=z2x (a:=a) (b:=b) (out:=c) (t1:=s1) (t2:=s2) hab (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  (by omega) (by omega) (by omega) (f:=f) (hscr s1 (by omega)) (hscr s2 (by omega))
 let g0:=update f c (if f a < f b then 1 else 0)
 have hif:ze (rmIfZero c s3
  (rmSeq (rmSq a out s1 s2 s3) (rmSeq (rmAddTo a out s1) (rmAddTo b out s1)))
  (rmSeq (rmSq b out s1 s2 s3) (rmAddTo a out s1))) (0,g0)
  ((rmIfZero c s3 (rmSeq (rmSq a out s1 s2 s3) (rmSeq (rmAddTo a out s1) (rmAddTo b out s1))) (rmSeq (rmSq b out s1 s2 s3) (rmAddTo a out s1))).length,update g0 out (Nat.pair (f a) (f b))):=by
  by_cases h:f a < f b
  · have hsq:=z23 (a:=b) (out:=out) (s1:=s1) (s2:=s2) (s3:=s3)
     hbo (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
     (by omega) (by omega) (by omega) (f:=g0)
     (by simp [g0,c,s1,hscr s1 (by omega)]) (by simp [g0,c,s2,hscr s2 (by omega)])
     (by simp [g0,c,s3,hscr s3 (by omega)])
    have hadd:=z0t (a:=a) (b:=out) (t:=s1) hao (by omega) (by omega)
     (f:=update g0 out (g0 b*g0 b))
     (by simp [g0,c,s1,show s1 ≠ out by omega,hscr s1 (by omega)])
    have hbody:=z9 hsq hadd
    have heq:update (update g0 out (g0 b*g0 b)) out
     (update g0 out (g0 b*g0 b) out+update g0 out (g0 b*g0 b) a) =
     update g0 out (Nat.pair (f a) (f b)):=by
     simp [g0,Nat.pair,h,c,show b ≠ base by omega,show a ≠ base by omega,hao]
    rw [heq] at hbody
    exact z1e (by simp [g0,h]) (by simp [g0,c,s3,show s3 ≠ out by omega,hscr s3 (by omega)]) hbody
  · have hsq:=z23 (a:=a) (out:=out) (s1:=s1) (s2:=s2) (s3:=s3)
     hao (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
     (by omega) (by omega) (by omega) (f:=g0)
     (by simp [g0,c,s1,hscr s1 (by omega)]) (by simp [g0,c,s2,hscr s2 (by omega)])
     (by simp [g0,c,s3,hscr s3 (by omega)])
    have hadd1:=z0t (a:=a) (b:=out) (t:=s1) hao (by omega) (by omega)
     (f:=update g0 out (g0 a*g0 a))
     (by simp [g0,c,s1,show s1 ≠ out by omega,hscr s1 (by omega)])
    have hadd2:=z0t (a:=b) (b:=out) (t:=s1) hbo (by omega) (by omega)
     (f:=update (update g0 out (g0 a*g0 a)) out
      (update g0 out (g0 a*g0 a) out+update g0 out (g0 a*g0 a) a))
     (by simp [g0,c,s1,show s1 ≠ out by omega,hscr s1 (by omega)])
    have hbody:=z9 hsq (z9 hadd1 hadd2)
    have heq:update (update (update g0 out (g0 a*g0 a)) out (update g0 out (g0 a*g0 a) out+update g0 out (g0 a*g0 a) a)) out (update (update g0 out (g0 a*g0 a)) out (update g0 out (g0 a*g0 a) out+update g0 out (g0 a*g0 a) a) out+update (update g0 out (g0 a*g0 a)) out (update g0 out (g0 a*g0 a) out+update g0 out (g0 a*g0 a) a) b)=update g0 out (Nat.pair (f a) (f b)):=by
     simp [g0,Nat.pair,h,c,show b ≠ base by omega,show a ≠ base by omega,hao,hbo,add_assoc]
    rw [heq] at hbody
    exact z1l (by simp [g0,h]) hbody
 have hcl:=zm c (update g0 out (Nat.pair (f a) (f b)))
 have heq:update (update g0 out (Nat.pair (f a) (f b))) c 0 =
  update f out (Nat.pair (f a) (f b)):=by
  ext x;by_cases hx:x=c
  · subst hx;simp [g0,c,show c ≠ out by omega,hscr c le_rfl]
  · by_cases hy:x=out
    · subst hy;simp [g0,c,hx]
    · simp [g0,c,hx,hy]
 rw [heq] at hcl
 exact z9 hlt (z9 hif hcl)
def rmSqrt (x out base:ℕ):List z6:=
 let s1:=base;let sq:=base+1;let lt:=base+2
 let t1:=base+3;let t2:=base+4;let t3:=base+5
 let body:=
  rmSeq (rmCopy out s1 t1)
  (rmSeq [.inl (s1,1)]
  (rmSeq (rmSq s1 sq t1 t2 t3)
  (rmSeq (rmLt x sq lt t1 t2)
  (rmSeq (rmClear s1) (rmClear sq)))))
 rmSeq (rmClear out) (body++[.inr (lt,body.length+1,body.length+2),.inl (out,0)])
set_option maxHeartbeats 800000 in
lemma z33 {x out base:ℕ} (hxo:x ≠ out) (hx:x < base) (ho:out < base)
 {f:ℕ → ℕ} (hscr:∀ r,base ≤ r → f r=0) :
 ze (rmSqrt x out base) (0,f)
  ((rmSqrt x out base).length,update f out (Nat.sqrt (f x))):=by
 let s1:=base;let sq:=base+1;let lt:=base+2
 let t1:=base+3;let t2:=base+4;let t3:=base+5
 let body:=
  rmSeq (rmCopy out s1 t1)
  (rmSeq [.inl (s1,1)]
  (rmSeq (rmSq s1 sq t1 t2 t3)
  (rmSeq (rmLt x sq lt t1 t2)
  (rmSeq (rmClear s1) (rmClear sq)))))
 let loop:=body++[.inr (lt,body.length+1,body.length+2),.inl (out,0)]
 have hlen:loop.length=body.length+2:=by simp [loop]
 have hsub:∀ i (hi:i < body.length),loop[i+0]?=some (rmShiftPC 0 body[i]):=by
  intro i hi;simp [loop,List.getElem?_append_left hi,hi,rmShiftPC];cases body[i] <;> rfl
 have hbody:∀ k:ℕ,k ≤ Nat.sqrt (f x) →
  let g:=update f out k
  ze body (0,g) (body.length,update g lt (if f x < (k+1)*(k+1) then 1 else 0)):=by
  intro k _ g
  have h1:=zT (a:=out) (b:=s1) (t:=t1) (by omega) (by omega) (by omega)
   (f:=g) (by simp [g,show t1 ≠ out by omega,hscr t1 (by omega)])
  have h2:ze [.inl (s1,1)] (0,update g s1 k)
   (1,update g s1 (k+1)):=by
   refine ReflTransGen.single ?_
   simp [rmStep]
  have h3:=z23 (a:=s1) (out:=sq) (s1:=t1) (s2:=t2) (s3:=t3)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega) (by omega) (f:=update g s1 (k+1))
   (by simp [g,show t1 ≠ s1 by omega,show t1 ≠ out by omega,hscr t1 (by omega)])
   (by simp [g,show t2 ≠ s1 by omega,show t2 ≠ out by omega,hscr t2 (by omega)])
   (by simp [g,show t3 ≠ s1 by omega,show t3 ≠ out by omega,hscr t3 (by omega)])
  have h4:=z2x (a:=x) (b:=sq) (out:=lt) (t1:=t1) (t2:=t2)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega) (by omega)
   (f:=update (update g s1 (k+1)) sq ((k+1)*(k+1)))
   (by simp [g,show t1 ≠ sq by omega,show t1 ≠ s1 by omega,show t1 ≠ out by omega,hscr t1 (by omega)])
   (by simp [g,show t2 ≠ sq by omega,show t2 ≠ s1 by omega,show t2 ≠ out by omega,hscr t2 (by omega)])
  have h5:=zm s1 (update (update (update g s1 (k+1))
   sq ((k+1)*(k+1))) lt (if f x < (k+1)*(k+1) then 1 else 0))
  have h6:=zm sq (update (update (update (update g s1 (k+1)) sq ((k+1)*(k+1))) lt (if f x < (k+1)*(k+1) then 1 else 0)) s1 0)
  have hseq:=z9 (by simpa [g] using h1)
   (z9 h2 (z9 (by simpa using h3)
   (z9 (by simpa [g,show x ≠ sq by omega,show x ≠ s1 by omega,hxo] using h4)
   (z9 h5 h6))))
  have heq:update (update (update (update (update g s1 (k+1)) sq ((k+1)*(k+1))) lt (if f x < (k+1)*(k+1) then 1 else 0)) s1 0) sq 0 =
   update g lt (if f x < (k+1)*(k+1) then 1 else 0):=by
   ext r
   by_cases hr1:r=sq;· subst hr1;simp [g,s1,sq,lt,show sq ≠ lt by omega,show sq ≠ s1 by omega,show sq ≠ out by omega,hscr sq (by omega)]
   · by_cases hr2:r=s1;· subst hr2;simp [g,s1,sq,lt,show s1 ≠ lt by omega,show s1 ≠ out by omega,hscr s1 (by omega)]
     · by_cases hr3:r=lt;· subst hr3;simp [g,s1,sq,lt,hr1,hr2]
       · simp [hr1,hr2,hr3]
  rwa [heq] at hseq
 have hloop:∀ m k:ℕ,k+m=Nat.sqrt (f x) →
  ze loop (0,update f out k)
   (loop.length,update f out (Nat.sqrt (f x))):=by
  intro m;induction m with
  | zero =>
   intro k hk;simp only[add_zero] at hk;subst hk
   have hb:=z0f hsub (hbody (Nat.sqrt (f x)) le_rfl)
   simp only[add_zero] at hb
   have hgt:f x < (Nat.sqrt (f x)+1)*(Nat.sqrt (f x)+1):=Nat.lt_succ_sqrt (f x)
   rw [if_pos hgt] at hb
   have hdec:rmStep loop (body.length,update (update f out (Nat.sqrt (f x))) lt 1)
    (body.length+2,update f out (Nat.sqrt (f x))):=by
    simp only[rmStep]
    rw [show loop[body.length]?=some (.inr (lt,body.length+1,body.length+2)) by
     simp [loop]]
    simp only[update_self,Nat.one_ne_zero,↓reduceIte,Nat.sub_self]
    congr 1;ext r;by_cases hr:r=lt
    · subst hr;simp [show lt ≠ out by omega,hscr lt (by omega)]
    · simp [hr]
   rw [hlen];exact hb.tail hdec
  | succ m ih =>
   intro k hk
   have hb:=z0f hsub (hbody k (by omega))
   simp only[add_zero] at hb
   have hle:(k+1)*(k+1) ≤ f x:=by
    calc (k+1)*(k+1) ≤ Nat.sqrt (f x)*Nat.sqrt (f x):=Nat.mul_le_mul (by omega) (by omega)
     _ ≤ f x:=Nat.sqrt_le (f x)
   rw [if_neg (by omega)] at hb
   have hdec:rmStep loop (body.length,update (update f out k) lt 0)
    (body.length+1,update f out k):=by
    simp only[rmStep]
    rw [show loop[body.length]?=some (.inr (lt,body.length+1,body.length+2)) by
     simp [loop]]
    have heq:update (update f out k) lt 0=update f out k:=by
     ext r;by_cases hr:r=lt
     · subst hr;simp [show lt ≠ out by omega,hscr lt (by omega)]
     · simp [hr]
    simp [heq]
   have hinc:rmStep loop (body.length+1,update f out k)
    (0,update f out (k+1)):=by
    simp only[rmStep]
    rw [show loop[body.length+1]?=some (.inl (out,0)) by simp [loop]]
    simp
   have hstep1:ze loop (0,update f out k) (body.length+1,update f out k):=hb.tail hdec
   have hstep2:ze loop (body.length+1,update f out k) (loop.length,update f out (Nat.sqrt (f x))):=
    ReflTransGen.head hinc (ih (k+1) (by omega))
   exact hstep1.trans hstep2
 exact z9 (zm out f) (hloop (Nat.sqrt (f x)) 0 (by omega))
def rmUnpair (x a b base:ℕ):List z6:=
 let s:=base;let rem:=base+1;let cmp:=base+2;let sub:=base+3
 let thenP:=rmSeq (rmCopy rem a sub) (rmCopy s b sub)
 let elseP:=rmSeq (rmCopy s a sub) (rmSeq (rmSubTo rem s sub) (rmCopy rem b sub))
 rmSeq (rmSqrt x s sub)
  (rmSeq (rmSq s rem sub (sub+1) (sub+2))
   (rmSeq (rmCopy x cmp sub)
    (rmSeq (rmSubTo cmp rem sub)
     (rmSeq (rmClear rem)
      (rmSeq (rmMove cmp rem)
       (rmSeq (rmLt rem s cmp sub (sub+1))
        (rmSeq (rmIfZero cmp sub elseP thenP)
         (rmSeq (rmClear s) (rmSeq (rmClear rem) (rmClear cmp))))))))))
lemma z0F {x a b base:ℕ}
 (hxa:x ≠ a) (hxb:x ≠ b) (hab:a ≠ b)
 (hx:x < base) (ha:a < base) (hb:b < base)
 {f:ℕ → ℕ} (hscr:∀ r,base ≤ r → f r=0) :
 ze (rmUnpair x a b base) (0,f)
  ((rmUnpair x a b base).length,
   update (update f a (Nat.unpair (f x)).1) b (Nat.unpair (f x)).2):=by
 let s:=base;let rem:=base+1;let cmp:=base+2;let sub:=base+3
 set sv:=Nat.sqrt (f x)
 set rv:=f x - sv*sv
 have h1:=z33 (x:=x) (out:=s) (base:=sub) (by omega) (by omega) (by omega)
  (f:=f) (fun r hr=>hscr r (by omega))
 let f1:=update f s sv
 have h2:=z23 (a:=s) (out:=rem) (s1:=sub) (s2:=sub+1) (s3:=sub+2)
  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  (by omega) (by omega) (by omega) (f:=f1)
  (by simp [f1,show sub ≠ s by omega,hscr sub (by omega)])
  (by simp [f1,show sub+1 ≠ s by omega,hscr (sub+1) (by omega)])
  (by simp [f1,show sub+2 ≠ s by omega,hscr (sub+2) (by omega)])
 let f2:=update f1 rem (sv*sv)
 have h3:=zT (a:=x) (b:=cmp) (t:=sub) (by omega) (by omega) (by omega)
  (f:=f2) (by simp [f2,f1,show sub ≠ rem by omega,show sub ≠ s by omega,hscr sub (by omega)])
 let f3:=update f2 cmp (f x)
 have h4:=z1E (a:=cmp) (b:=rem) (t:=sub) (by omega) (by omega) (by omega)
  (f:=f3) (by simp [f3,f2,f1,show sub ≠ cmp by omega,show sub ≠ rem by omega,show sub ≠ s by omega,hscr sub (by omega)])
 have h4':ze (rmSubTo cmp rem sub) (0,f3)
  ((rmSubTo cmp rem sub).length,update f3 cmp rv):=by
  have:f3 cmp - f3 rem=rv:=by
   simp [f3,f2,f1,rv,sv,s,rem,cmp,show cmp ≠ rem by omega,show rem ≠ s by omega,show cmp ≠ s by omega,show x ≠ cmp by omega,show x ≠ rem by omega,show x ≠ s by omega]
  rwa [this] at h4
 have h5:=zm rem (update f3 cmp rv)
 have h6:=z0o (a:=cmp) (b:=rem) (by omega)
  (update (update f3 cmp rv) rem 0)
 let f6:=update (update f1 rem rv) cmp 0
 have h6_eq:update (update (update (update f3 cmp rv) rem 0) cmp 0)
  rem (update (update f3 cmp rv) rem 0 rem+update (update f3 cmp rv) rem 0 cmp)=f6:=by
  ext r;by_cases hr1:r=rem
  · subst hr1;simp [f6,f3,f2,f1,s,rem,cmp,show cmp ≠ rem by omega,show rem ≠ s by omega,show cmp ≠ s by omega]
  · by_cases hr2:r=cmp
    · subst hr2;simp [f6,f3,f2,f1,s,rem,cmp,hr1,show cmp ≠ rem by omega,show cmp ≠ s by omega]
    · simp [f6,f3,f2,f1,hr1,hr2]
 rw [h6_eq] at h6
 have h7:=z2x (a:=rem) (b:=s) (out:=cmp) (t1:=sub) (t2:=sub+1)
  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  (by omega) (by omega) (by omega) (f:=f6)
  (by simp [f6,f1,show sub ≠ cmp by omega,show sub ≠ rem by omega,show sub ≠ s by omega,hscr sub (by omega)])
  (by simp [f6,f1,show sub+1 ≠ cmp by omega,show sub+1 ≠ rem by omega,show sub+1 ≠ s by omega,hscr (sub+1) (by omega)])
 let cv:=if rv < sv then 1 else 0
 let f7:=update f6 cmp cv
 have h7':ze (rmLt rem s cmp sub (sub+1)) (0,f6) ((rmLt rem s cmp sub (sub+1)).length,f7):=by
  simpa [f7,cv,f6,f1,show rem ≠ cmp by omega,show s ≠ cmp by omega,show s ≠ rem by omega] using h7
 have hif:ze (rmIfZero cmp sub
  (rmSeq (rmCopy s a sub) (rmSeq (rmSubTo rem s sub) (rmCopy rem b sub)))
  (rmSeq (rmCopy rem a sub) (rmCopy s b sub))) (0,f7)
  ((rmIfZero cmp sub
   (rmSeq (rmCopy s a sub) (rmSeq (rmSubTo rem s sub) (rmCopy rem b sub)))
   (rmSeq (rmCopy rem a sub) (rmCopy s b sub))).length,
   update (update
    (update (update f7 rem (if rv < sv then rv else rv - sv))
     a (Nat.unpair (f x)).1) b (Nat.unpair (f x)).2) a (Nat.unpair (f x)).1):=by
  by_cases hlt:rv < sv
  · have hunp:Nat.unpair (f x)=(rv,sv):=by
     simp [Nat.unpair,sv,rv,hlt]
    have ht1:=zT (a:=rem) (b:=a) (t:=sub) (by omega) (by omega) (by omega)
     (f:=f7) (by simp [f7,f6,f1,show sub ≠ cmp by omega,show sub ≠ rem by omega,show sub ≠ s by omega,hscr sub (by omega)])
    have ht2:=zT (a:=s) (b:=b) (t:=sub) (by omega) (by omega) (by omega)
     (f:=update f7 a rv)
     (by simp [f7,f6,f1,show sub ≠ a by omega,show sub ≠ cmp by omega,show sub ≠ rem by omega,show sub ≠ s by omega,hscr sub (by omega)])
    have hbody:ze (rmSeq (rmCopy rem a sub) (rmCopy s b sub)) (0,f7)
     ((rmSeq (rmCopy rem a sub) (rmCopy s b sub)).length,update (update f7 a rv) b sv):=by
     have ht1':ze (rmCopy rem a sub) (0,f7) ((rmCopy rem a sub).length,update f7 a rv):=by
      have hval:f7 rem=rv:=by simp [f7,f6,f1,show rem ≠ cmp by omega]
      rwa [hval] at ht1
     have ht2':ze (rmCopy s b sub) (0,update f7 a rv)
      ((rmCopy s b sub).length,update (update f7 a rv) b sv):=by
      have hval:update f7 a rv s=sv:=by
       simp [f7,f6,f1,show s ≠ a by omega,show s ≠ cmp by omega,show s ≠ rem by omega]
      rwa [hval] at ht2
     exact z9 ht1' ht2'
    have heq:update (update f7 a rv) b sv =
     update (update
      (update (update f7 rem (if rv < sv then rv else rv - sv))
       a (Nat.unpair (f x)).1) b (Nat.unpair (f x)).2) a (Nat.unpair (f x)).1:=by
     ext r;rw [hunp,if_pos hlt]
     by_cases h1:r=a;· subst h1;simp [hab]
     · by_cases h2:r=b;· subst h2;simp [h1]
       · by_cases h3:r=rem;· subst h3;simp [f7,f6,f1,h1,h2,show rem ≠ cmp by omega]
         · simp [h1,h2,h3]
    rw [heq] at hbody
    exact z1e (by simp [f7,cv,hlt])
     (by simp [f7,f6,f1,show sub ≠ a by omega,show sub ≠ b by omega,
      show sub ≠ cmp by omega,show sub ≠ rem by omega,show sub ≠ s by omega,hscr sub (by omega)]) hbody
  · have hunp:Nat.unpair (f x)=(sv,rv - sv):=by
     simp [Nat.unpair,sv,rv,hlt]
    have he1:=zT (a:=s) (b:=a) (t:=sub) (by omega) (by omega) (by omega)
     (f:=f7) (by simp [f7,f6,f1,show sub ≠ cmp by omega,show sub ≠ rem by omega,show sub ≠ s by omega,hscr sub (by omega)])
    have he2:=z1E (a:=rem) (b:=s) (t:=sub) (by omega) (by omega) (by omega)
     (f:=update f7 a sv)
     (by simp [f7,f6,f1,show sub ≠ a by omega,show sub ≠ cmp by omega,show sub ≠ rem by omega,show sub ≠ s by omega,hscr sub (by omega)])
    have he3:=zT (a:=rem) (b:=b) (t:=sub) (by omega) (by omega) (by omega)
     (f:=update (update f7 a sv) rem (rv - sv))
     (by simp [f7,f6,f1,show sub ≠ a by omega,show sub ≠ cmp by omega,show sub ≠ rem by omega,show sub ≠ s by omega,hscr sub (by omega)])
    have he1':ze (rmCopy s a sub) (0,f7) ((rmCopy s a sub).length,update f7 a sv):=by
     have hval:f7 s=sv:=by simp [f7,f6,f1,show s ≠ cmp by omega,show s ≠ rem by omega]
     rwa [hval] at he1
    have he2':ze (rmSubTo rem s sub) (0,update f7 a sv)
     ((rmSubTo rem s sub).length,update (update f7 a sv) rem (rv - sv)):=by
     have hv1:update f7 a sv rem=rv:=by simp [f7,f6,f1,show rem ≠ a by omega,show rem ≠ cmp by omega]
     have hv2:update f7 a sv s=sv:=by simp [f7,f6,f1,show s ≠ a by omega,show s ≠ cmp by omega,show s ≠ rem by omega]
     rwa [hv1,hv2] at he2
    have he3':ze (rmCopy rem b sub) (0,update (update f7 a sv) rem (rv - sv))
     ((rmCopy rem b sub).length,update (update (update f7 a sv) rem (rv - sv)) b (rv - sv)):=by
     have hv:update (update f7 a sv) rem (rv - sv) rem=rv - sv:=by simp
     rwa [hv] at he3
    have hbody:=z9 he1' (z9 he2' he3')
    have heq:update (update (update f7 a sv) rem (rv - sv)) b (rv - sv) =
     update (update
      (update (update f7 rem (if rv < sv then rv else rv - sv))
       a (Nat.unpair (f x)).1) b (Nat.unpair (f x)).2) a (Nat.unpair (f x)).1:=by
     ext r;rw [hunp,if_neg hlt]
     have harem:a ≠ rem:=by omega
     by_cases h1:r=a;· subst h1;simp [hab,hab.symm,harem]
     · by_cases h2:r=b;· subst h2;simp [h1]
       · by_cases h3:r=rem;· subst h3;simp [f7,f6,f1,h1,h2]
         · simp [h1,h2,h3]
    rw [heq] at hbody
    exact z1l (by simp [f7,cv,hlt]) hbody
 let f8:=update (update
  (update (update f7 rem (if rv < sv then rv else rv - sv))
   a (Nat.unpair (f x)).1) b (Nat.unpair (f x)).2) a (Nat.unpair (f x)).1
 have hcl:=z9 (zm s f8)
  (z9 (zm rem _) (zm cmp _))
 have hcl_eq:update (update (update f8 s 0) rem 0) cmp 0 =
  update (update f a (Nat.unpair (f x)).1) b (Nat.unpair (f x)).2:=by
  ext r
  by_cases h1:r=cmp;· subst h1;simp [s,rem,cmp,show cmp ≠ b by omega,show cmp ≠ a by omega,hscr cmp (by omega)]
  · by_cases h2:r=rem;· subst h2;simp [s,rem,cmp,h1,show rem ≠ b by omega,show rem ≠ a by omega,hscr rem (by omega)]
    · by_cases h3:r=s;· subst h3;simp [s,rem,cmp,h1,h2,show s ≠ b by omega,show s ≠ a by omega,hscr s (by omega)]
      · by_cases h4:r=b;· subst h4;simp [f8,f7,f6,f1,s,rem,cmp,h1,h2,h3,hab.symm]
        · by_cases h5:r=a;· subst h5;simp [f8,f7,f6,f1,s,rem,cmp,h1,h2,h3,h4]
          · simp [f8,f7,f6,f1,s,rem,cmp,h1,h2,h3,h4,h5]
 rw [hcl_eq] at hcl
 exact z9 h1 (z9 (by simpa [f1,f2] using h2)
  (z9 (by simpa [f1,f2,f3,show x ≠ rem by omega,show x ≠ s by omega] using h3)
   (z9 h4' (z9 h5 (z9 h6 (z9 h7' (z9 hif hcl)))))))
end RMCombinators
section CompileCode
lemma zP (p:List z6):2 ≤ rmMaxReg p:=by
 simp only[rmMaxReg]
 have h:∀ (l:List z6) (m:ℕ),m ≤ l.foldl
  (fun a i=>max a (match i with | .inl (r,_)=>r+1 | .inr (r,_,_)=>r+1)) m:=by
  intro l;induction l with
  | nil=>intro m;exact le_rfl
  | cons x xs ih=>intro m;exact le_trans (Nat.le_max_left _ _) (ih _)
 exact h p 2
lemma z1V {p:List z6} {i:ℕ} (hi:i < p.length) :
 (match p[i] with | .inl (r,_)=>r | .inr (r,_,_)=>r) < rmMaxReg p:=by
 simp only[rmMaxReg]
 have hmem:p[i] ∈ p:=List.getElem_mem hi
 have h:∀ (l:List z6) (m:ℕ),∀ x ∈ l,
  (match x with | .inl (r,_)=>r+1 | .inr (r,_,_)=>r+1) ≤
  l.foldl (fun a i=>max a (match i with | .inl (r,_)=>r+1 | .inr (r,_,_)=>r+1)) m:=by
  intro l;induction l with
  | nil=>intro _ _ hx;simp at hx
  | cons y ys ih =>
   intro m x hx
   simp only[List.mem_cons] at hx
   rcases hx with rfl | hx'
   · have hmono:∀ (l':List z6) (a:ℕ),a ≤ l'.foldl
      (fun a i=>max a (match i with | .inl (r,_)=>r+1 | .inr (r,_,_)=>r+1)) a:=by
      intro l';induction l' with
      | nil=>intro _;exact le_rfl
      | cons z zs ihz=>intro a;exact le_trans (Nat.le_max_left _ _) (ihz _)
     exact le_trans (Nat.le_max_right _ _) (hmono ys _)
   · exact ih _ x hx'
 have:=h p 2 p[i] hmem
 cases hp:p[i] <;> simp [hp] at this ⊢ <;> omega
lemma z3b {p:List z6} {m:ℕ} (hm:2 ≤ m)
 (h:∀ x ∈ p,(match x with | .inl (r,_)=>r+1 | .inr (r,_,_)=>r+1) ≤ m) :
 rmMaxReg p ≤ m:=by
 simp only[rmMaxReg]
 have hfold:∀ (l:List z6) (a:ℕ),a ≤ m →
  (∀ x ∈ l,(match x with | .inl (r,_)=>r+1 | .inr (r,_,_)=>r+1) ≤ m) →
  l.foldl (fun a i=>max a (match i with | .inl (r,_)=>r+1 | .inr (r,_,_)=>r+1)) a ≤ m:=by
  intro l;induction l with
  | nil=>intro a ha _;exact ha
  | cons x xs ih =>
   intro a ha hl
   exact ih _ (max_le ha (hl x (by simp))) (fun y hy=>hl y (by simp [hy]))
 exact hfold p 2 hm h
def rmReachN (prog:List z6):ℕ → ℕ × (ℕ → ℕ) → ℕ × (ℕ → ℕ) → Prop
 | 0,x,y=>x=y
 | n+1,x,y=>∃ m,rmStep prog x m ∧ rmReachN prog n m y
lemma rmReachN_iff {prog:List z6} {x y:ℕ × (ℕ → ℕ)} :
 ze prog x y ↔ ∃ n,rmReachN prog n x y:=by
 constructor
 · intro h
   induction h using ReflTransGen.head_induction_on with
   | refl=>exact ⟨0,rfl⟩
   | head hs _ ih=>obtain ⟨n,hn⟩:=ih;exact ⟨n+1,_,hs,hn⟩
 · rintro ⟨n,hn⟩
   induction n generalizing x with
   | zero=>exact hn ▸ ReflTransGen.refl
   | succ n ih=>obtain ⟨m,hs,hm⟩:=hn;exact ReflTransGen.head hs (ih hm)
lemma rmReachN_skip {prog:List z6} {k n:ℕ} {x y z:ℕ × (ℕ → ℕ)}
 (h1:rmReachN prog k x y) (h2:rmReachN prog n x z) (hz:prog.length ≤ z.1) :
 k ≤ n ∧ rmReachN prog (n - k) y z:=by
 induction k generalizing n x with
 | zero=>simp [rmReachN] at h1;subst h1;exact ⟨Nat.zero_le n,h2⟩
 | succ k ih =>
  obtain ⟨m1,hs1,hm1⟩:=h1
  cases n with
  | zero=>simp [rmReachN] at h2;subst h2;exact absurd (z0C hs1) (by omega)
  | succ n =>
   obtain ⟨m2,hs2,hm2⟩:=h2
   have:=z0w hs1 hs2;subst this
   obtain ⟨hle,hrest⟩:=ih hm1 hm2
   exact ⟨Nat.succ_le_succ hle,by simpa [Nat.succ_sub_succ] using hrest⟩
lemma z2y {prog:List z6} (hwf:rmWellFormed prog) {s t:ℕ × (ℕ → ℕ)}
 (h:rmStep prog s t):t.1 ≤ prog.length:=by
 have hs:=z0C h
 have hwi:=hwf prog[s.1] (List.getElem_mem hs)
 simp only[rmStep,show prog[s.1]?=some prog[s.1] by simp [hs]] at h
 cases hp:prog[s.1] with
 | inl rq=>simp [hp] at h hwi;subst h;exact hwi
 | inr rqq =>
  simp [hp] at h hwi
  by_cases h0:s.2 rqq.1=0 <;> simp [h0] at h <;> subst h
  · exact hwi.1
  · exact hwi.2
lemma zY {p1 p2:List z6} {f1 f3:ℕ → ℕ}
 (hwf1:rmWellFormed p1)
 (h:ze (rmSeq p1 p2) (0,f1) ((rmSeq p1 p2).length,f3)) :
 ∃ f2:ℕ → ℕ,ze p1 (0,f1) (p1.length,f2) ∧ ze p2 (0,f2) (p2.length,f3):=by
 have h1:∀ {a b:ℕ × (ℕ → ℕ)},ze (rmSeq p1 p2) a b →
  a.1 < p1.length →
  (ze p1 a b ∧ b.1 ≤ p1.length) ∨
  (∃ f2,ze p1 a (p1.length,f2) ∧ ze (rmSeq p1 p2) (p1.length,f2) b):=by
  intro a b hab
  induction hab with
  | refl=>intro ha;left;exact ⟨ReflTransGen.refl,ha.le⟩
  | @tail x y _ hxy ih =>
   intro ha
   rcases ih ha with ⟨hpx,hxle⟩ | ⟨f2,hp,hrest⟩
   · by_cases hlt:x.1 < p1.length
     · have hget:(rmSeq p1 p2)[x.1]?=p1[x.1]?:=by
        simp only[rmSeq];rw [List.getElem?_append_left hlt]
       have hstep1:rmStep p1 x y:=by simpa [rmStep,hget] using hxy
       left;exact ⟨hpx.tail hstep1,z2y hwf1 hstep1⟩
     · have hxeq:x.1=p1.length:=by omega
       right;exact ⟨x.2,hxeq ▸ hpx,ReflTransGen.single (hxeq ▸ hxy)⟩
   · right;exact ⟨f2,hp,hrest.tail hxy⟩
 have h2:∀ {a b:ℕ × (ℕ → ℕ)},ze (rmSeq p1 p2) a b →
  p1.length ≤ a.1 →
  ze p2 (a.1 - p1.length,a.2) (b.1 - p1.length,b.2) ∧ p1.length ≤ b.1:=by
  intro a b hab
  induction hab with
  | refl=>intro ha;exact ⟨ReflTransGen.refl,ha⟩
  | @tail x y _ hxy ih =>
   intro ha;obtain ⟨hp,hxge⟩:=ih ha
   have hget:(rmSeq p1 p2)[x.1]?=(p2[x.1 - p1.length]?).map (rmShiftPC p1.length):=by
    simp only[rmSeq];rw [List.getElem?_append_right hxge];simp
   simp only[rmStep,hget] at hxy
   cases hq:p2[x.1 - p1.length]? with
   | none=>simp [hq] at hxy
   | some ins =>
    simp [hq] at hxy
    cases ins with
    | inl rq=>simp [rmShiftPC] at hxy;subst hxy;exact ⟨hp.tail (by simp [rmStep,hq]),by omega⟩
    | inr rqq =>
     simp [rmShiftPC] at hxy
     by_cases hr:x.2 rqq.1=0 <;> simp [hr] at hxy <;> subst hxy <;>
      exact ⟨hp.tail (by simp [rmStep,hq,hr]),by omega⟩
 by_cases h0:p1.length=0
 · refine ⟨f1,by rw [h0];exact ReflTransGen.refl,?_⟩
   simpa [rmSeq_length,h0] using (h2 h (by omega)).1
 · rcases h1 h (by omega) with ⟨hp1,hle⟩ | ⟨f2,hp1,hrest⟩
   · rw [rmSeq_length] at hle
     have hp2:p2.length=0:=by omega
     refine ⟨f3,by rwa [show p1.length=(rmSeq p1 p2).length by simp [hp2]],
      by rw [hp2];exact ReflTransGen.refl⟩
   · exact ⟨f2,hp1,by simpa [rmSeq_length] using (h2 hrest le_rfl).1⟩
def zg:Nat.Partrec.Code → List z6
 | .zero=>rmClear 1
 | .succ=>rmSeq (rmCopy 0 1 2) [.inl (1,1)]
 | .left=>rmSeq (rmUnpair 0 1 2 3) (rmClear 2)
 | .right=>rmSeq (rmUnpair 0 2 1 3) (rmClear 2)
 | .pair cf cg =>
  let pf:=zg cf;let pg:=zg cg
  let rf:=rmMaxReg pf;let rg:=rmMaxReg pg
  let df:=2;let dg:=2+rf;let base:=dg+rg
  rmSeq (rmCopy 0 df base)
   (rmSeq (pf.map (rmShiftReg df))
    (rmSeq (rmCopy 0 dg base)
     (rmSeq (pg.map (rmShiftReg dg))
      (rmSeq (rmPair (df+1) (dg+1) 1 base)
       (rmSeq (rmClear df)
        (rmSeq (rmClear (df+1)) (rmSeq (rmClear dg) (rmClear (dg+1)))))))))
 | .comp cf cg =>
  let pf:=zg cf;let pg:=zg cg
  let rg:=rmMaxReg pg;let dg:=2;let df:=2+rg;let base:=df+rmMaxReg pf
  rmSeq (rmCopy 0 dg base)
   (rmSeq (pg.map (rmShiftReg dg))
    (rmSeq (rmCopy (dg+1) df base)
     (rmSeq (pf.map (rmShiftReg df))
      (rmSeq (rmClear 1)
       (rmSeq (rmMove (df+1) 1)
        (rmSeq (rmClear dg) (rmSeq (rmClear (dg+1)) (rmClear df))))))))
 | .prec cf cg =>
  let pf:=zg cf;let pg:=zg cg
  let s_a:=2;let s_n:=3;let s_i:=4;let s_acc:=5
  let df:=6;let dg:=6+rmMaxReg pf;let tmp:=dg+rmMaxReg pg;let base:=tmp+1
  let body:=
   rmSeq (rmPair s_i s_acc tmp base)
    (rmSeq (rmPair s_a tmp dg base)
     (rmSeq (rmClear tmp)
      (rmSeq (pg.map (rmShiftReg dg))
       (rmSeq (rmClear s_acc)
        (rmSeq (rmMove (dg+1) s_acc)
         (rmSeq (rmClear dg) [.inl (s_i,1)]))))))
  let loop:=[.inr (s_n,body.length+2,1)]++body.map (rmShiftPC 1)++[.inr (tmp,0,0)]
  rmSeq (rmUnpair 0 s_a s_n base)
   (rmSeq (rmCopy s_a df base)
    (rmSeq (pf.map (rmShiftReg df))
     (rmSeq (rmMove (df+1) s_acc)
      (rmSeq (rmClear df)
       (rmSeq loop
        (rmSeq (rmClear 1)
         (rmSeq (rmMove s_acc 1) (rmSeq (rmClear s_a) (rmClear s_i)))))))))
 | .rfind' cf =>
  let pf:=zg cf
  let s_a:=2;let s_m:=3;let s_k:=4;let s_km:=5
  let df:=6;let tmp:=6+rmMaxReg pf;let base:=tmp+1
  let body:=
   rmSeq (rmAddTo s_k s_km tmp)
    (rmSeq (rmAddTo s_m s_km tmp)
     (rmSeq (rmPair s_a s_km df base)
      (rmSeq (rmClear s_km)
       (rmSeq (pf.map (rmShiftReg df))
        (rmClear df)))))
  let loop:=body++[.inr (df+1,body.length+3,body.length+1),
   .inr (df+1,body.length+2,body.length+1),
   .inl (s_k,0)]
  rmSeq (rmUnpair 0 s_a s_m base)
   (rmSeq loop
    (rmSeq (rmClear 1)
     (rmSeq (rmMove s_k 1) (rmSeq (rmMove s_m 1) (rmClear s_a)))))
lemma z01 {p:List z6} {d x y:ℕ} {f:ℕ → ℕ}
 (hspec:∀ (g:ℕ → ℕ),g 0=x → (∀ r,1 ≤ r → g r=0) →
  ze p (0,g) (p.length,update g 1 y))
 (hfd:f d=x) (hfz:∀ r,d+1 ≤ r → r < d+rmMaxReg p → f r=0) :
 ze (p.map (rmShiftReg d)) (0,f) (p.length,update f (d+1) y):=by
 let g:ℕ → ℕ:=fun r=>if r < rmMaxReg p then f (r+d) else 0
 have hg0:g 0=x:=by simp [g,show 0 < rmMaxReg p by have:=zP p;omega,hfd]
 have hgz:∀ r,1 ≤ r → g r=0:=by
  intro r hr;simp only[g];split_ifs with hlt
  · exact hfz (r+d) (by omega) (by omega)
  · rfl
 have hrun:=hspec g hg0 hgz
 have hcongr:∀ {a b:ℕ × (ℕ → ℕ)},ze p a b →
  ∀ h:ℕ → ℕ,(∀ r < rmMaxReg p,h r=a.2 r) →
  ∃ h',ze p (a.1,h) (b.1,h') ∧ (∀ r < rmMaxReg p,h' r=b.2 r) ∧
   (∀ r,rmMaxReg p ≤ r → h' r=h r):=by
  intro a b hab
  induction hab with
  | refl=>intro h hh;exact ⟨h,ReflTransGen.refl,hh,fun _ _=>rfl⟩
  | @tail u v _ huv ih =>
   intro h hh;obtain ⟨h',hpath,hagree,hpres⟩:=ih h hh
   have hu:=z0C huv;have hlt:=z1V hu
   simp only[rmStep] at huv
   have hget:p[u.1]?=some p[u.1]:=by simp [hu]
   rw [hget] at huv
   cases hp:p[u.1] with
   | inl rq =>
    simp [hp] at huv hlt;subst huv
    refine ⟨update h' rq.1 (h' rq.1+1),hpath.tail (by simp [rmStep,hget,hp]),?_,?_⟩
    · intro r hr;by_cases he:r=rq.1
      · subst he;simp [hagree rq.1 hlt]
      · simp [he,hagree r hr]
    · intro r hr;rw [update_of_ne (by omega),hpres r hr]
   | inr rqq =>
    simp [hp] at huv hlt
    have heq_r:h' rqq.1=u.2 rqq.1:=hagree rqq.1 hlt
    by_cases h0:u.2 rqq.1=0
    · simp [h0] at huv;subst huv
      exact ⟨h',hpath.tail (by simp [rmStep,hget,hp,heq_r,h0]),hagree,hpres⟩
    · simp [h0] at huv;subst huv
      refine ⟨update h' rqq.1 (h' rqq.1 - 1),
       hpath.tail (by simp [rmStep,hget,hp,heq_r,h0]),?_,?_⟩
      · intro r hr;by_cases he:r=rqq.1
        · subst he;simp [heq_r]
        · simp [he,hagree r hr]
      · intro r hr;rw [update_of_ne (by omega),hpres r hr]
 obtain ⟨h',hr',hag,hpr⟩:=hcongr hrun (fun r=>f (r+d)) (fun r hr=>by simp [g,hr])
 have hsh:=z2p d hr'
 have heq:(fun r=>if r < d then f r else h' (r - d))=update f (d+1) y:=by
  ext r;by_cases h1:r < d
  · simp [h1,show r ≠ d+1 by omega]
  · by_cases h2:r - d < rmMaxReg p
    · rw [if_neg h1,hag (r - d) h2]
      by_cases h3:r=d+1
      · subst h3;simp
      · simp [update_of_ne h3,update_of_ne (show r - d ≠ 1 by omega),g,h2,
         Nat.sub_add_cancel (Nat.le_of_not_lt h1)]
    · rw [if_neg h1,hpr (r - d) (by omega),Nat.sub_add_cancel (by omega)]
      rw [update_of_ne (show r ≠ d+1 by have:=zP p;omega)]
 rwa [heq] at hsh
lemma z02 {p:List z6} {d:ℕ} {f g:ℕ → ℕ}
 (hfz:∀ r,d+1 ≤ r → r < d+rmMaxReg p → f r=0)
 (hrun:ze (p.map (rmShiftReg d)) (0,f) (p.length,g)) :
 ∃ h1:ℕ → ℕ,ze p (0,fun r=>if r=0 then f d else 0) (p.length,h1):=by
 have hunshift:∀ {a b:ℕ × (ℕ → ℕ)},ze (p.map (rmShiftReg d)) a b →
  ze p (a.1,fun r=>a.2 (r+d)) (b.1,fun r=>b.2 (r+d)):=by
  intro a b hab
  induction hab with
  | refl=>exact ReflTransGen.refl
  | @tail x y _ hxy ih =>
   have hx:x.1 < p.length:=by have:=z0C hxy;simpa using this
   simp only[rmStep,show (p.map (rmShiftReg d))[x.1]?=some (rmShiftReg d p[x.1]) by simp [hx]] at hxy
   refine ih.tail ?_
   simp only[rmStep,show p[x.1]?=some p[x.1] by simp [hx]]
   cases hp:p[x.1] with
   | inl rq =>
    simp [hp,rmShiftReg] at hxy ⊢
    refine ⟨congr_arg Prod.fst hxy,funext fun r=>?_⟩
    have hs:=congr_fun (congr_arg Prod.snd hxy) (r+d);dsimp only at hs ⊢;rw [hs]
    by_cases hr:r=rq.1
    · subst hr;simp
    · simp [hr,show r+d ≠ rq.1+d by omega]
   | inr rqq =>
    simp [hp,rmShiftReg] at hxy ⊢
    by_cases h0:x.2 (rqq.1+d)=0
    · simp [h0] at hxy ⊢;exact ⟨congr_arg Prod.fst hxy,funext fun r=>congr_fun (congr_arg Prod.snd hxy) (r+d)⟩
    · simp [h0] at hxy ⊢
      refine ⟨congr_arg Prod.fst hxy,funext fun r=>?_⟩
      have hs:=congr_fun (congr_arg Prod.snd hxy) (r+d);dsimp only at hs ⊢;rw [hs]
      by_cases hr:r=rqq.1
      · subst hr;simp
      · simp [hr,show r+d ≠ rqq.1+d by omega]
 have hraw:=hunshift hrun
 have hcongr:∀ {a b:ℕ × (ℕ → ℕ)},ze p a b →
  ∀ h:ℕ → ℕ,(∀ r < rmMaxReg p,h r=a.2 r) →
  ∃ h',ze p (a.1,h) (b.1,h') ∧ (∀ r < rmMaxReg p,h' r=b.2 r):=by
  intro a b hab
  induction hab with
  | refl=>intro h hh;exact ⟨h,ReflTransGen.refl,hh⟩
  | @tail u v _ huv ih =>
   intro h hh;obtain ⟨h',hpath,hagree⟩:=ih h hh
   have hu:=z0C huv;have hlt:=z1V hu
   have hget:p[u.1]?=some p[u.1]:=by simp [hu]
   simp only[rmStep,hget] at huv
   cases hp:p[u.1] with
   | inl rq =>
    simp [hp] at huv hlt;subst huv
    refine ⟨update h' rq.1 (h' rq.1+1),hpath.tail (by simp [rmStep,hget,hp]),?_⟩
    intro r hr;by_cases he:r=rq.1
    · subst he;simp [hagree rq.1 hlt]
    · simp [he,hagree r hr]
   | inr rqq =>
    simp [hp] at huv hlt
    have heq_r:h' rqq.1=u.2 rqq.1:=hagree rqq.1 hlt
    by_cases h0:u.2 rqq.1=0
    · simp [h0] at huv;subst huv
      exact ⟨h',hpath.tail (by simp [rmStep,hget,hp,heq_r,h0]),hagree⟩
    · simp [h0] at huv;subst huv
      refine ⟨update h' rqq.1 (h' rqq.1 - 1),
       hpath.tail (by simp [rmStep,hget,hp,heq_r,h0]),?_⟩
      intro r hr;by_cases he:r=rqq.1
      · subst he;simp [heq_r]
      · simp [he,hagree r hr]
 obtain ⟨h1,hr1,_⟩:=hcongr hraw (fun r=>if r=0 then f d else 0) (fun r hr=>by
  by_cases h0:r=0
  · subst h0;simp
  · simp [h0,hfz (r+d) (by omega) (by omega)])
 exact ⟨h1,hr1⟩
lemma z1 {p1 p2:List z6} (h1:rmWellFormed p1) (h2:rmWellFormed p2) :
 rmWellFormed (rmSeq p1 p2):=by
 intro ins hmem
 simp only[rmSeq,List.mem_append,List.mem_map] at hmem
 rcases hmem with hm | ⟨x,hx,rfl⟩
 · have:=h1 ins hm;cases ins <;> simp at this ⊢ <;> omega
 · have:=h2 x hx;cases x <;> simp [rmShiftPC] at this ⊢ <;> omega
lemma zo {p:List z6} (d:ℕ) (h:rmWellFormed p) :
 rmWellFormed (p.map (rmShiftReg d)):=by
 intro ins hmem
 simp only[List.mem_map] at hmem
 obtain ⟨x,hx,rfl⟩:=hmem
 have:=h x hx;cases x <;> simp [rmShiftReg] at this ⊢ <;> exact this
lemma z0N {r z:ℕ} {pT pE:List z6}
 (hT:rmWellFormed pT) (hE:rmWellFormed pE):rmWellFormed (rmIfZero r z pT pE):=by
 intro ins hmem
 simp only[rmIfZero,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
  List.mem_map] at hmem
 rcases hmem with (((rfl | rfl) | ⟨x,hx,rfl⟩) | rfl) | ⟨x,hx,rfl⟩
 · simp [rmIfZero_length]
 · simp [rmIfZero_length]
 · have:=hE x hx;cases x <;> simp [rmShiftPC,rmIfZero_length] at this ⊢ <;> omega
 · simp [rmIfZero_length];omega
 · have:=hT x hx;cases x <;> simp [rmShiftPC,rmIfZero_length] at this ⊢ <;> omega
lemma z7 (r:ℕ):rmWellFormed (rmClear r):=by
 intro ins h;simp [rmClear] at h;subst h;simp [rmClear]
lemma zJ (a b:ℕ):rmWellFormed (rmMove a b):=by
 intro ins h;simp [rmMove] at h;rcases h with rfl | rfl <;> simp [rmMove]
lemma zM (a b t:ℕ):rmWellFormed (rmAddTo a b t):=
 z1 (by intro ins h;simp at h;rcases h with rfl | rfl | rfl <;> simp)
  (zJ t a)
lemma zG (a b t:ℕ):rmWellFormed (rmCopy a b t):=
 z1 (z7 b) (zM a b t)
lemma z2m (a b o t1 t2:ℕ):rmWellFormed (rmMul a b o t1 t2):=by
 refine z1 (z7 o) (z1 ?_ (zJ t1 a))
 intro ins h
 simp only[List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at h
 rcases h with ((rfl | rfl) | ⟨x,hx,rfl⟩) | rfl
 · simp
 · simp
 · have:=zM b o t2 x hx;cases x <;> simp [rmShiftPC] at this ⊢ <;> omega
 · simp
lemma z0W (a b t:ℕ):rmWellFormed (rmSubTo a b t):=
 z1 (by intro ins h;simp at h;rcases h with rfl | rfl | rfl <;> simp)
  (zJ t b)
lemma z1a (a b o t1 t2:ℕ):rmWellFormed (rmLt a b o t1 t2):=
 z1 (zG b t1 t2)
  (z1 (z0W t1 a t2)
   (z1 (z7 o)
    (z1 (z0N (by intro _ h;simp at h)
     (by intro ins h;simp at h;subst h;simp)) (z7 t1))))
lemma z0U (a o s1 s2 s3:ℕ):rmWellFormed (rmSq a o s1 s2 s3):=
 z1 (zG a s1 s3)
  (z1 (z2m a s1 o s2 s3) (z7 s1))
lemma zU (a b o base:ℕ):rmWellFormed (rmPair a b o base):=
 z1 (z1a a b base (base+1) (base+2))
  (z1 (z0N
   (z1 (z0U a o (base+1) (base+2) (base+3))
    (z1 (zM a o (base+1)) (zM b o (base+1))))
   (z1 (z0U b o (base+1) (base+2) (base+3))
    (zM a o (base+1))))
   (z7 base))
lemma z2a (x o base:ℕ):rmWellFormed (rmSqrt x o base):=by
 refine z1 (z7 o) ?_
 intro ins h
 simp only[List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
 have hbody:rmWellFormed
  (rmSeq (rmCopy o base (base+3))
   (rmSeq [.inl (base,1)]
    (rmSeq (rmSq base (base+1) (base+3) (base+4) (base+5))
     (rmSeq (rmLt x (base+1) (base+2) (base+3) (base+4))
      (rmSeq (rmClear base) (rmClear (base+1))))))):=
  z1 (zG _ _ _)
   (z1 (by intro i hi;simp at hi;subst hi;simp)
    (z1 (z0U _ _ _ _ _)
     (z1 (z1a _ _ _ _ _)
      (z1 (z7 _) (z7 _)))))
 rcases h with hb | rfl | rfl
 · have:=hbody ins hb;cases ins <;> simp at this ⊢ <;> omega
 · simp
 · simp
lemma z0x (x a b base:ℕ):rmWellFormed (rmUnpair x a b base):=by
 refine z1 (z2a _ _ _)
  (z1 (z0U _ _ _ _ _)
   (z1 (zG _ _ _)
    (z1 (z0W _ _ _)
     (z1 (z7 _)
      (z1 (zJ _ _)
       (z1 (z1a _ _ _ _ _)
        (z1 (z0N
         (z1 (zG _ _ _)
          (z1 (z0W _ _ _) (zG _ _ _)))
         (z1 (zG _ _ _) (zG _ _ _)))
         (z1 (z7 _)
          (z1 (z7 _) (z7 _))))))))))
lemma zt (c:Nat.Partrec.Code):rmWellFormed (zg c):=by
 induction c with
 | zero=>exact z7 1
 | succ=>exact z1 (zG 0 1 2) (by intro i hi;simp at hi;subst hi;simp)
 | left=>exact z1 (z0x 0 1 2 3) (z7 2)
 | right=>exact z1 (z0x 0 2 1 3) (z7 2)
 | pair cf cg ihf ihg =>
  exact z1 (zG _ _ _)
   (z1 (zo _ ihf)
    (z1 (zG _ _ _)
     (z1 (zo _ ihg)
      (z1 (zU _ _ _ _)
       (z1 (z7 _)
        (z1 (z7 _)
         (z1 (z7 _) (z7 _))))))))
 | comp cf cg ihf ihg =>
  exact z1 (zG _ _ _)
   (z1 (zo _ ihg)
    (z1 (zG _ _ _)
     (z1 (zo _ ihf)
      (z1 (z7 _)
       (z1 (zJ _ _)
        (z1 (z7 _)
         (z1 (z7 _) (z7 _))))))))
 | prec cf cg ihf ihg =>
  refine z1 (z0x _ _ _ _)
   (z1 (zG _ _ _)
    (z1 (zo _ ihf)
     (z1 (zJ _ _)
      (z1 (z7 _)
       (z1 ?_
        (z1 (z7 _)
         (z1 (zJ _ _)
          (z1 (z7 _) (z7 _)))))))))
  have h41:rmWellFormed [.inl (4,1)]:=by
   intro i hi;rcases List.mem_singleton.mp hi with rfl;exact le_rfl
  let pf:=zg cf;let pg:=zg cg
  let df:=6;let dg:=6+rmMaxReg pf;let tmp:=dg+rmMaxReg pg;let base:=tmp+1
  have hbody:rmWellFormed
   (rmSeq (rmPair 4 5 tmp base)
    (rmSeq (rmPair 2 tmp dg base)
     (rmSeq (rmClear tmp)
      (rmSeq (pg.map (rmShiftReg dg))
       (rmSeq (rmClear 5)
        (rmSeq (rmMove (dg+1) 5)
         (rmSeq (rmClear dg) [.inl (4,1)]))))))):=
   z1 (zU _ _ _ _)
    (z1 (zU _ _ _ _)
     (z1 (z7 _)
      (z1 (zo _ ihg)
       (z1 (z7 _)
        (z1 (zJ _ _)
         (z1 (z7 _) h41))))))
  dsimp only[pf,pg,df,dg,tmp,base] at hbody
  intro ins hmem
  simp only[List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at hmem
  rcases hmem with (rfl | ⟨x,hx,rfl⟩) | rfl
  · simp
  · have:=hbody x hx;cases x <;> simp [rmShiftPC] at this ⊢ <;> omega
  · simp
 | rfind' cf ihf =>
  refine z1 (z0x _ _ _ _)
   (z1 ?_
    (z1 (z7 _)
     (z1 (zJ _ _)
      (z1 (zJ _ _) (z7 _)))))
  let pf:=zg cf;let df:=6;let tmp:=6+rmMaxReg pf;let base:=tmp+1
  have hbody:rmWellFormed
   (rmSeq (rmAddTo 4 5 tmp)
    (rmSeq (rmAddTo 3 5 tmp)
     (rmSeq (rmPair 2 5 df base)
      (rmSeq (rmClear 5)
       (rmSeq (pf.map (rmShiftReg df)) (rmClear df)))))):=
   z1 (zM _ _ _)
    (z1 (zM _ _ _)
     (z1 (zU _ _ _ _)
      (z1 (z7 _)
       (z1 (zo _ ihf) (z7 _)))))
  dsimp only[pf,df,tmp,base] at hbody
  intro ins hmem
  simp only[List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with hb | rfl | rfl | rfl
  · have:=hbody ins hb;cases ins <;> simp at this ⊢ <;> omega
  · simp
  · simp
  · simp
def precLoop (cg:Nat.Partrec.Code) (a:ℕ):ℕ → ℕ → ℕ → Part ℕ
 | 0,_,acc=>Part.some acc
 | k+1,i,acc=>cg.eval (Nat.pair a (Nat.pair i acc)) >>= fun v=>precLoop cg a k (i+1) v
lemma z25 (cg:Nat.Partrec.Code) (a k i acc:ℕ) :
 precLoop cg a (k+1) i acc =
  precLoop cg a k i acc >>= fun v=>cg.eval (Nat.pair a (Nat.pair (i+k) v)):=by
 induction k generalizing i acc with
 | zero=>simp [precLoop]
 | succ k ih =>
  conv_lhs=>rw [precLoop]
  simp only[Part.bind_eq_bind,Part.bind_assoc]
  refine Part.ext fun w=>?_
  simp only[Part.mem_bind_iff]
  constructor
  · rintro ⟨v,hv,hw⟩
    have h:=ih (i+1) v;rw [show i+1+k=i+(k+1) by omega] at h
    rw [h] at hw;change w ∈ Part.bind _ _ at hw;rw [Part.mem_bind_iff] at hw
    obtain ⟨u,hu,hwu⟩:=hw
    exact ⟨u,by simp only[precLoop,Part.bind_eq_bind,Part.mem_bind_iff];exact ⟨v,hv,hu⟩,hwu⟩
  · rintro ⟨u,hu0,hwu⟩
    simp only[precLoop,Part.bind_eq_bind,Part.mem_bind_iff] at hu0
    obtain ⟨v,hv,hu⟩:=hu0
    refine ⟨v,hv,?_⟩
    have h:=ih (i+1) v;rw [show i+1+k=i+(k+1) by omega] at h
    rw [h];change w ∈ Part.bind _ _;rw [Part.mem_bind_iff];exact ⟨u,hu,hwu⟩
lemma z3F (cg:Nat.Partrec.Code) (a k i acc:ℕ) :
 precLoop cg a k i acc =
  k.rec (Part.some acc) fun j IH=>IH >>= fun v=>cg.eval (Nat.pair a (Nat.pair (i+j) v)):=by
 induction k with
 | zero=>rfl
 | succ k ih=>rw [z25,ih]
private lemma z3H {p:List z6} {a b:ℕ × (ℕ → ℕ)} (h:rmStep p a b) :
 ze p a b:=ReflTransGen.single h
private lemma rmReach_head {p:List z6} {a b c:ℕ × (ℕ → ℕ)}
 (h1:rmStep p a b) (h2:ze p b c):ze p a c:=ReflTransGen.head h1 h2
private def CodeSpec (c:Nat.Partrec.Code):Prop:=
 (∀ x y (f:ℕ → ℕ),f 0=x → (∀ r,1 ≤ r → f r=0) →
  y ∈ c.eval x → ze (zg c) (0,f) ((zg c).length,update f 1 y)) ∧
 (∀ x (f g:ℕ → ℕ),f 0=x → (∀ r,1 ≤ r → f r=0) →
  ze (zg c) (0,f) ((zg c).length,g) →
  ∃ y ∈ c.eval x,g=update f 1 y)
private lemma z1F (cf cg:Nat.Partrec.Code) (ihf:CodeSpec cf) (ihg:CodeSpec cg) :
 CodeSpec (.pair cf cg):=by
 have hfwd:∀ x y (f:ℕ → ℕ),f 0=x → (∀ r,1 ≤ r → f r=0) →
  y ∈ (Nat.Partrec.Code.pair cf cg).eval x →
  ze (zg (.pair cf cg)) (0,f) ((zg (.pair cf cg)).length,update f 1 y):=by
  intro x y f hf0 hfz hy
  change y ∈ (cf.eval x).bind (fun yf=>(cg.eval x).map (Nat.pair yf)) at hy
  simp only[Part.mem_bind_iff,Part.mem_map_iff] at hy
  obtain ⟨yf,hyf,yg,hyg,rfl⟩:=hy
  let pf:=zg cf;let pg:=zg cg
  let rf:=rmMaxReg pf;let rg:=rmMaxReg pg
  let df:=2;let dg:=2+rf;let base:=dg+rg
  have hrf:=zP pf;have hrg:=zP pg
  have h1:=zT (a:=0) (b:=df) (t:=base) (by omega) (by omega) (by omega) (f:=f) (hfz base (by omega))
  have h2:=z01 (p:=pf) (d:=df) (x:=x) (y:=yf) (fun g hg0 hgz=>ihf.1 x yf g hg0 hgz hyf)
   (f:=update f df x) (by simp) (fun r hr1 hr2=>by simp [show r ≠ df by omega,hfz r (by omega)])
  let f2:=update (update f df x) (df+1) yf
  have h3:=zT (a:=0) (b:=dg) (t:=base) (by omega) (by omega) (by omega)
   (f:=f2) (by simp [f2,show base ≠ df+1 by omega,show base ≠ df by omega,hfz base (by omega)])
  have h4:=z01 (p:=pg) (d:=dg) (x:=x) (y:=yg) (fun g hg0 hgz=>ihg.1 x yg g hg0 hgz hyg)
   (f:=update f2 dg x) (by simp)
   (fun r hr1 hr2=>by simp [f2,show r ≠ dg by omega,show r ≠ df+1 by omega,show r ≠ df by omega,hfz r (by omega)])
  let f4:=update (update f2 dg x) (dg+1) yg
  have h5:=z0O (a:=df+1) (b:=dg+1) (out:=1) (base:=base)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (f:=f4)
   (fun r hr=>by simp [f4,f2,show r ≠ dg+1 by omega,show r ≠ dg by omega,
    show r ≠ df+1 by omega,show r ≠ df by omega,hfz r (by omega)])
  let f5:=update f4 1 (Nat.pair yf yg)
  have h5':ze (rmPair (df+1) (dg+1) 1 base) (0,f4) ((rmPair (df+1) (dg+1) 1 base).length,f5):=by
   have hv1:f4 (df+1)=yf:=by simp [f4,f2,df,dg,show df+1 ≠ dg+1 by omega,show df+1 ≠ dg by omega]
   have hv2:f4 (dg+1)=yg:=by simp [f4]
   rwa [hv1,hv2] at h5
  have hcl:=z9 (zm df f5)
   (z9 (zm (df+1) _) (z9 (zm dg _) (zm (dg+1) _)))
  have heq:update (update (update (update f5 df 0) (df+1) 0) dg 0) (dg+1) 0 =
   update f 1 (Nat.pair yf yg):=by
   ext r
   by_cases c1:r=dg+1;· subst c1;simp [df,dg,hfz (dg+1) (by omega)]
   · by_cases c2:r=dg;· subst c2;simp [f5,f4,f2,df,dg,c1,show dg ≠ 1 by omega,show dg ≠ df+1 by omega,show dg ≠ df by omega,hfz dg (by omega)]
     · by_cases c3:r=df+1;· subst c3;simp [f5,f4,f2,df,dg,c1,c2,show df+1 ≠ dg by omega,show df+1 ≠ dg+1 by omega,hfz (df+1) (by omega)]
       · by_cases c4:r=df;· subst c4;simp only[f5,f4,f2,df,dg,update_apply];split_ifs <;> first | omega | exact (hfz _ (by omega)).symm
         · by_cases c5:r=1;· subst c5;simp [f5,df,dg,c1,c2,c3,c4]
           · simp only[f5,f4,f2,update_of_ne c1,update_of_ne c2,update_of_ne c3,update_of_ne c4,update_of_ne c5]
  rw [heq] at hcl
  exact z9 (by simpa [hf0] using h1) (z9 (by simpa [List.length_map] using h2)
   (z9 (by simpa [f2,show (0:ℕ) ≠ df+1 by omega,show (0:ℕ) ≠ df by omega,hf0] using h3)
    (z9 (by simpa [List.length_map] using h4) (z9 h5' hcl))))
 refine ⟨hfwd,fun x f g hf0 hfz hrun=>?_⟩
 let pf:=zg cf;let pg:=zg cg
 let rf:=rmMaxReg pf;let rg:=rmMaxReg pg
 let df:=2;let dg:=2+rf;let base:=dg+rg
 have hrf:=zP pf;have hrg:=zP pg
 have h1:=zT (a:=0) (b:=df) (t:=base) (by omega) (by omega) (by omega) (f:=f) (hfz base (by omega))
 have hrun1:=(zy (by simpa [hf0] using h1)).mp hrun
 obtain ⟨f2',h2',hrest1⟩:=zY (zo df (zt cf)) hrun1
 rw [List.length_map] at h2'
 obtain ⟨h1f,hh1f⟩:=z02 (p:=pf) (d:=df)
  (f:=update f df x)
  (fun r hr1 hr2=>by simp [show r ≠ df by omega,hfz r (by omega)]) h2'
 obtain ⟨yf,hyf,_⟩:=ihf.2 x _ h1f (by simp) (by intro r hr;simp [show r ≠ 0 by omega]) hh1f
 have h2:=z01 (p:=pf) (d:=df) (x:=x) (y:=yf) (fun h hh0 hhz=>ihf.1 x yf h hh0 hhz hyf)
  (f:=update f df x) (by simp) (fun r hr1 hr2=>by simp [show r ≠ df by omega,hfz r (by omega)])
 let f2:=update (update f df x) (df+1) yf
 have hrun2:=(zy (by simpa [List.length_map] using h2)).mp hrun1
 have h3:=zT (a:=0) (b:=dg) (t:=base) (by omega) (by omega) (by omega)
  (f:=f2) (by simp [f2,show base ≠ df+1 by omega,show base ≠ df by omega,hfz base (by omega)])
 have hrun3:=(zy (by simpa [f2,show (0:ℕ) ≠ df+1 by omega,show (0:ℕ) ≠ df by omega,hf0] using h3)).mp hrun2
 obtain ⟨f4',h4',_⟩:=zY (zo dg (zt cg)) hrun3
 rw [List.length_map] at h4'
 obtain ⟨h1g,hh1g⟩:=z02 (p:=pg) (d:=dg)
  (f:=update f2 dg x)
  (fun r hr1 hr2=>by simp [f2,show r ≠ dg by omega,show r ≠ df+1 by omega,show r ≠ df by omega,hfz r (by omega)]) h4'
 obtain ⟨yg,hyg,_⟩:=ihg.2 x _ h1g (by simp) (by intro r hr;simp [show r ≠ 0 by omega]) hh1g
 have hmem:Nat.pair yf yg ∈ (Nat.Partrec.Code.pair cf cg).eval x:=by
  change Nat.pair yf yg ∈ (cf.eval x).bind (fun a=>(cg.eval x).map (Nat.pair a))
  simp only[Part.mem_bind_iff,Part.mem_map_iff]
  exact ⟨yf,hyf,yg,hyg,rfl⟩
 exact ⟨Nat.pair yf yg,hmem,zO hrun (hfwd x _ f hf0 hfz hmem)⟩
private lemma z1B (cf cg:Nat.Partrec.Code) (ihf:CodeSpec cf) (ihg:CodeSpec cg) :
 CodeSpec (.comp cf cg):=by
 have hfwd:∀ x y (f:ℕ → ℕ),f 0=x → (∀ r,1 ≤ r → f r=0) →
  y ∈ (Nat.Partrec.Code.comp cf cg).eval x →
  ze (zg (.comp cf cg)) (0,f) ((zg (.comp cf cg)).length,update f 1 y):=by
  intro x y f hf0 hfz hy
  change y ∈ (cg.eval x).bind cf.eval at hy
  obtain ⟨z,hz,hy⟩:=Part.mem_bind_iff.mp hy
  let pf:=zg cf;let pg:=zg cg
  let rg:=rmMaxReg pg;let dg:=2;let df:=2+rg;let base:=df+rmMaxReg pf
  have hrf:=zP pf;have hrg:=zP pg
  have h1:=zT (a:=0) (b:=dg) (t:=base) (by omega) (by omega) (by omega) (f:=f) (hfz base (by omega))
  have h2:=z01 (p:=pg) (d:=dg) (x:=x) (y:=z) (fun g hg0 hgz=>ihg.1 x z g hg0 hgz hz)
   (f:=update f dg x) (by simp) (fun r hr1 hr2=>by simp [show r ≠ dg by omega,hfz r (by omega)])
  let f2:=update (update f dg x) (dg+1) z
  have h3:=zT (a:=dg+1) (b:=df) (t:=base) (by omega) (by omega) (by omega)
   (f:=f2) (by simp [f2,show base ≠ dg+1 by omega,show base ≠ dg by omega,hfz base (by omega)])
  have h4:=z01 (p:=pf) (d:=df) (x:=z) (y:=y) (fun g hg0 hgz=>ihf.1 z y g hg0 hgz hy)
   (f:=update f2 df z) (by simp)
   (fun r hr1 hr2=>by simp [f2,show r ≠ df by omega,show r ≠ dg+1 by omega,show r ≠ dg by omega,hfz r (by omega)])
  let f4:=update (update f2 df z) (df+1) y
  have h5:=zm 1 f4
  have h6:=z0o (a:=df+1) (b:=1) (by omega) (update f4 1 0)
  let f6:=update (update f4 (df+1) 0) 1 y
  have h6_eq:update (update (update f4 1 0) (df+1) 0) 1
   (update f4 1 0 1+update f4 1 0 (df+1))=f6:=by
   ext r;by_cases c1:r=1;· subst c1;simp [f6,f4,f2,df,dg,show df+1 ≠ 1 by omega]
   · by_cases c2:r=df+1;· subst c2;simp [f6,f4,f2,df,dg,c1]
     · simp [f6,f4,f2,df,dg,c1,c2]
  rw [h6_eq] at h6
  have hcl:=z9 (zm dg f6) (z9 (zm (dg+1) _) (zm df _))
  have heq:update (update (update f6 dg 0) (dg+1) 0) df 0 =
   update f 1 y:=by
   ext r
   by_cases c1:r=df;· subst c1;simp [f6,f4,f2,df,dg,show df ≠ 1 by omega,show df ≠ dg by omega,show df ≠ dg+1 by omega,hfz df (by omega)]
   · by_cases c2:r=dg+1;· subst c2;simp [f6,f4,f2,df,dg,c1,show dg+1 ≠ 1 by omega,show dg+1 ≠ df by omega,hfz (dg+1) (by omega)]
     · by_cases c3:r=dg;· subst c3;simp only[f6,f4,f2,df,dg,update_apply];split_ifs <;> first | omega | exact (hfz _ (by omega)).symm
       · by_cases c4:r=1;· subst c4;simp [f6,f4,f2,df,dg,c1,c2,c3]
         · by_cases c5:r=df+1;· subst c5;simp [f6,f4,f2,df,dg,c1,c2,c3,c4,hfz (df+1) (by omega)]
           · simp only[f6,f4,f2,update_of_ne c1,update_of_ne c2,update_of_ne c3,update_of_ne c4,update_of_ne c5]
  rw [heq] at hcl
  exact z9 (by simpa [hf0] using h1) (z9 (by simpa [List.length_map] using h2)
   (z9 (by simpa [f2,show dg+1 ≠ dg by omega] using h3)
    (z9 (by simpa [List.length_map] using h4) (z9 h5 (z9 h6 hcl)))))
 refine ⟨hfwd,fun x f g hf0 hfz hrun=>?_⟩
 let pf:=zg cf;let pg:=zg cg
 let rg:=rmMaxReg pg;let dg:=2;let df:=2+rg;let base:=df+rmMaxReg pf
 have hrf:=zP pf;have hrg:=zP pg
 have h1:=zT (a:=0) (b:=dg) (t:=base) (by omega) (by omega) (by omega) (f:=f) (hfz base (by omega))
 have hrun1:=(zy (by simpa [hf0] using h1)).mp hrun
 obtain ⟨f2',h2',_⟩:=zY (zo dg (zt cg)) hrun1
 rw [List.length_map] at h2'
 obtain ⟨h1g,hh1g⟩:=z02 (p:=pg) (d:=dg)
  (f:=update f dg x)
  (fun r hr1 hr2=>by simp [show r ≠ dg by omega,hfz r (by omega)]) h2'
 obtain ⟨z,hz,_⟩:=ihg.2 x _ h1g (by simp) (by intro r hr;simp [show r ≠ 0 by omega]) hh1g
 have h2:=z01 (p:=pg) (d:=dg) (x:=x) (y:=z) (fun h hh0 hhz=>ihg.1 x z h hh0 hhz hz)
  (f:=update f dg x) (by simp) (fun r hr1 hr2=>by simp [show r ≠ dg by omega,hfz r (by omega)])
 let f2:=update (update f dg x) (dg+1) z
 have hrun2:=(zy (by simpa [List.length_map] using h2)).mp hrun1
 have h3:=zT (a:=dg+1) (b:=df) (t:=base) (by omega) (by omega) (by omega)
  (f:=f2) (by simp [f2,show base ≠ dg+1 by omega,show base ≠ dg by omega,hfz base (by omega)])
 have hrun3:=(zy (by simpa [f2,show dg+1 ≠ dg by omega] using h3)).mp hrun2
 obtain ⟨f4',h4',_⟩:=zY (zo df (zt cf)) hrun3
 rw [List.length_map] at h4'
 obtain ⟨h1f,hh1f⟩:=z02 (p:=pf) (d:=df)
  (f:=update f2 df z)
  (fun r hr1 hr2=>by simp [f2,show r ≠ df by omega,show r ≠ dg+1 by omega,show r ≠ dg by omega,hfz r (by omega)]) h4'
 obtain ⟨y,hy,_⟩:=ihf.2 z _ h1f (by simp) (by intro r hr;simp [show r ≠ 0 by omega]) hh1f
 have hmem:y ∈ (Nat.Partrec.Code.comp cf cg).eval x:=by
  change y ∈ (cg.eval x).bind cf.eval;exact Part.mem_bind_iff.mpr ⟨z,hz,hy⟩
 exact ⟨y,hmem,zO hrun (hfwd x y f hf0 hfz hmem)⟩
private lemma z31 (p:List z6) {s0 s1 s2 s3 s4:ℕ × (ℕ → ℕ)}
 (h01:rmStep p s0 s1) (h12:ze p s1 s2)
 (h23:rmStep p s2 s3) (h34:ze p s3 s4):ze p s0 s4:=
 (ReflTransGen.head h01 h12).trans (ReflTransGen.head h23 h34)
private lemma z2D (cf cg:Nat.Partrec.Code) (a n:ℕ) :
 Nat.rec (motive:=fun _=>Part ℕ) (cf.eval a)
  (fun j IH=>IH >>= fun v=>cg.eval (Nat.pair a (Nat.pair j v))) n =
 cf.eval a >>= fun v0=>precLoop cg a n 0 v0:=by
 induction n with
 | zero=>simp [precLoop]
 | succ n ihn =>
  change (Nat.rec (motive:=fun _=>Part ℕ) (cf.eval a)
   (fun j IH=>IH >>= fun v=>cg.eval (Nat.pair a (Nat.pair j v))) n).bind
    (fun v=>cg.eval (Nat.pair a (Nat.pair n v))) =
   (cf.eval a).bind fun v0=>precLoop cg a (n+1) 0 v0
  rw [show Nat.rec (motive:=fun _=>Part ℕ) (cf.eval a)
   (fun j IH=>IH >>= fun v=>cg.eval (Nat.pair a (Nat.pair j v))) n =
   (cf.eval a).bind (fun v0=>precLoop cg a n 0 v0) from ihn]
  simp only[z25,zero_add,Part.bind_eq_bind,Part.bind_assoc]
private lemma z2c (cg:Nat.Partrec.Code) (body loop:List z6)
 (s_a s_n s_i s_acc tmp dg:ℕ)
 (hs_an:s_a ≠ s_n) (hs_in:s_i ≠ s_n) (hs_accn:s_acc ≠ s_n)
 (hs_ai:s_a ≠ s_i) (hs_aacc:s_a ≠ s_acc) (hs_iacc:s_i ≠ s_acc)
 (ht_n:tmp ≠ s_n) (ht_i:tmp ≠ s_i) (ht_acc:tmp ≠ s_acc)
 (hd_n:dg ≠ s_n) (hd_i:dg ≠ s_i) (hd_acc:dg ≠ s_acc)
 (hlt_n:s_n < dg+1) (hlt_i:s_i < dg+1) (hlt_acc:s_acc < dg+1)
 (hloop_len:loop.length=body.length+2)
 (hget0:loop[0]?=some (.inr (s_n,body.length+2,1)))
 (hgetb:loop[body.length+1]?=some (.inr (tmp,0,0)))
 (hsub:∀ j (hj:j < body.length),loop[j+1]?=some (rmShiftPC 1 body[j]))
 (hbody_fwd:∀ (a i acc y:ℕ) (g:ℕ → ℕ),
  g s_a=a → g s_i=i → g s_acc=acc → g tmp=0 → g dg=0 →
  (∀ r,dg+1 ≤ r → g r=0) →
  y ∈ cg.eval (Nat.pair a (Nat.pair i acc)) →
  ze body (0,g) (body.length,update (update g s_acc y) s_i (i+1))) :
 ∀ (k i acc y a:ℕ) (g:ℕ → ℕ),
  g s_a=a → g s_n=k → g s_i=i → g s_acc=acc → g tmp=0 → g dg=0 →
  (∀ r,dg+1 ≤ r → g r=0) →
  y ∈ precLoop cg a k i acc →
  ze loop (0,g) (loop.length,
   update (update (update g s_n 0) s_i (i+k)) s_acc y):=by
 intro k;induction k with
 | zero =>
  intro i acc y a g _ hgn hgi hgacc _ _ _ hy
  simp only[precLoop,Part.mem_some_iff] at hy;subst hy
  have heq:update (update (update g s_n 0) s_i (i+0)) s_acc y=g:=by
   ext r;by_cases c1:r=s_acc;· subst c1;simp [hgacc]
   · by_cases c2:r=s_i;· subst c2;simp [c1,hgi]
     · by_cases c3:r=s_n;· subst c3;simp [c1,c2,hgn]
       · simp [c1,c2,c3]
  rw [heq,hloop_len]
  exact ReflTransGen.single (by simp [rmStep,hget0,hgn])
 | succ k ih =>
  intro i acc y a g hga hgn hgi hgacc hgtmp hgdg hgz hy
  simp only[precLoop,Part.bind_eq_bind,Part.mem_bind_iff] at hy
  obtain ⟨v,hv,hy'⟩:=hy
  have hs0:rmStep loop (0,g) (1,update g s_n k):=by simp [rmStep,hget0,hgn]
  let g1:=update g s_n k
  have hbf:=hbody_fwd a i acc v g1
   (by simp [g1,hs_an,hga]) (by simp [g1,hs_in,hgi]) (by simp [g1,hs_accn,hgacc])
   (by simp [g1,ht_n,hgtmp]) (by simp [g1,hd_n,hgdg])
   (fun r hr=>by simp [g1,show r ≠ s_n by omega,hgz r hr]) hv
  have hemb:ze loop (1,g1) (body.length+1,update (update g1 s_acc v) s_i (i+1)):=by
   simpa only [zero_add] using z0f (big:=loop) (off:=1) hsub hbf
  let g2:=update (update g1 s_acc v) s_i (i+1)
  have hback:rmStep loop (body.length+1,g2) (0,g2):=by
   have ht:g2 tmp=0:=by simp [g2,g1,ht_i,ht_acc,ht_n,hgtmp]
   simp [rmStep,hgetb,ht]
  have hrest:=ih (i+1) v y a g2
   (by simp [g2,g1,hs_ai,hs_aacc,hs_an,hga])
   (by simp [g2,g1,hs_in.symm,hs_accn.symm])
   (by simp [g2])
   (by simp [g2,hs_iacc.symm])
   (by simp [g2,g1,ht_i,ht_acc,ht_n,hgtmp])
   (by simp [g2,g1,hd_i,hd_acc,hd_n,hgdg])
   (fun r hr=>by simp [g2,g1,show r ≠ s_i by omega,show r ≠ s_acc by omega,show r ≠ s_n by omega,hgz r hr]) hy'
  have heq:update (update (update g2 s_n 0) s_i (i+1+k)) s_acc y =
   update (update (update g s_n 0) s_i (i+(k+1))) s_acc y:=by
   ext r;by_cases c1:r=s_acc;· subst c1;simp
   · by_cases c2:r=s_i;· subst c2;simp [c1];omega
     · by_cases c3:r=s_n;· subst c3;simp [c1,c2]
       · simp [g2,g1,c1,c2,c3]
  rw [heq] at hrest
  exact (ReflTransGen.head hs0 hemb).trans (ReflTransGen.head hback hrest)
private lemma z2r (body loop:List z6) (hwf_b:rmWellFormed body)
 (hsub:∀ j (hj:j < body.length),loop[j+1]?=some (rmShiftPC 1 body[j]))
 (hloop_len:loop.length=body.length+2) (g':ℕ → ℕ) :
 ∀ (n1 pc:ℕ) (h:ℕ → ℕ),1 ≤ pc → pc ≤ body.length →
  rmReachN loop n1 (pc,h) (loop.length,g') →
  ∃ h_end:ℕ → ℕ,ze body (pc - 1,h) (body.length,h_end) ∧
   ze loop (body.length+1,h_end) (loop.length,g'):=by
 intro n1;induction n1 with
 | zero =>
  intro pc h _ hle h0;simp [rmReachN] at h0
  have:=h0.1;rw [hloop_len] at this;omega
 | succ n1 ihn =>
  intro pc h hge hle ⟨m,hm,hrest⟩
  have hget:=hsub (pc - 1) (by omega)
  rw [show pc - 1+1=pc by omega] at hget
  have hbm:rmStep body (pc - 1,h) (m.1 - 1,m.2) ∧ 1 ≤ m.1 ∧ m.1 ≤ body.length+1:=by
   have hgb:body[pc - 1]?=some body[pc - 1]:=by simp [show pc - 1 < body.length by omega]
   have hwf_i:=hwf_b body[pc - 1] (List.getElem_mem (by omega))
   simp only[rmStep,hget,hgb] at hm ⊢
   cases hb:body[pc - 1] with
   | inl rq =>
    simp [hb] at hwf_i;simp [hb,rmShiftPC] at hm ⊢
    rw [hm];exact ⟨⟨rfl,rfl⟩,by omega,by omega⟩
   | inr rqq =>
    simp [hb] at hwf_i;simp [hb,rmShiftPC] at hm ⊢
    by_cases h0:h rqq.1=0
    · simp [h0] at hm ⊢;rw [hm];exact ⟨⟨rfl,rfl⟩,by omega,by omega⟩
    · simp [h0] at hm ⊢;rw [hm];exact ⟨⟨rfl,rfl⟩,by omega,by omega⟩
  by_cases hend:m.1=body.length+1
  · have hmeq:m=(body.length+1,m.2):=Prod.ext hend rfl
    have hstep:rmStep body (pc - 1,h) (body.length,m.2):=by
     simpa [hend] using hbm.1
    rw [hmeq] at hrest
    exact ⟨m.2,ReflTransGen.single hstep,rmReachN_iff.mpr ⟨n1,hrest⟩⟩
  · obtain ⟨h_end,hb_rest,hl_rest⟩:=ihn m.1 m.2 hbm.2.1 (by omega) hrest
    exact ⟨h_end,ReflTransGen.head hbm.1 hb_rest,hl_rest⟩
private lemma z2b (cg:Nat.Partrec.Code) (body loop:List z6)
 (s_a s_n s_i s_acc tmp dg:ℕ)
 (hs_an:s_a ≠ s_n) (hs_in:s_i ≠ s_n) (hs_accn:s_acc ≠ s_n)
 (hs_ai:s_a ≠ s_i) (hs_aacc:s_a ≠ s_acc) (hs_iacc:s_i ≠ s_acc)
 (ht_n:tmp ≠ s_n) (ht_i:tmp ≠ s_i) (ht_acc:tmp ≠ s_acc)
 (hd_n:dg ≠ s_n) (hd_i:dg ≠ s_i) (hd_acc:dg ≠ s_acc)
 (hlt_n:s_n < dg+1) (hlt_i:s_i < dg+1) (hlt_acc:s_acc < dg+1)
 (hwf_b:rmWellFormed body) (hbody_pos:0 < body.length)
 (hloop_len:loop.length=body.length+2)
 (hget0:loop[0]?=some (.inr (s_n,body.length+2,1)))
 (hgetb:loop[body.length+1]?=some (.inr (tmp,0,0)))
 (hsub:∀ j (hj:j < body.length),loop[j+1]?=some (rmShiftPC 1 body[j]))
 (hbody_bwd:∀ (a i acc:ℕ) (g g':ℕ → ℕ),
  g s_a=a → g s_i=i → g s_acc=acc → g tmp=0 → g dg=0 →
  (∀ r,dg+1 ≤ r → g r=0) →
  ze body (0,g) (body.length,g') →
  ∃ y ∈ cg.eval (Nat.pair a (Nat.pair i acc)),
   g'=update (update g s_acc y) s_i (i+1)) :
 ∀ (k i acc a:ℕ) (g g':ℕ → ℕ),
  g s_a=a → g s_n=k → g s_i=i → g s_acc=acc → g tmp=0 → g dg=0 →
  (∀ r,dg+1 ≤ r → g r=0) →
  ze loop (0,g) (loop.length,g') →
  ∃ y ∈ precLoop cg a k i acc,
   g'=update (update (update g s_n 0) s_i (i+k)) s_acc y:=by
 intro k;induction k with
 | zero =>
  intro i acc a g g' _ hgn hgi hgacc _ _ _ hrun
  refine ⟨acc,by simp [precLoop],?_⟩
  have hs0:ze loop (0,g) (loop.length,g):=by
   rw [hloop_len];exact ReflTransGen.single (by simp [rmStep,hget0,hgn])
  have heq:update (update (update g s_n 0) s_i (i+0)) s_acc acc=g:=by
   ext r;by_cases c1:r=s_acc;· subst c1;simp [hgacc]
   · by_cases c2:r=s_i;· subst c2;simp [c1,hgi]
     · by_cases c3:r=s_n;· subst c3;simp [c1,c2,hgn]
       · simp [c1,c2,c3]
  rw [heq];exact zO hrun hs0
 | succ k ih =>
  intro i acc a g g' hga hgn hgi hgacc hgtmp hgdg hgz hrun
  have hs0:rmStep loop (0,g) (1,update g s_n k):=by simp [rmStep,hget0,hgn]
  let g1:=update g s_n k
  obtain ⟨n0,hn0⟩:=rmReachN_iff.mp hrun
  have hrun1:ze loop (1,g1) (loop.length,g'):=by
   cases n0 with
   | zero=>simp [rmReachN] at hn0;have:=hn0.1;rw [hloop_len] at this;omega
   | succ n0 =>
    obtain ⟨m,hm,hrest⟩:=hn0
    have:=z0w hs0 hm;subst this;exact rmReachN_iff.mpr ⟨n0,hrest⟩
  obtain ⟨n1,hn1⟩:=rmReachN_iff.mp hrun1
  obtain ⟨h_end,hb_run,hl_run⟩:=z2r body loop hwf_b hsub hloop_len g' n1 1 g1 le_rfl (by omega) hn1
  obtain ⟨v,hv,hh_end⟩:=hbody_bwd a i acc g1 h_end
   (by simp [g1,hs_an,hga]) (by simp [g1,hs_in,hgi]) (by simp [g1,hs_accn,hgacc])
   (by simp [g1,ht_n,hgtmp]) (by simp [g1,hd_n,hgdg])
   (fun r hr=>by simp [g1,show r ≠ s_n by omega,hgz r hr]) hb_run
  let g2:=update (update g1 s_acc v) s_i (i+1)
  subst hh_end
  have hback:rmStep loop (body.length+1,g2) (0,g2):=by
   have ht:g2 tmp=0:=by simp [g2,g1,ht_i,ht_acc,ht_n,hgtmp]
   simp [rmStep,hgetb,ht]
  obtain ⟨n2,hn2⟩:=rmReachN_iff.mp hl_run
  have hl_run2:ze loop (0,g2) (loop.length,g'):=by
   cases n2 with
   | zero=>simp [rmReachN] at hn2;have:=hn2.1;rw [hloop_len] at this;omega
   | succ n2 =>
    obtain ⟨m,hm,hrest⟩:=hn2
    have:=z0w hback hm;subst this;exact rmReachN_iff.mpr ⟨n2,hrest⟩
  obtain ⟨y,hy',hg'⟩:=ih (i+1) v a g2 g'
   (by simp [g2,g1,hs_ai,hs_aacc,hs_an,hga])
   (by simp [g2,g1,hs_in.symm,hs_accn.symm])
   (by simp [g2])
   (by simp [g2,hs_iacc.symm])
   (by simp [g2,g1,ht_i,ht_acc,ht_n,hgtmp])
   (by simp [g2,g1,hd_i,hd_acc,hd_n,hgdg])
   (fun r hr=>by simp [g2,g1,show r ≠ s_i by omega,show r ≠ s_acc by omega,show r ≠ s_n by omega,hgz r hr]) hl_run2
  refine ⟨y,by simp only[precLoop,Part.bind_eq_bind,Part.mem_bind_iff];exact ⟨v,hv,hy'⟩,?_⟩
  rw [hg'];ext r;by_cases c1:r=s_acc;· subst c1;simp
  · by_cases c2:r=s_i;· subst c2;simp [c1];omega
    · by_cases c3:r=s_n;· subst c3;simp [c1,c2]
      · simp [g2,g1,c1,c2,c3]
set_option maxHeartbeats 400000 in
private lemma z1v (cf cg:Nat.Partrec.Code) (ihf:CodeSpec cf) (ihg:CodeSpec cg) :
 CodeSpec (.prec cf cg):=by
 let pf:=zg cf;let pg:=zg cg
 let s_a:=2;let s_n:=3;let s_i:=4;let s_acc:=5
 let df:=6;let dg:=6+rmMaxReg pf;let tmp:=dg+rmMaxReg pg;let base:=tmp+1
 let body:=
  rmSeq (rmPair s_i s_acc tmp base)
   (rmSeq (rmPair s_a tmp dg base)
    (rmSeq (rmClear tmp)
     (rmSeq (pg.map (rmShiftReg dg))
      (rmSeq (rmClear s_acc)
       (rmSeq (rmMove (dg+1) s_acc)
        (rmSeq (rmClear dg) [.inl (s_i,1)]))))))
 let loop:=[.inr (s_n,body.length+2,1)]++body.map (rmShiftPC 1)++[.inr (tmp,0,0)]
 have hrf:=zP pf;have hrg:=zP pg
 have hloop_len:loop.length=body.length+2:=by simp [loop]
 have hsub_body:∀ j (hj:j < body.length),loop[j+1]?=some (rmShiftPC 1 body[j]):=by
  intro j hj
  simp only[loop,List.append_assoc]
  rw [List.getElem?_append_right (by simp),List.getElem?_append_left (by simp;omega)]
  simp [hj]
 have hst_init:∀ (f:ℕ → ℕ) (a n acc:ℕ),f 0=Nat.pair a n → (∀ r,1 ≤ r → f r=0) →
  let fs:=update (update (update f s_a a) s_n n) s_acc acc
  (∀ r,tmp ≤ r → fs r=0) ∧ fs dg=0:=by
  intro f a n acc _ hfz fs
  refine ⟨fun r hr=>by simp [fs,show r ≠ s_acc by omega,show r ≠ s_n by omega,show r ≠ s_a by omega,hfz r (by omega)],
   by simp [fs,show dg ≠ s_acc by omega,show dg ≠ s_n by omega,show dg ≠ s_a by omega,hfz dg (by omega)]⟩
 have hbody_fwd:∀ (a i acc y:ℕ) (g:ℕ → ℕ),
  g s_a=a → g s_i=i → g s_acc=acc → g tmp=0 → g dg=0 →
  (∀ r,dg+1 ≤ r → g r=0) →
  y ∈ cg.eval (Nat.pair a (Nat.pair i acc)) →
  ze body (0,g) (body.length,update (update g s_acc y) s_i (i+1)):=by
  intro a i acc y g hga hgi hgacc hgtmp hgdg hgz hy
  have h1:=z0O (a:=s_i) (b:=s_acc) (out:=tmp) (base:=base)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (f:=g)
   (fun r hr=>hgz r (by omega))
  let g1:=update g tmp (Nat.pair i acc)
  have h2:=z0O (a:=s_a) (b:=tmp) (out:=dg) (base:=base)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (f:=g1)
   (fun r hr=>by simp [g1,show r ≠ tmp by omega,hgz r (by omega)])
  let g2:=update g1 dg (Nat.pair a (Nat.pair i acc))
  have h3:=zm tmp g2
  let g3:=update g2 tmp 0
  have h4:=z01 (p:=pg) (d:=dg) (x:=Nat.pair a (Nat.pair i acc)) (y:=y)
   (fun h hh0 hhz=>ihg.1 _ y h hh0 hhz hy) (f:=g3)
   (by simp [g3,g2,show dg ≠ tmp by omega])
   (fun r hr1 hr2=>by simp [g3,g2,g1,show r ≠ tmp by omega,show r ≠ dg by omega,hgz r hr1])
  let g4:=update g3 (dg+1) y
  have h5:=zm s_acc g4
  have h6:=z0o (a:=dg+1) (b:=s_acc) (by omega) (update g4 s_acc 0)
  have h7:=zm dg (update (update (update g4 s_acc 0) (dg+1) 0) s_acc
   (update g4 s_acc 0 s_acc+update g4 s_acc 0 (dg+1)))
  have h8:ze [.inl (s_i,1)] (0,update (update g s_acc y) s_i i)
   (1,update (update g s_acc y) s_i (i+1)):=
   ReflTransGen.single (by simp [rmStep,update_idem])
  have heq:update (update (update (update g4 s_acc 0) (dg+1) 0) s_acc
   (update g4 s_acc 0 s_acc+update g4 s_acc 0 (dg+1))) dg 0 =
   update (update g s_acc y) s_i i:=by
   ext r
   by_cases c1:r=dg;· subst c1;simp [g4,g3,g2,g1,s_a,s_n,s_i,s_acc,tmp,dg,show dg ≠ s_i by omega,show dg ≠ s_acc by omega,show dg ≠ dg+1 by omega,show dg ≠ tmp by omega,hgdg]
   · by_cases c2:r=s_acc;· subst c2;simp [g4,g3,g2,g1,s_a,s_n,s_i,s_acc,tmp,dg,c1,show s_acc ≠ dg+1 by omega,show dg+1 ≠ s_acc by omega]
     · by_cases c3:r=dg+1;· subst c3;simp [g4,g3,g2,g1,s_a,s_n,s_i,s_acc,tmp,dg,c1,c2,show dg+1 ≠ s_i by omega,show dg+1 ≠ tmp by omega,show dg+1 ≠ s_acc by omega,show dg+1 ≠ dg by omega,hgz (dg+1) le_rfl]
       · by_cases c4:r=tmp;· subst c4;simp only[g4,g3,g2,g1,s_a,s_n,s_i,s_acc,tmp,dg,update_apply];split_ifs <;> first | omega | exact hgtmp | exact hgtmp.symm
         · by_cases c5:r=s_i;· subst c5;simp [g4,g3,g2,g1,s_a,s_n,s_i,s_acc,tmp,dg,c1,c2,c3,c4,hgi]
           · simp [g4,g3,g2,g1,s_a,s_n,s_i,s_acc,tmp,dg,c1,c2,c3,c4,c5]
  rw [heq] at h7
  exact z9 (by simpa [g1,hgi,hgacc] using h1)
   (z9 (by simpa [g2,g1,hga,show s_a ≠ tmp by omega] using h2)
    (z9 h3 (z9 (by simpa [List.length_map] using h4) (z9 h5 (z9 h6 (z9 h7 h8))))))
 have hbody_bwd:∀ (a i acc:ℕ) (g g':ℕ → ℕ),
  g s_a=a → g s_i=i → g s_acc=acc → g tmp=0 → g dg=0 →
  (∀ r,dg+1 ≤ r → g r=0) →
  ze body (0,g) (body.length,g') →
  ∃ y ∈ cg.eval (Nat.pair a (Nat.pair i acc)),
   g'=update (update g s_acc y) s_i (i+1):=by
  intro a i acc g g' hga hgi hgacc hgtmp hgdg hgz hrun
  have h1:=z0O (a:=s_i) (b:=s_acc) (out:=tmp) (base:=base)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (f:=g) (fun r hr=>hgz r (by omega))
  let g1:=update g tmp (Nat.pair i acc)
  have h2:=z0O (a:=s_a) (b:=tmp) (out:=dg) (base:=base)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (f:=g1)
   (fun r hr=>by simp [g1,show r ≠ tmp by omega,hgz r (by omega)])
  let g2:=update g1 dg (Nat.pair a (Nat.pair i acc))
  have h3:=zm tmp g2
  let g3:=update g2 tmp 0
  have hr1:=(zy (by simpa [g1,hgi,hgacc] using h1)).mp hrun
  have hr2:=(zy (by simpa [g2,g1,hga,show s_a ≠ tmp by omega] using h2)).mp hr1
  have hr3:=(zy h3).mp hr2
  obtain ⟨g4',h4',_⟩:=zY (zo dg (zt cg)) hr3
  rw [List.length_map] at h4'
  obtain ⟨h1g,hh1g⟩:=z02 (p:=pg) (d:=dg)
   (f:=g3) (fun r hr1 hr2=>by simp [g3,g2,g1,show r ≠ tmp by omega,show r ≠ dg by omega,hgz r hr1]) h4'
  obtain ⟨y,hy,_⟩:=ihg.2 (Nat.pair a (Nat.pair i acc)) _ h1g
   (by simp [g3,g2,show dg ≠ tmp by omega]) (by intro r hr;simp [show r ≠ 0 by omega]) hh1g
  exact ⟨y,hy,zO hrun (hbody_fwd a i acc y g hga hgi hgacc hgtmp hgdg hgz hy)⟩
 have hloop_fwd:∀ (k i acc y a:ℕ) (g:ℕ → ℕ),
  g s_a=a → g s_n=k → g s_i=i → g s_acc=acc → g tmp=0 → g dg=0 →
  (∀ r,dg+1 ≤ r → g r=0) →
  y ∈ precLoop cg a k i acc →
  ze loop (0,g) (loop.length,
   update (update (update g s_n 0) s_i (i+k)) s_acc y):=
  z2c cg body loop s_a s_n s_i s_acc tmp dg
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega) (by omega)
   hloop_len (by simp [loop])
   (by simp only[loop,List.append_assoc];rw [List.getElem?_append_right (by simp),List.getElem?_append_right (by simp)];simp)
   hsub_body hbody_fwd
 have hwf_b:rmWellFormed body:=
  z1 (zU _ _ _ _)
   (z1 (zU _ _ _ _)
    (z1 (z7 _)
     (z1 (zo _ (zt cg))
      (z1 (z7 _)
       (z1 (zJ _ _)
        (z1 (z7 _)
         (by intro x hx;simp at hx;subst hx;simp)))))))
 have hbody_pos:0 < body.length:=by simp [body,rmSeq,rmPair,rmLt]
 have hloop_bwd:∀ (k i acc a:ℕ) (g g':ℕ → ℕ),
  g s_a=a → g s_n=k → g s_i=i → g s_acc=acc → g tmp=0 → g dg=0 →
  (∀ r,dg+1 ≤ r → g r=0) →
  ze loop (0,g) (loop.length,g') →
  ∃ y ∈ precLoop cg a k i acc,
   g'=update (update (update g s_n 0) s_i (i+k)) s_acc y:=
  z2b cg body loop s_a s_n s_i s_acc tmp dg
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega) (by omega)
   hwf_b hbody_pos hloop_len (by simp [loop])
   (by simp only[loop,List.append_assoc];rw [List.getElem?_append_right (by simp),List.getElem?_append_right (by simp)];simp)
   hsub_body hbody_bwd
 have hfwd:∀ x y (f:ℕ → ℕ),f 0=x → (∀ r,1 ≤ r → f r=0) →
  y ∈ (Nat.Partrec.Code.prec cf cg).eval x →
  ze (zg (.prec cf cg)) (0,f) ((zg (.prec cf cg)).length,update f 1 y):=by
  intro x y f hf0 hfz hy
  simp only[Nat.Partrec.Code.eval,Nat.unpaired] at hy
  set a:=(Nat.unpair x).1;set n:=(Nat.unpair x).2
  have hrec_eq:=z2D cf cg a n
  rw [hrec_eq,Part.bind_eq_bind,Part.mem_bind_iff] at hy
  obtain ⟨v0,hv0,hy'⟩:=hy
  have h1:=z0F (x:=0) (a:=s_a) (b:=s_n) (base:=base)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (f:=f) (fun r hr=>hfz r (by omega))
  let f1:=update (update f s_a a) s_n n
  have h2:=zT (a:=s_a) (b:=df) (t:=base) (by omega) (by omega) (by omega)
   (f:=f1) (by simp [f1,show base ≠ s_n by omega,show base ≠ s_a by omega,hfz base (by omega)])
  let f2:=update f1 df a
  have h3:=z01 (p:=pf) (d:=df) (x:=a) (y:=v0)
   (fun h hh0 hhz=>ihf.1 a v0 h hh0 hhz hv0) (f:=f2) (by simp [f2])
   (fun r hr1 hr2=>by simp [f2,f1,show r ≠ df by omega,show r ≠ s_n by omega,show r ≠ s_a by omega,hfz r (by omega)])
  let f3:=update f2 (df+1) v0
  have h4:=z0o (a:=df+1) (b:=s_acc) (by omega) f3
  have h5:=zm df (update (update f3 (df+1) 0) s_acc (f3 s_acc+f3 (df+1)))
  have h5_eq:update (update (update f3 (df+1) 0) s_acc
   (f3 s_acc+f3 (df+1))) df 0=update f1 s_acc v0:=by
   ext r;by_cases c1:r=df;· subst c1;simp [f1,show df ≠ s_acc by omega,show df ≠ s_n by omega,show df ≠ s_a by omega,hfz df (by omega)]
   · by_cases c2:r=s_acc;· subst c2;simp [f3,f2,f1,c1,s_acc,s_n,s_a,df,hfz s_acc (by omega)]
     · by_cases c3:r=df+1;· subst c3;simp [f1,c1,c2,show df+1 ≠ s_n by omega,show df+1 ≠ s_a by omega,hfz (df+1) (by omega)]
       · simp [f3,f2,c1,c2,c3]
  rw [h5_eq] at h5
  let f5':=update f1 s_acc v0
  have h6:=hloop_fwd n 0 v0 y a f5'
   (by simp [f5',f1,s_a,s_n,s_acc]) (by simp [f5',f1,s_n,s_acc])
   (by simp [f5',f1,show s_i ≠ s_acc by omega,show s_i ≠ s_n by omega,show s_i ≠ s_a by omega,hfz s_i (by omega)])
   (by simp [f5'])
   (by simp [f5',f1,show tmp ≠ s_acc by omega,show tmp ≠ s_n by omega,show tmp ≠ s_a by omega,hfz tmp (by omega)])
   (by simp [f5',f1,show dg ≠ s_acc by omega,show dg ≠ s_n by omega,show dg ≠ s_a by omega,hfz dg (by omega)])
   (fun r hr=>by simp [f5',f1,show r ≠ s_acc by omega,show r ≠ s_n by omega,show r ≠ s_a by omega,hfz r (by omega)]) hy'
  let f6:=update (update (update f5' s_n 0) s_i (0+n)) s_acc y
  have hcl:=z9 (zm 1 f6)
   (z9 (z0o (a:=s_acc) (b:=1) (by omega) _)
    (z9 (zm s_a _) (zm s_i _)))
  have heq_fin:update (update (update (update (update f6 1 0) s_acc 0) 1
   (update f6 1 0 1+update f6 1 0 s_acc)) s_a 0) s_i 0 =
   update f 1 y:=by
   ext r
   by_cases c1:r=s_i;· subst c1;simp [show s_i ≠ 1 by omega,hfz s_i (by omega)]
   · by_cases c2:r=s_a;· subst c2;simp [c1,show s_a ≠ 1 by omega,hfz s_a (by omega)]
     · by_cases c3:r=1;· subst c3;simp [f6,c1,c2,s_a,s_n,s_i,s_acc,show s_acc ≠ 1 by omega]
       · by_cases c4:r=s_acc;· subst c4;simp [c1,c2,c3,s_a,s_n,s_i,s_acc,hfz s_acc (by omega)]
         · by_cases c5:r=s_n;· subst c5;simp [f6,c1,c2,c3,c4,s_a,s_n,s_i,s_acc,hfz s_n (by omega)]
           · simp [f6,f5',f1,c1,c2,c3,c4,c5]
  rw [heq_fin] at hcl
  exact z9 (by simpa [f1,a,n,hf0] using h1)
   (z9 (by simpa [f2,f1,show s_a ≠ s_n by omega] using h2)
    (z9 (by simpa [List.length_map] using h3) (z9 h4 (z9 h5 (z9 h6 hcl)))))
 refine ⟨hfwd,fun x f g hf0 hfz hrun=>?_⟩
 set a:=(Nat.unpair x).1;set n:=(Nat.unpair x).2
 have h1:=z0F (x:=0) (a:=s_a) (b:=s_n) (base:=base)
  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  (f:=f) (fun r hr=>hfz r (by omega))
 let f1:=update (update f s_a a) s_n n
 have hr1:=(zy (by simpa [f1,a,n,hf0] using h1)).mp hrun
 have h2:=zT (a:=s_a) (b:=df) (t:=base) (by omega) (by omega) (by omega)
  (f:=f1) (by simp [f1,show base ≠ s_n by omega,show base ≠ s_a by omega,hfz base (by omega)])
 let f2:=update f1 df a
 have hr2:=(zy (by simpa [f2,f1,show s_a ≠ s_n by omega] using h2)).mp hr1
 obtain ⟨f3',h3',_⟩:=zY (zo df (zt cf)) hr2
 rw [List.length_map] at h3'
 obtain ⟨h1f,hh1f⟩:=z02 (p:=pf) (d:=df)
  (f:=f2)
  (fun r hr1 hr2=>by simp [f2,f1,show r ≠ df by omega,show r ≠ s_n by omega,show r ≠ s_a by omega,hfz r (by omega)]) h3'
 obtain ⟨v0,hv0,_⟩:=ihf.2 a _ h1f (by simp [f2]) (by intro r hr;simp [show r ≠ 0 by omega]) hh1f
 have h3:=z01 (p:=pf) (d:=df) (x:=a) (y:=v0)
  (fun h hh0 hhz=>ihf.1 a v0 h hh0 hhz hv0) (f:=f2) (by simp [f2])
  (fun r hr1 hr2=>by simp [f2,f1,show r ≠ df by omega,show r ≠ s_n by omega,show r ≠ s_a by omega,hfz r (by omega)])
 let f3:=update f2 (df+1) v0
 have hr3:=(zy (by simpa [List.length_map] using h3)).mp hr2
 have h4:=z0o (a:=df+1) (b:=s_acc) (by omega) f3
 have hr4:=(zy h4).mp hr3
 have h5:=zm df (update (update f3 (df+1) 0) s_acc (f3 s_acc+f3 (df+1)))
 have hr5:=(zy h5).mp hr4
 have h5_eq:update (update (update f3 (df+1) 0) s_acc
  (f3 s_acc+f3 (df+1))) df 0=update f1 s_acc v0:=by
  ext r;by_cases c1:r=df;· subst c1;simp [f1,show df ≠ s_acc by omega,show df ≠ s_n by omega,show df ≠ s_a by omega,hfz df (by omega)]
  · by_cases c2:r=s_acc;· subst c2;simp [f3,f2,f1,c1,s_acc,s_n,s_a,df,hfz s_acc (by omega)]
    · by_cases c3:r=df+1;· subst c3;simp [f1,c1,c2,show df+1 ≠ s_n by omega,show df+1 ≠ s_a by omega,hfz (df+1) (by omega)]
      · simp [f3,f2,c1,c2,c3]
 rw [h5_eq] at hr5
 have hwf_body:rmWellFormed body:=
  z1 (zU s_i s_acc tmp base)
   (z1 (zU s_a tmp dg base)
    (z1 (z7 tmp)
     (z1 (zo dg (zt cg))
      (z1 (z7 s_acc)
       (z1 (zJ (dg+1) s_acc)
        (z1 (z7 dg) (by intro ins hi;simp at hi;subst hi;simp)))))))
 have hwf_loop:rmWellFormed loop:=by
  intro ins hi
  simp only[loop,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at hi
  rcases hi with (rfl | ⟨x,hx,rfl⟩) | rfl
  · simp [loop]
  · have:=hwf_body x hx;cases x <;> simp [loop,rmShiftPC] at this ⊢ <;> omega
  · simp [loop]
 obtain ⟨f6',h6',_⟩:=zY hwf_loop hr5
 let f5':=update f1 s_acc v0
 obtain ⟨y,hy',_⟩:=hloop_bwd n 0 v0 a f5' f6'
  (by simp [f5',f1,s_a,s_n,s_acc]) (by simp [f5',f1,s_n,s_acc])
  (by simp [f5',f1,show s_i ≠ s_acc by omega,show s_i ≠ s_n by omega,show s_i ≠ s_a by omega,hfz s_i (by omega)])
  (by simp [f5'])
  (by simp [f5',f1,show tmp ≠ s_acc by omega,show tmp ≠ s_n by omega,show tmp ≠ s_a by omega,hfz tmp (by omega)])
  (by simp [f5',f1,show dg ≠ s_acc by omega,show dg ≠ s_n by omega,show dg ≠ s_a by omega,hfz dg (by omega)])
  (fun r hr=>by simp [f5',f1,show r ≠ s_acc by omega,show r ≠ s_n by omega,show r ≠ s_a by omega,hfz r (by omega)]) h6'
 have hmem:y ∈ (Nat.Partrec.Code.prec cf cg).eval x:=by
  simp only[Nat.Partrec.Code.eval,Nat.unpaired]
  have hrec_eq:=z2D cf cg a n
  rw [hrec_eq,Part.bind_eq_bind,Part.mem_bind_iff];exact ⟨v0,hv0,hy'⟩
 exact ⟨y,hmem,zO hrun (hfwd x y f hf0 hfz hmem)⟩
private lemma z2q (loop:List z6) (off reg:ℕ)
 (hget:loop[off]?=some (.inr (reg,off+1,off))) :
 ∀ (v:ℕ) (h:ℕ → ℕ),h reg=v →
  ze loop (off,h) (off+1,update h reg 0):=by
 intro v;induction v with
 | zero =>
  intro h hv
  have heq:update h reg 0=h:=by
   ext r;by_cases hr:r=reg;· subst hr;simp [hv]
   · simp [hr]
  rw [heq];exact ReflTransGen.single (by simp [rmStep,hget,hv])
 | succ v ih =>
  intro h hv
  have hst:rmStep loop (off,h) (off,update h reg v):=by simp [rmStep,hget,hv]
  have hrest:=ih (update h reg v) (by simp)
  rw [update_idem] at hrest
  exact ReflTransGen.head hst hrest
private lemma z2R (body loop:List z6) (hwf_b:rmWellFormed body)
 (hsub:∀ (j:ℕ) (hj:j < body.length),loop[j]?=some (rmShiftPC 0 body[j]))
 (hloop_len:loop.length=body.length+3)
 (g':ℕ → ℕ) :
 ∀ (n1 pc:ℕ) (h:ℕ → ℕ),
  pc < body.length →
  rmReachN loop n1 (pc,h) (loop.length,g') →
  ∃ h_end n_rem,n_rem < n1 ∧ ze body (pc,h) (body.length,h_end) ∧
   rmReachN loop n_rem (body.length,h_end) (loop.length,g'):=by
 intro n1;induction n1 with
 | zero =>
  intro pc h _ h0;simp [rmReachN] at h0
  have:=h0.1;rw [hloop_len] at this;omega
 | succ n1 ihn =>
  intro pc h hlt ⟨m1,hm1,hrest⟩
  have hget:=hsub pc hlt
  have hbm:rmStep body (pc,h) m1 ∧ m1.1 ≤ body.length:=by
   have hw:=hwf_b body[pc] (List.getElem_mem hlt)
   simp only[rmStep,hget,show body[pc]?=some body[pc] by simp [hlt]] at hm1 ⊢
   cases hb:body[pc] with
   | inl rq=>simp [hb,rmShiftPC] at hm1 hw ⊢;exact ⟨hm1,by rw [hm1];exact hw⟩
   | inr rqq =>
    simp [hb,rmShiftPC] at hm1 hw ⊢
    by_cases h0:h rqq.1=0
    · simp [h0] at hm1 ⊢;exact ⟨hm1,by rw [hm1];exact hw.1⟩
    · simp [h0] at hm1 ⊢;exact ⟨hm1,by rw [hm1];exact hw.2⟩
  by_cases hend:m1.1=body.length
  · have hmeq:m1=(body.length,m1.2):=Prod.ext hend rfl
    rw [hmeq] at hbm hrest
    exact ⟨m1.2,n1,Nat.lt_succ_self _,ReflTransGen.single hbm.1,hrest⟩
  · obtain ⟨h_end,n_rem,hlt_rem,hb_r,hl_r⟩:=ihn m1.1 m1.2 (by omega) hrest
    exact ⟨h_end,n_rem,by omega,ReflTransGen.head hbm.1 hb_r,hl_r⟩
private lemma z2g (loop:List z6) (off reg:ℕ)
 (hget:loop[off]?=some (.inr (reg,off+1,off)))
 (hloop_len:loop.length=off+2)
 (g':ℕ → ℕ) :
 ∀ (w n_c:ℕ) (h:ℕ → ℕ),h reg=w →
  rmReachN loop n_c (off,h) (loop.length,g') →
  ∃ n_d,n_d < n_c ∧
   rmReachN loop n_d (off+1,update h reg 0) (loop.length,g'):=by
 intro w;induction w with
 | zero =>
  intro n_c h hw hn_c
  cases n_c with
  | zero=>simp [rmReachN] at hn_c;have:=hn_c.1;rw [hloop_len] at this;omega
  | succ n_c =>
   obtain ⟨m2,hm2,hr2⟩:=hn_c
   have hst:rmStep loop (off,h) (off+1,h):=by simp [rmStep,hget,hw]
   have:=z0w hst hm2;subst this
   have heq:update h reg 0=h:=by
    ext r;by_cases hr:r=reg;· subst hr;simp [hw]
    · simp [hr]
   exact ⟨n_c,Nat.lt_succ_self _,by rwa [heq]⟩
 | succ w ihw =>
  intro n_c h hw hn_c
  cases n_c with
  | zero=>simp [rmReachN] at hn_c;have:=hn_c.1;rw [hloop_len] at this;omega
  | succ n_c =>
   obtain ⟨m2,hm2,hr2⟩:=hn_c
   have hst:rmStep loop (off,h) (off,update h reg w):=by simp [rmStep,hget,hw]
   have:=z0w hst hm2;subst this
   obtain ⟨n_d,hlt_d,hd⟩:=ihw n_c (update h reg w) (by simp) hr2
   exact ⟨n_d,by omega,by simpa using hd⟩
private lemma z1S (loop:List z6) (off reg:ℕ) (g g':ℕ → ℕ) (n_rem:ℕ)
 (hget:loop[off]?=some (.inr (reg,off+3,off+1)))
 (hloop_len:loop.length=off+3)
 (hg0:g reg=0)
 (hl_run:rmReachN loop n_rem (off,g) (loop.length,g')):g'=g:=by
 cases n_rem with
 | zero=>simp [rmReachN] at hl_run;have:=hl_run.1;rw [hloop_len] at this;omega
 | succ n_r =>
  obtain ⟨m1,hm1,hrest⟩:=hl_run
  have hs:rmStep loop (off,g) (off+3,g):=by simp [rmStep,hget,hg0]
  have:=z0w hs hm1;subst this
  exact zO (rmReachN_iff.mpr ⟨n_r,by rwa [← hloop_len] at hrest⟩) ReflTransGen.refl
private lemma z1R (loop:List z6) (off reg sk:ℕ) (v':ℕ)
 (g g':ℕ → ℕ) (n_rem:ℕ)
 (hget0:loop[off]?=some (.inr (reg,off+3,off+1)))
 (hget1:loop[off+1]?=some (.inr (reg,off+2,off+1)))
 (hget2:loop[off+2]?=some (.inl (sk,0)))
 (hloop_len:loop.length=off+3)
 (hg0:g reg=0)
 (hl_run:rmReachN loop n_rem (off,update g reg (v'+1)) (loop.length,g')) :
 ∃ n_d,n_d < n_rem ∧ rmReachN loop n_d (0,update g sk (g sk+1)) (loop.length,g'):=by
 cases n_rem with
 | zero=>simp [rmReachN] at hl_run;have:=hl_run.1;rw [hloop_len] at this;omega
 | succ n_r =>
  obtain ⟨m1,hm1,hrest⟩:=hl_run
  have hs:rmStep loop (off,update g reg (v'+1)) (off+1,update g reg v'):=by
   simp [rmStep,hget0]
  have:=z0w hs hm1;subst this
  obtain ⟨n_d,hlt_d,hd⟩:=z2g loop (off+1) reg hget1 (by omega) g' v' n_r
   (update g reg v') (by simp) hrest
  have hcl_eq:update (update g reg v') reg 0=g:=by
   ext r;by_cases hr:r=reg;· subst hr;simp [hg0]
   · simp [hr]
  rw [hcl_eq] at hd
  cases n_d with
  | zero=>simp [rmReachN] at hd;have:=hd.1;rw [hloop_len] at this;omega
  | succ n_d =>
   obtain ⟨m3,hm3,hr3⟩:=hd
   have hinc:rmStep loop (off+2,g) (0,update g sk (g sk+1)):=by
    simp [rmStep,hget2]
   have:=z0w hinc hm3;subst this
   exact ⟨n_d,by omega,hr3⟩
private lemma z3c (p:List z6) {s0 s1 s2 s3 s4 s5:ℕ × (ℕ → ℕ)}
 (h01:ze p s0 s1) (h12:rmStep p s1 s2)
 (h23:ze p s2 s3) (h34:rmStep p s3 s4) (h45:ze p s4 s5):ze p s0 s5:=
 (h01.tail h12).trans (h23.trans (ReflTransGen.head h34 h45))
private lemma z27 (cf:Nat.Partrec.Code) (body loop:List z6)
 (s_a s_m s_k s_km df:ℕ)
 (hs_ak:s_a ≠ s_k) (hs_mk:s_m ≠ s_k) (hs_kmk:s_km ≠ s_k) (hd_k:df ≠ s_k)
 (hlt_k:s_k < df+1)
 (hloop_len:loop.length=body.length+3)
 (hget0:loop[body.length]?=some (.inr (df+1,body.length+3,body.length+1)))
 (hget2:loop[body.length+2]?=some (.inl (s_k,0)))
 (hsub:∀ j (hj:j < body.length),loop[j+0]?=some (rmShiftPC 0 body[j]))
 (hclear_loop:∀ (v:ℕ) (h:ℕ → ℕ),h (df+1)=v →
  ze loop (body.length+1,h) (body.length+2,update h (df+1) 0))
 (hbody_fwd:∀ (a m k v:ℕ) (g:ℕ → ℕ),
  g s_a=a → g s_m=m → g s_k=k → g s_km=0 → g df=0 →
  (∀ r,df+1 ≤ r → g r=0) →
  v ∈ cf.eval (Nat.pair a (k+m)) →
  ze body (0,g) (body.length,update g (df+1) v)) :
 ∀ (d a m k:ℕ) (g:ℕ → ℕ),
  g s_a=a → g s_m=m → g s_k=k → g s_km=0 → g df=0 →
  (∀ r,df+1 ≤ r → g r=0) →
  0 ∈ cf.eval (Nat.pair a (k+d+m)) →
  (∀ j < d,∃ v ≠ 0,v ∈ cf.eval (Nat.pair a (k+j+m))) →
  ze loop (0,g) (loop.length,update g s_k (k+d)):=by
 intro d;induction d with
 | zero =>
  intro a m k g hga hgm hgk hgkm hgdf hgz h0 _
  simp only[add_zero] at h0
  have hb:ze loop (0,g) (body.length,update g (df+1) 0):=by
   simpa only [add_zero] using z0f (big:=loop) (off:=0) hsub (hbody_fwd a m k 0 g hga hgm hgk hgkm hgdf hgz h0)
  have heq:update g (df+1) 0=g:=by
   ext r;by_cases hr:r=df+1;· subst hr;simp [hgz (df+1) le_rfl]
   · simp [hr]
  rw [heq] at hb
  have hs:rmStep loop (body.length,g) (body.length+3,g):=by simp [rmStep,hget0,hgz (df+1) le_rfl]
  have hg_eq:update g s_k k=g:=by
   ext r;by_cases hr:r=s_k;· subst hr;simp [hgk]
   · simp [hr]
  rw [hloop_len,add_zero,hg_eq];exact hb.tail hs
 | succ d ih =>
  intro a m k g hga hgm hgk hgkm hgdf hgz h0 hall
  obtain ⟨v,hvne,hv⟩:=hall 0 (Nat.succ_pos d)
  simp only[add_zero] at hv
  have hb:ze loop (0,g) (body.length,update g (df+1) v):=by
   simpa only [add_zero] using z0f (big:=loop) (off:=0) hsub (hbody_fwd a m k v g hga hgm hgk hgkm hgdf hgz hv)
  have hs:rmStep loop (body.length,update g (df+1) v)
   (body.length+1,update g (df+1) (v - 1)):=by simp [rmStep,hget0,hvne]
  have hcl:=hclear_loop (v - 1) (update g (df+1) (v - 1)) (by simp)
  have hcl_eq:update (update g (df+1) (v - 1)) (df+1) 0=g:=by
   ext r;by_cases hr:r=df+1;· subst hr;simp [hgz (df+1) le_rfl]
   · simp [hr]
  rw [hcl_eq] at hcl
  have hinc:rmStep loop (body.length+2,g) (0,update g s_k (k+1)):=by
   simp [rmStep,hget2,hgk]
  have hrest:=ih a m (k+1) (update g s_k (k+1))
   (by simp [hs_ak,hga]) (by simp [hs_mk,hgm]) (by simp)
   (by simp [hs_kmk,hgkm]) (by simp [hd_k,hgdf])
   (fun r hr=>by simp [show r ≠ s_k by omega,hgz r hr])
   (by simpa [show k+1+d=k+(d+1) by omega] using h0)
   (fun j hj=>by simpa [show k+1+j=k+(j+1) by omega] using hall (j+1) (by omega))
  have heq:update (update g s_k (k+1)) s_k (k+1+d) =
   update g s_k (k+(d+1)):=by
   ext r;by_cases hr:r=s_k;· subst hr;simp;omega
   · simp [hr]
  rw [heq] at hrest
  exact (hb.tail hs).trans (hcl.trans (ReflTransGen.head hinc hrest))
set_option maxHeartbeats 400000 in
private lemma z1q (cf:Nat.Partrec.Code) (ihf:CodeSpec cf) :
 CodeSpec (.rfind' cf):=by
 let pf:=zg cf
 let s_a:=2;let s_m:=3;let s_k:=4;let s_km:=5
 let df:=6;let tmp:=6+rmMaxReg pf;let base:=tmp+1
 let body:=
  rmSeq (rmAddTo s_k s_km tmp)
   (rmSeq (rmAddTo s_m s_km tmp)
    (rmSeq (rmPair s_a s_km df base)
     (rmSeq (rmClear s_km)
      (rmSeq (pf.map (rmShiftReg df))
       (rmClear df)))))
 let loop:=body++[.inr (df+1,body.length+3,body.length+1),
  .inr (df+1,body.length+2,body.length+1),
  .inl (s_k,0)]
 have hrf:=zP pf
 have hloop_len:loop.length=body.length+3:=by simp [loop]
 have hsub_body:∀ j (hj:j < body.length),loop[j]?=some (rmShiftPC 0 body[j]):=by
  intro j hj;simp [loop,List.getElem?_append_left hj,hj];cases body[j] <;> rfl
 have hclear_loop:∀ (v:ℕ) (h:ℕ → ℕ),h (df+1)=v →
  ze loop (body.length+1,h) (body.length+2,update h (df+1) 0):=
  z2q loop (body.length+1) (df+1) (by simp [loop])
 have hbody_fwd:∀ (a m k v:ℕ) (g:ℕ → ℕ),
  g s_a=a → g s_m=m → g s_k=k → g s_km=0 → g df=0 →
  (∀ r,df+1 ≤ r → g r=0) →
  v ∈ cf.eval (Nat.pair a (k+m)) →
  ze body (0,g) (body.length,update g (df+1) v):=by
  intro a m k v g hga hgm hgk hgkm hgdf hgz hv
  have h1:=z0t (a:=s_k) (b:=s_km) (t:=tmp) (by omega) (by omega) (by omega)
   (f:=g) (hgz tmp (by omega))
  let g1:=update g s_km k
  have h2:=z0t (a:=s_m) (b:=s_km) (t:=tmp) (by omega) (by omega) (by omega)
   (f:=g1) (by simp [g1,show tmp ≠ s_km by omega,hgz tmp (by omega)])
  let g2:=update g s_km (k+m)
  have h3:=z0O (a:=s_a) (b:=s_km) (out:=df) (base:=base)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (f:=g2)
   (fun r hr=>by simp [g2,show r ≠ s_km by omega,hgz r (by omega)])
  let g3:=update g2 df (Nat.pair a (k+m))
  have h4:=zm s_km g3
  let g4:=update (update g df (Nat.pair a (k+m))) s_km 0
  have h5:=z01 (p:=pf) (d:=df) (x:=Nat.pair a (k+m)) (y:=v)
   (fun h hh0 hhz=>ihf.1 _ v h hh0 hhz hv) (f:=g4)
   (by simp [g4,show df ≠ s_km by omega])
   (fun r hr1 hr2=>by simp [g4,show r ≠ s_km by omega,show r ≠ df by omega,hgz r hr1])
  have h6:=zm df (update g4 (df+1) v)
  have heq:update (update g4 (df+1) v) df 0=update g (df+1) v:=by
   ext r;by_cases c1:r=df;· subst c1;simp [hgdf]
   · by_cases c2:r=df+1;· subst c2;simp [c1]
     · by_cases c3:r=s_km;· subst c3;simp [g4,c1,c2,hgkm]
       · simp [g4,c1,c2,c3]
  have h4_eq:update g3 s_km 0=g4:=by
   ext r;by_cases c1:r=s_km;· subst c1;simp [g4]
   · by_cases c2:r=df;· subst c2;simp [g4,g3,c1]
     · simp [g4,g3,g2,c1,c2]
  have h2_eq:update g1 s_km (g1 s_km+g1 s_m)=g2:=by
   ext r;by_cases c1:r=s_km;· subst c1;simp [g2,g1,hgm,show s_m ≠ s_km by omega]
   · simp [g2,g1,c1]
  exact z9 (by simpa [g1,hgkm,hgk] using h1)
   (z9 (by rwa [h2_eq] at h2)
    (z9 (by simpa [g3,g2,hga,show s_a ≠ s_km by omega] using h3)
     (z9 (by rwa [h4_eq] at h4) (z9 (by simpa [List.length_map] using h5) (by rwa [heq] at h6)))))
 have hbody_bwd:∀ (a m k:ℕ) (g g':ℕ → ℕ),
  g s_a=a → g s_m=m → g s_k=k → g s_km=0 → g df=0 →
  (∀ r,df+1 ≤ r → g r=0) →
  ze body (0,g) (body.length,g') →
  ∃ v ∈ cf.eval (Nat.pair a (k+m)),g'=update g (df+1) v:=by
  intro a m k g g' hga hgm hgk hgkm hgdf hgz hrun
  have h1:=z0t (a:=s_k) (b:=s_km) (t:=tmp) (by omega) (by omega) (by omega)
   (f:=g) (hgz tmp (by omega))
  let g1:=update g s_km k
  have h2:=z0t (a:=s_m) (b:=s_km) (t:=tmp) (by omega) (by omega) (by omega)
   (f:=g1) (by simp [g1,show tmp ≠ s_km by omega,hgz tmp (by omega)])
  let g2:=update g s_km (k+m)
  have h3:=z0O (a:=s_a) (b:=s_km) (out:=df) (base:=base)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (f:=g2)
   (fun r hr=>by simp [g2,show r ≠ s_km by omega,hgz r (by omega)])
  let g3:=update g2 df (Nat.pair a (k+m))
  have h4:=zm s_km g3
  let g4:=update (update g df (Nat.pair a (k+m))) s_km 0
  have h2_eq:update g1 s_km (g1 s_km+g1 s_m)=g2:=by
   ext r;by_cases c1:r=s_km;· subst c1;simp [g2,g1,hgm,show s_m ≠ s_km by omega]
   · simp [g2,g1,c1]
  have h4_eq:update g3 s_km 0=g4:=by
   ext r;by_cases c1:r=s_km;· subst c1;simp [g4]
   · by_cases c2:r=df;· subst c2;simp [g4,g3,c1]
     · simp [g4,g3,g2,c1,c2]
  have hr1:=(zy (by simpa [g1,hgkm,hgk] using h1)).mp hrun
  have hr2:=(zy (by rwa [h2_eq] at h2)).mp hr1
  have hr3:=(zy (by simpa [g3,g2,hga,show s_a ≠ s_km by omega] using h3)).mp hr2
  have hr4:=(zy (by rwa [h4_eq] at h4)).mp hr3
  obtain ⟨g5',h5',_⟩:=zY (zo df (zt cf)) hr4
  rw [List.length_map] at h5'
  obtain ⟨h1f,hh1f⟩:=z02 (p:=pf) (d:=df)
   (f:=g4)
   (fun r hr1 hr2=>by simp [g4,show r ≠ s_km by omega,show r ≠ df by omega,hgz r hr1]) h5'
  obtain ⟨v,hv,_⟩:=ihf.2 (Nat.pair a (k+m)) _ h1f
   (by simp [g4,show df ≠ s_km by omega]) (by intro r hr;simp [show r ≠ 0 by omega]) hh1f
  exact ⟨v,hv,zO hrun (hbody_fwd a m k v g hga hgm hgk hgkm hgdf hgz hv)⟩
 have hloop_fwd:∀ (d a m k:ℕ) (g:ℕ → ℕ),
  g s_a=a → g s_m=m → g s_k=k → g s_km=0 → g df=0 →
  (∀ r,df+1 ≤ r → g r=0) →
  0 ∈ cf.eval (Nat.pair a (k+d+m)) →
  (∀ j < d,∃ v ≠ 0,v ∈ cf.eval (Nat.pair a (k+j+m))) →
  ze loop (0,g) (loop.length,update g s_k (k+d)):=
  z27 cf body loop s_a s_m s_k s_km df
   (by omega) (by omega) (by omega) (by omega) (by omega)
   hloop_len (by simp [loop]) (by simp [loop]) hsub_body hclear_loop hbody_fwd
 have hloop_bwd:∀ (n_steps:ℕ) (a m k:ℕ) (g g':ℕ → ℕ),
  g s_a=a → g s_m=m → g s_k=k → g s_km=0 → g df=0 →
  (∀ r,df+1 ≤ r → g r=0) →
  rmReachN loop n_steps (0,g) (loop.length,g') →
  ∃ d:ℕ,0 ∈ cf.eval (Nat.pair a (k+d+m)) ∧
   (∀ j < d,∃ v ≠ 0,v ∈ cf.eval (Nat.pair a (k+j+m))) ∧
   g'=update g s_k (k+d):=by
  intro n_steps
  induction n_steps using Nat.strong_induction_on with
  | h ns ih =>
   intro a m k g g' hga hgm hgk hgkm hgdf hgz hrun
   have hwf_b:rmWellFormed body:=
    z1 (zM _ _ _)
     (z1 (zM _ _ _)
      (z1 (zU _ _ _ _)
       (z1 (z7 _)
        (z1 (zo _ (zt cf))
         (z7 _)))))
   have hbody_pos:0 < body.length:=by simp [body,rmSeq,rmAddTo]
   obtain ⟨h_end,n_rem,hlt_rem,hb_run,hl_run⟩:=
    z2R body loop hwf_b hsub_body hloop_len g' ns 0 g hbody_pos hrun
   obtain ⟨v,hv,hh_end⟩:=hbody_bwd a m k g h_end hga hgm hgk hgkm hgdf hgz hb_run
   subst hh_end
   cases v with
   | zero =>
    have heq:update g (df+1) 0=g:=by
     ext r;by_cases hr:r=df+1;· subst hr;simp [hgz (df+1) le_rfl]
     · simp [hr]
    rw [heq] at hl_run
    have hg_eq:g'=g:=z1S loop body.length (df+1) g g' n_rem
     (by simp [loop]) hloop_len (hgz (df+1) le_rfl) hl_run
    refine ⟨0,by simpa using hv,fun j hj=>by omega,?_⟩
    rw [hg_eq];ext r;by_cases hr:r=s_k;· subst hr;simp [hgk]
    · simp [hr]
   | succ v' =>
    obtain ⟨n_d,hlt_d,hd⟩:=z1R loop body.length (df+1) s_k v' g g' n_rem
     (by simp [loop]) (by simp [loop]) (by simp [loop]) hloop_len (hgz (df+1) le_rfl) hl_run
    rw [hgk] at hd
    obtain ⟨d,h0d,halld,hg'⟩:=ih n_d (by omega) a m (k+1) (update g s_k (k+1)) g'
     (by simp [s_a,s_k,hga]) (by simp [s_m,s_k,hgm]) (by simp)
     (by simp [s_km,s_k,hgkm]) (by simp [df,s_k,hgdf])
     (fun r hr=>by simp [show r ≠ s_k by omega,hgz r hr]) hd
    refine ⟨d+1,by simpa [show k+(d+1)=k+1+d by omega] using h0d,?_,?_⟩
    · intro j hj;cases j with
      | zero=>exact ⟨v'+1,Nat.succ_ne_zero _,by simpa using hv⟩
      | succ j=>exact by simpa [show k+(j+1)=k+1+j by omega] using halld j (by omega)
    · rw [hg'];ext r;by_cases hr:r=s_k;· subst hr;simp;omega
      · simp [hr]
 have hfwd:∀ x y (f:ℕ → ℕ),f 0=x → (∀ r,1 ≤ r → f r=0) →
  y ∈ (Nat.Partrec.Code.rfind' cf).eval x →
  ze (zg (.rfind' cf)) (0,f) ((zg (.rfind' cf)).length,update f 1 y):=by
  intro x y f hf0 hfz hy
  simp only[Nat.Partrec.Code.eval,Nat.unpaired,Part.mem_map_iff] at hy
  obtain ⟨d,hd,rfl⟩:=hy
  obtain ⟨hd_t,hd_f⟩:=(Nat.mem_rfind (p:=fun n=>(fun m=>decide (m=0)) <$> cf.eval (Nat.pair (Nat.unpair x).1 (n+(Nat.unpair x).2)))).mp hd
  have ⟨v0,hv0,hveq⟩:=(Part.mem_map_iff _).mp hd_t
  simp only[decide_eq_true_eq] at hveq;subst hveq
  have hd_f':∀ j < d,∃ v,v ∈ cf.eval (Nat.pair (Nat.unpair x).1 (j+(Nat.unpair x).2)) ∧ v ≠ 0:=by
   intro j hj
   obtain ⟨v,hv,hve⟩:=(Part.mem_map_iff _).mp (hd_f hj)
   exact ⟨v,hv,by simpa only [decide_eq_false_iff_not] using hve⟩
  set a:=(Nat.unpair x).1;set m:=(Nat.unpair x).2
  have h1:=z0F (x:=0) (a:=s_a) (b:=s_m) (base:=base)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (f:=f) (fun r hr=>hfz r (by omega))
  let f1:=update (update f s_a a) s_m m
  have h2:=hloop_fwd d a m 0 f1
   (by simp [f1,s_a,s_m]) (by simp [f1])
   (by simp [f1,show s_k ≠ s_m by omega,show s_k ≠ s_a by omega,hfz s_k (by omega)])
   (by simp [f1,show s_km ≠ s_m by omega,show s_km ≠ s_a by omega,hfz s_km (by omega)])
   (by simp [f1,show df ≠ s_m by omega,show df ≠ s_a by omega,hfz df (by omega)])
   (fun r hr=>by simp [f1,show r ≠ s_m by omega,show r ≠ s_a by omega,hfz r (by omega)])
   (by simpa using hv0)
   (fun j hj=>by obtain ⟨v,hv,hne⟩:=hd_f' j hj;exact ⟨v,hne,by simpa using hv⟩)
  let f2:=update f1 s_k d
  have hcl:=z9 (zm 1 f2)
   (z9 (z0o (a:=s_k) (b:=1) (by omega) _)
    (z9 (z0o (a:=s_m) (b:=1) (by omega) _) (zm s_a _)))
  have heq_fin:update (update (update (update (update
   (update f2 1 0) s_k 0) 1 (update f2 1 0 1+update f2 1 0 s_k)) s_m 0) 1
   (update (update (update f2 1 0) s_k 0) 1
    (update f2 1 0 1+update f2 1 0 s_k) 1 +
    update (update (update f2 1 0) s_k 0) 1
     (update f2 1 0 1+update f2 1 0 s_k) s_m)) s_a 0 =
   update f 1 (d+m):=by
   ext r
   by_cases c1:r=s_a;· subst c1;simp [show s_a ≠ 1 by omega,hfz s_a (by omega)]
   · by_cases c2:r=1;· subst c2;simp [f2,f1,c1,s_a,s_m,s_k,show s_k ≠ 1 by omega,show s_m ≠ 1 by omega]
     · by_cases c3:r=s_m;· subst c3;simp [c1,c2,s_a,s_m,s_k,hfz s_m (by omega)]
       · by_cases c4:r=s_k;· subst c4;simp [c1,c2,c3,s_a,s_m,s_k,hfz s_k (by omega)]
         · simp [f2,f1,c1,c2,c3,c4]
  rw [heq_fin] at hcl
  exact z9 (by simpa [f1,a,m,hf0] using h1) (z9 (by simpa only [zero_add] using h2) hcl)
 refine ⟨hfwd,fun x f g hf0 hfz hrun=>?_⟩
 set a:=(Nat.unpair x).1;set m:=(Nat.unpair x).2
 have h1:=z0F (x:=0) (a:=s_a) (b:=s_m) (base:=base)
  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  (f:=f) (fun r hr=>hfz r (by omega))
 let f1:=update (update f s_a a) s_m m
 have hr1:=(zy (by simpa [f1,a,m,hf0] using h1)).mp hrun
 have hwf_body:rmWellFormed body:=
  z1 (zM s_k s_km tmp)
   (z1 (zM s_m s_km tmp)
    (z1 (zU s_a s_km df base)
     (z1 (z7 s_km)
      (z1 (zo df (zt cf)) (z7 df)))))
 have hwf_loop:rmWellFormed loop:=by
  intro ins hi
  simp only[loop,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with hmem | rfl | rfl | rfl
  · have:=hwf_body ins hmem;cases ins <;> simp [loop] at this ⊢ <;> omega
  · simp [loop]
  · simp [loop]
  · simp [loop]
 obtain ⟨f2',h2',_⟩:=zY hwf_loop hr1
 obtain ⟨ns,hns⟩:=rmReachN_iff.mp h2'
 obtain ⟨d,h0d,halld,_⟩:=hloop_bwd ns a m 0 f1 f2'
  (by simp [f1,s_a,s_m]) (by simp [f1])
  (by simp [f1,show s_k ≠ s_m by omega,show s_k ≠ s_a by omega,hfz s_k (by omega)])
  (by simp [f1,show s_km ≠ s_m by omega,show s_km ≠ s_a by omega,hfz s_km (by omega)])
  (by simp [f1,show df ≠ s_m by omega,show df ≠ s_a by omega,hfz df (by omega)])
  (fun r hr=>by simp [f1,show r ≠ s_m by omega,show r ≠ s_a by omega,hfz r (by omega)]) hns
 have hmem:d+m ∈ (Nat.Partrec.Code.rfind' cf).eval x:=by
  simp only[Nat.Partrec.Code.eval,Nat.unpaired,Part.mem_map_iff]
  refine ⟨d,(Nat.mem_rfind (p:=fun n=>(fun m=>decide (m=0)) <$> cf.eval (Nat.pair (Nat.unpair x).1 (n+(Nat.unpair x).2)))).mpr ⟨?_,?_⟩,rfl⟩
  · exact (Part.mem_map_iff _).mpr ⟨0,by simpa using h0d,by simp⟩
  · intro j hj;obtain ⟨v,hne,hv⟩:=halld j hj
    exact (Part.mem_map_iff _).mpr ⟨v,by simpa using hv,by simp [hne]⟩
 exact ⟨d+m,hmem,zO hrun (hfwd x (d+m) f hf0 hfz hmem)⟩
end CompileCode
theorem z1y (c:Nat.Partrec.Code) :
 (∀ x y (f:ℕ → ℕ),f 0=x → (∀ r,1 ≤ r → f r=0) →
  y ∈ c.eval x → ze (zg c) (0,f) ((zg c).length,update f 1 y)) ∧
 (∀ x (f g:ℕ → ℕ),f 0=x → (∀ r,1 ≤ r → f r=0) →
  ze (zg c) (0,f) ((zg c).length,g) →
  ∃ y ∈ c.eval x,g=update f 1 y):=by
 change CodeSpec c
 induction c with
 | zero =>
  have hfwd:∀ x y (f:ℕ → ℕ),f 0=x → (∀ r,1 ≤ r → f r=0) → y ∈ Nat.Partrec.Code.zero.eval x →
   ze (zg .zero) (0,f) ((zg .zero).length,update f 1 y):=by
   intro x y f _ hfz hy
   have hy0:y=0:=by
    change y ∈ Part.some 0 at hy
    exact Part.mem_some_iff.mp hy
   subst hy0
   rw [show zg .zero=rmClear 1 from rfl];simpa [rmClear,hfz 1 le_rfl] using zm 1 f
  refine ⟨hfwd,fun x f g hf0 hfz hrun=>?_⟩
  have h0m:0 ∈ Nat.Partrec.Code.zero.eval x:=by
   change (0:ℕ) ∈ Part.some 0;exact Part.mem_some 0
  exact ⟨0,h0m,zO hrun (hfwd x 0 f hf0 hfz h0m)⟩
 | succ =>
  have hfwd:∀ x y (f:ℕ → ℕ),f 0=x → (∀ r,1 ≤ r → f r=0) → y ∈ Nat.Partrec.Code.succ.eval x →
   ze (zg .succ) (0,f) ((zg .succ).length,update f 1 y):=by
   intro x y f hf0 hfz hy
   obtain rfl:y=x+1:=by simpa [Nat.Partrec.Code.eval] using hy
   have hc:=zT (a:=0) (b:=1) (t:=2) (by omega) (by omega) (by omega) (f:=f) (hfz 2 (by omega))
   have hi:ze [.inl (1,1)] (0,update f 1 (f 0)) (1,update f 1 (f 0+1)):=
    ReflTransGen.single (by simp [rmStep])
   simpa [zg,hf0] using z9 hc hi
  refine ⟨hfwd,fun x f g hf0 hfz hrun=>?_⟩
  exact ⟨x+1,by simp [Nat.Partrec.Code.eval],zO hrun (hfwd x (x+1) f hf0 hfz (by simp [Nat.Partrec.Code.eval]))⟩
 | left =>
  have hfwd:∀ x y (f:ℕ → ℕ),f 0=x → (∀ r,1 ≤ r → f r=0) → y ∈ Nat.Partrec.Code.left.eval x →
   ze (zg .left) (0,f) ((zg .left).length,update f 1 y):=by
   intro x y f hf0 hfz hy
   simp only[Nat.Partrec.Code.eval,Part.mem_coe,Part.mem_some_iff] at hy
   have hy':(Nat.unpair x).1=y:=by obtain ⟨_,rfl⟩:=hy;rfl
   have hu:=z0F (x:=0) (a:=1) (b:=2) (base:=3) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (f:=f) (fun r hr=>hfz r (by omega))
   have hc:=zm 2 (update (update f 1 (Nat.unpair (f 0)).1) 2 (Nat.unpair (f 0)).2)
   have heq:update (update (update f 1 (Nat.unpair (f 0)).1) 2 (Nat.unpair (f 0)).2) 2 0 =
    update f 1 y:=by
    ext r;by_cases h1:r=2;· subst h1;simp [hfz 2 (by omega)]
    · by_cases h2:r=1;· subst h2;simp [hf0,hy']
      · simp [h1,h2]
   exact z9 hu (by rwa [heq] at hc)
  refine ⟨hfwd,fun x f g hf0 hfz hrun=>?_⟩
  exact ⟨(Nat.unpair x).1,by simp [Nat.Partrec.Code.eval],
   zO hrun (hfwd x _ f hf0 hfz (by simp [Nat.Partrec.Code.eval]))⟩
 | right =>
  have hfwd:∀ x y (f:ℕ → ℕ),f 0=x → (∀ r,1 ≤ r → f r=0) → y ∈ Nat.Partrec.Code.right.eval x →
   ze (zg .right) (0,f) ((zg .right).length,update f 1 y):=by
   intro x y f hf0 hfz hy
   simp only[Nat.Partrec.Code.eval,Part.mem_coe,Part.mem_some_iff] at hy
   have hy':(Nat.unpair x).2=y:=by obtain ⟨_,rfl⟩:=hy;rfl
   have hu:=z0F (x:=0) (a:=2) (b:=1) (base:=3) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (f:=f) (fun r hr=>hfz r (by omega))
   have hc:=zm 2 (update (update f 2 (Nat.unpair (f 0)).1) 1 (Nat.unpair (f 0)).2)
   have heq:update (update (update f 2 (Nat.unpair (f 0)).1) 1 (Nat.unpair (f 0)).2) 2 0 =
    update f 1 y:=by
    ext r;by_cases h1:r=2;· subst h1;simp [hfz 2 (by omega)]
    · by_cases h2:r=1;· subst h2;simp [hf0,hy']
      · simp [h1,h2]
   exact z9 hu (by rwa [heq] at hc)
  refine ⟨hfwd,fun x f g hf0 hfz hrun=>?_⟩
  exact ⟨(Nat.unpair x).2,by simp [Nat.Partrec.Code.eval],
   zO hrun (hfwd x _ f hf0 hfz (by simp [Nat.Partrec.Code.eval]))⟩
 | pair cf cg ihf ihg=>exact z1F cf cg ihf ihg
 | comp cf cg ihf ihg=>exact z1B cf cg ihf ihg
 | prec cf cg ihf ihg=>exact z1v cf cg ihf ihg
 | rfind' cf ihf=>exact z1q cf ihf
section CounterMachines
noncomputable def nextPrime (n:ℕ):ℕ:=Nat.find (Nat.exists_infinite_primes n)
lemma z11 (n:ℕ):n ≤ nextPrime n ∧ (nextPrime n).Prime:=
 Nat.find_spec (Nat.exists_infinite_primes n)
lemma computable_nextPrime:Computable nextPrime:=by
 have hdec:Primrec₂ (fun n k:ℕ=>decide (n ≤ k ∧ k.Prime)):=by
  have hiff:∀ k:ℕ,k.Prime ↔
   2 ≤ k ∧ (List.range k).foldl (fun acc d=>acc && !(decide (2 ≤ d ∧ k % d=0))) true=true:=by
   intro k
   have hfold:∀ (l:List ℕ) (b:Bool),
    l.foldl (fun acc d=>acc && !(decide (2 ≤ d ∧ k % d=0))) b=true ↔
     b=true ∧ ∀ d ∈ l,¬ (2 ≤ d ∧ k % d=0):=by
    intro l;induction l with
    | nil=>intro b;simp
    | cons x xs ih =>
     intro b;simp only[List.foldl_cons,ih,Bool.and_eq_true,Bool.not_eq_true',
      decide_eq_false_iff_not,List.mem_cons,forall_eq_or_imp,and_assoc]
   rw [hfold];simp only[true_and]
   constructor
   · intro hk;refine ⟨hk.two_le,fun d hd ⟨hd2,hmod⟩=>?_⟩
     have hlt:d < k:=List.mem_range.mp hd
     have hdk:d ∣ k:=Nat.dvd_of_mod_eq_zero hmod
     rcases hk.eq_one_or_self_of_dvd d hdk with rfl | rfl <;> omega
   · rintro ⟨hk2,hall⟩
     rw [Nat.prime_def_lt']
     refine ⟨hk2,fun m hm2 hlt hdvd=>?_⟩
     exact (hall m (List.mem_range.mpr hlt)) ⟨hm2,Nat.mod_eq_zero_of_dvd hdvd⟩
  have hstep:Primrec₂ (fun (k:ℕ) (p:Bool × ℕ) =>
   p.1 && !(decide (2 ≤ p.2 ∧ k % p.2=0))):=by
   have hd2:Primrec fun q:ℕ × (Bool × ℕ)=>decide (2 ≤ q.2.2):=
    Primrec.nat_le.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd) |>.decide
   have hmod:Primrec fun q:ℕ × (Bool × ℕ)=>decide (q.1 % q.2.2=0):=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
     (Primrec.const 0) |>.decide
   have hbad:Primrec fun q:ℕ × (Bool × ℕ)=>decide (2 ≤ q.2.2 ∧ q.1 % q.2.2=0):=
    (Primrec.and.comp hd2 hmod).of_eq fun q=>by
     by_cases h1:2 ≤ q.2.2 <;> by_cases h2:q.1 % q.2.2=0 <;> simp [h1,h2]
   exact Primrec.and.comp (Primrec.fst.comp Primrec.snd) (Primrec.not.comp hbad)
  have hprime_fold:Primrec fun k:ℕ =>
   (List.range k).foldl (fun acc d=>acc && !(decide (2 ≤ d ∧ k % d=0))) true:=
   Primrec.list_foldl Primrec.list_range (Primrec.const true) hstep
  have hprime_b:Primrec fun k:ℕ=>decide k.Prime:=by
   have h1:Primrec fun k:ℕ=>decide (2 ≤ k):=
    (Primrec.nat_le.comp (Primrec.const 2) Primrec.id).decide
   have h2:Primrec fun k:ℕ =>
    decide ((List.range k).foldl (fun acc d=>acc && !(decide (2 ≤ d ∧ k % d=0))) true=true):=
    (Primrec.eq.comp hprime_fold (Primrec.const true)).decide
   exact (Primrec.and.comp h1 h2).of_eq fun k=>by
    apply Bool.eq_iff_iff.mpr;simp only[hiff k,decide_eq_true_eq,Bool.and_eq_true]
  exact (Primrec.and.comp
   ((Primrec.nat_le.comp Primrec.fst Primrec.snd).decide)
   (hprime_b.comp Primrec.snd)).of_eq fun p=>by
    by_cases h1:p.1 ≤ p.2 <;> by_cases h2:p.2.Prime <;> simp [h1,h2]
 have hpart:Partrec fun n:ℕ=>Nat.rfind (fun k=>(Part.some (decide (n ≤ k ∧ k.Prime)):Part Bool)):=
  Partrec.rfind hdec.to_comp.partrec
 have heq:∀ n:ℕ,nextPrime n ∈ Nat.rfind (fun k=>(Part.some (decide (n ≤ k ∧ k.Prime)):Part Bool)):=by
  intro n
  apply Nat.mem_rfind.mpr
  refine ⟨by simp [z11 n],fun {m} hm=>?_⟩
  have hmin:=Nat.find_min (Nat.exists_infinite_primes n) hm
  simp [Part.mem_some_iff,hmin]
 exact hpart.of_eq fun n=>Part.eq_some_iff.mpr (heq n)
noncomputable def ithPrime:ℕ → ℕ
 | 0=>2
 | k+1=>nextPrime (ithPrime k+1)
lemma z0e:∀ k:ℕ,(ithPrime k).Prime
 | 0=>Nat.prime_two
 | k+1=>(z11 _).2
lemma z2l (k:ℕ):ithPrime k < ithPrime (k+1):=by
 have:=(z11 (ithPrime k+1)).1;simp only[ithPrime];omega
lemma ithPrime_strictMono:StrictMono ithPrime:=strictMono_nat_of_lt_succ z2l
lemma z30:Function.Injective ithPrime:=ithPrime_strictMono.injective
abbrev zH:=(Fin 2 × ℕ) ⊕ (Fin 2 × ℕ × ℕ)
def cmStep (prog:List zH) (s t:ℕ × ℕ × ℕ):Prop:=
 match prog[s.1]? with
 | some (.inl (⟨0,_⟩,q))=>t=(q,s.2.1+1,s.2.2)
 | some (.inl (⟨1,_⟩,q))=>t=(q,s.2.1,s.2.2+1)
 | some (.inr (⟨0,_⟩,qz,qp)) =>
  if s.2.1=0 then t=(qz,0,s.2.2) else t=(qp,s.2.1 - 1,s.2.2)
 | some (.inr (⟨1,_⟩,qz,qp)) =>
  if s.2.2=0 then t=(qz,s.2.1,0) else t=(qp,s.2.1,s.2.2 - 1)
 | none=>False
def z0p (prog:List zH):ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → Prop:=
 ReflTransGen (cmStep prog)
lemma z28 {prog:List zH} {s t:ℕ × ℕ × ℕ} (h:cmStep prog s t) :
 s.1 < prog.length:=by
 by_contra hge;simp [cmStep,List.getElem?_eq_none (by omega:prog.length ≤ s.1)] at h
def cmTo1CP (cm:List zH):List zD:=
 let qh:=cm.length
 (qh,qh,0) :: (List.range cm.length).flatMap fun q =>
  match (cm[q]?:Option zH) with
  | some (.inl (⟨0,_⟩,r))=>[(r,q,3)]
  | some (.inl (⟨1,_⟩,r))=>[(r,q,4)]
  | some (.inr (⟨0,_⟩,qz,qp))=>[(qz,q,1),(qp,q,5)]
  | some (.inr (⟨1,_⟩,qz,qp))=>[(qz,q,2),(qp,q,6)]
  | none=>[]
theorem z37 (cm:List zH) :
 CPReach (cmTo1CP cm) (cm.length,0) (0,1) ↔
  ∃ c0 c1:ℕ,z0p cm (0,1,0) (cm.length,c0,c1):=by
 have h2_dvd:∀ c0 c1 s:ℕ,2 ∣ 2^c0*3^c1*5^s ↔ 0 < c0:=by
  intro c0 c1 s;constructor
  · intro h
    by_contra h0;push Not at h0;have:c0=0:=by omega
    subst this;simp at h
    rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp h with h1 | h2
    · have:=Nat.prime_two.dvd_of_dvd_pow h1;norm_num at this
    · have:=Nat.prime_two.dvd_of_dvd_pow h2;norm_num at this
  · intro h;exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 2 h.ne') _) _
 have h3_dvd:∀ c0 c1 s:ℕ,3 ∣ 2^c0*3^c1*5^s ↔ 0 < c1:=by
  intro c0 c1 s;constructor
  · intro h
    by_contra h0;push Not at h0;have:c1=0:=by omega
    subst this;simp at h
    rcases Nat.Prime.dvd_mul Nat.prime_three |>.mp h with h1 | h2
    · have:=Nat.prime_three.dvd_of_dvd_pow h1;norm_num at this
    · have:=Nat.prime_three.dvd_of_dvd_pow h2;norm_num at this
  · intro h;exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 h.ne') _) _
 have hstep_bwd:∀ {q r:ℕ} {k:Fin 7} {n m c0 c1 s:ℕ},
  (q,r,k) ∈ cmTo1CP cm → cpStepRel k n m →
  m+1=2^c0*3^c1*5^s →
  (q=cm.length ∧ r=cm.length ∧ k=0) ∨
  ∃ c0' c1' s':ℕ,
   n+1=2^c0'*3^c1'*5^s' ∧ cmStep cm (r,c0,c1) (q,c0',c1'):=by
  intro q r k n m c0 c1 s hmem hs hm
  simp only[cmTo1CP,List.mem_cons,List.mem_flatMap,List.mem_range] at hmem
  rcases hmem with h0 | ⟨q',hq',hmem'⟩
  · simp only[Prod.mk.injEq] at h0;left;exact ⟨h0.1,h0.2.1,h0.2.2⟩
  · right
    have hget:cm[q']?=some cm[q']:=by simp [hq']
    rw [hget] at hmem'
    cases hc:cm[q'] with
    | inl cp =>
     rcases cp with ⟨⟨c,hc2⟩,r'⟩
     have hc01:c=0 ∨ c=1:=by omega
     rcases hc01 with rfl | rfl
     · simp [hc] at hmem';rcases hmem' with ⟨rfl,rfl,rfl⟩
       simp only[cpStepRel] at hs
       refine ⟨c0+1,c1,s,?_,by simp [cmStep,hget,hc]⟩
       calc n+1=2*(m+1):=by omega
        _=2*(2^c0*3^c1*5^s):=by rw [hm]
        _=2^(c0+1)*3^c1*5^s:=by rw [pow_succ];ring
     · simp [hc] at hmem';rcases hmem' with ⟨rfl,rfl,rfl⟩
       simp only[cpStepRel] at hs
       refine ⟨c0,c1+1,s,?_,by simp [cmStep,hget,hc]⟩
       calc n+1=3*(m+1):=by omega
        _=3*(2^c0*3^c1*5^s):=by rw [hm]
        _=2^c0*3^(c1+1)*5^s:=by rw [pow_succ];ring
    | inr cp =>
     rcases cp with ⟨⟨c,hc2⟩,qz,qp⟩
     have hc01:c=0 ∨ c=1:=by omega
     rcases hc01 with rfl | rfl
     · simp [hc] at hmem'
       rcases hmem' with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
       · simp only[cpStepRel] at hs
         have h0:c0=0:=by
          by_contra hne
          have hd:2 ∣ m+1:=by rw [hm];exact (h2_dvd c0 c1 s).mpr (Nat.pos_of_ne_zero hne)
          omega
         refine ⟨0,c1,s,by rw [show n+1=m+1 by omega,hm,h0],by simp [cmStep,hget,hc,h0]⟩
       · simp only[cpStepRel] at hs
         rcases hs with ⟨a,hn,hm'⟩
         have hc0_pos:0 < c0:=by
          have hd:2 ∣ m+1:=⟨a+1,by omega⟩
          rw [hm] at hd;exact (h2_dvd c0 c1 s).mp hd
         have ha_eq:a+1=2^(c0 - 1)*3^c1*5^s:=by
          have h2:2*(a+1)=2*(2^(c0 - 1)*3^c1*5^s):=by
           calc 2*(a+1)=m+1:=by omega
            _=2^c0*3^c1*5^s:=hm
            _=2*(2^(c0 - 1)*3^c1*5^s):=by
             conv_lhs=>rw [show c0=(c0 - 1)+1 by omega,pow_succ]
             ring
          omega
         refine ⟨c0 - 1,c1,s+1,?_,by simp [cmStep,hget,hc,show c0 ≠ 0 by omega]⟩
         calc n+1=5*(a+1):=by omega
          _=5*(2^(c0 - 1)*3^c1*5^s):=by rw [ha_eq]
          _=2^(c0 - 1)*3^c1*5^(s+1):=by rw [pow_succ];ring
     · simp [hc] at hmem'
       rcases hmem' with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
       · simp only[cpStepRel] at hs
         have h0:c1=0:=by
          by_contra hne
          have hd:3 ∣ m+1:=by rw [hm];exact (h3_dvd c0 c1 s).mpr (Nat.pos_of_ne_zero hne)
          omega
         refine ⟨c0,0,s,by rw [show n+1=m+1 by omega,hm,h0],by simp [cmStep,hget,hc,h0]⟩
       · simp only[cpStepRel] at hs
         rcases hs with ⟨a,hn,hm'⟩
         have hc1_pos:0 < c1:=by
          have hd:3 ∣ m+1:=⟨a+1,by omega⟩
          rw [hm] at hd;exact (h3_dvd c0 c1 s).mp hd
         have ha_eq:a+1=2^c0*3^(c1 - 1)*5^s:=by
          have h3:3*(a+1)=3*(2^c0*3^(c1 - 1)*5^s):=by
           calc 3*(a+1)=m+1:=by omega
            _=2^c0*3^c1*5^s:=hm
            _=3*(2^c0*3^(c1 - 1)*5^s):=by
             conv_lhs=>rw [show c1=(c1 - 1)+1 by omega,pow_succ]
             ring
          omega
         refine ⟨c0,c1 - 1,s+1,?_,by simp [cmStep,hget,hc,show c1 ≠ 0 by omega]⟩
         calc n+1=5*(a+1):=by omega
          _=5*(2^c0*3^(c1 - 1)*5^s):=by rw [ha_eq]
          _=2^c0*3^(c1 - 1)*5^(s+1):=by rw [pow_succ];ring
 constructor
 · intro hreach
   have hwalk:∀ {a b:ℕ × ℕ},CPReach (cmTo1CP cm) a b →
    ∀ c0 c1 s:ℕ,b.2+1=2^c0*3^c1*5^s →
    (∃ ec0 ec1:ℕ,z0p cm (b.1,c0,c1) (cm.length,ec0,ec1)) ∨
    (∃ a0 a1 sa:ℕ,a.2+1=2^a0*3^a1*5^sa ∧
     z0p cm (b.1,c0,c1) (a.1,a0,a1)):=by
    intro a b hab
    induction hab with
    | refl x =>
     intro c0 c1 s hx;right;exact ⟨c0,c1,s,hx,ReflTransGen.refl⟩
    | @step q r k n m tgt hmem hs _ ih =>
     intro c0 c1 s htgt
     rcases ih c0 c1 s htgt with hhalt | ⟨r0,r1,sr,hr,hcm⟩
     · exact Or.inl hhalt
     · rcases hstep_bwd hmem hs hr with ⟨hq,hr_eq,_⟩ | ⟨q0,q1,sq,hq,hstep⟩
       · left;exact ⟨r0,r1,hr_eq ▸ hcm⟩
       · right;exact ⟨q0,q1,sq,hq,hcm.tail hstep⟩
   rcases hwalk hreach 1 0 0 (by norm_num) with ⟨ec0,ec1,h⟩ | ⟨a0,a1,_,_,h⟩
   · exact ⟨ec0,ec1,h⟩
   · exact ⟨a0,a1,h⟩
 ·
  rintro ⟨c0,c1,hreach⟩
  have hcomp:∀ {a b:ℕ × ℕ × ℕ},z0p cm a b →
   ∀ s:ℕ,∃ s':ℕ,
    CPReach (cmTo1CP cm) (b.1,2^b.2.1*3^b.2.2*5^s' - 1)
     (a.1,2^a.2.1*3^a.2.2*5^s - 1):=by
   intro a b hab
   induction hab using ReflTransGen.head_induction_on with
   | refl=>intro s;exact ⟨s,CPReach.refl _⟩
   | @head x y hxy _ ih =>
    intro s
    have hx:=z28 hxy
    have hmem_base:∀ (e:List zD),(match (cm[x.1]?:Option zH) with
     | some (.inl (⟨0,_⟩,r))=>[(r,x.1,3)]
     | some (.inl (⟨1,_⟩,r))=>[(r,x.1,4)]
     | some (.inr (⟨0,_⟩,qz,qp))=>[(qz,x.1,1),(qp,x.1,5)]
     | some (.inr (⟨1,_⟩,qz,qp))=>[(qz,x.1,2),(qp,x.1,6)]
     | none=>[])=e → ∀ ed ∈ e,ed ∈ cmTo1CP cm:=by
     intro e he ed hed
     simp only[cmTo1CP,List.mem_cons,List.mem_flatMap,List.mem_range]
     right;exact ⟨x.1,hx,by rwa [he]⟩
    simp only[cmStep] at hxy
    have hget:cm[x.1]?=some cm[x.1]:=by simp [hx]
    rw [hget] at hxy
    have hpos:∀ a b c:ℕ,1 ≤ 2^a*3^b*5^c:=fun a b c =>
     Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
      (Nat.pow_pos (by omega))
    cases hc:cm[x.1] with
    | inl cp =>
     rcases cp with ⟨⟨c,hc2⟩,r⟩
     have:c=0 ∨ c=1:=by omega
     rcases this with rfl | rfl
     · simp [hc] at hxy;subst hxy
       obtain ⟨s',hs'⟩:=ih s
       refine ⟨s',hs'.trans (CPReach.single (k:=3) (hmem_base [(r,x.1,3)] (by simp [hget,hc]) _ (by simp)) ?_)⟩
       simp only[cpStepRel]
       have h1:=hpos x.2.1 x.2.2 s
       have h2:2^(x.2.1+1)*3^x.2.2*5^s=2*(2^x.2.1*3^x.2.2*5^s):=by
        rw [pow_succ];ring
       omega
     · simp [hc] at hxy;subst hxy
       obtain ⟨s',hs'⟩:=ih s
       refine ⟨s',hs'.trans (CPReach.single (k:=4) (hmem_base [(r,x.1,4)] (by simp [hget,hc]) _ (by simp)) ?_)⟩
       simp only[cpStepRel]
       have h1:=hpos x.2.1 x.2.2 s
       have h2:2^x.2.1*3^(x.2.2+1)*5^s=3*(2^x.2.1*3^x.2.2*5^s):=by
        rw [pow_succ];ring
       omega
    | inr cp =>
     rcases cp with ⟨⟨c,hc2⟩,qz,qp⟩
     have:c=0 ∨ c=1:=by omega
     rcases this with rfl | rfl
     · simp [hc] at hxy
       by_cases h0:x.2.1=0
       · simp [h0] at hxy;subst hxy
         obtain ⟨s',hs'⟩:=ih s
         refine ⟨s',hs'.trans (CPReach.single (k:=1) (hmem_base [(qz,x.1,1),(qp,x.1,5)] (by simp [hget,hc]) _ (by simp)) ?_)⟩
         simp only[cpStepRel]
         have h1:=hpos x.2.1 x.2.2 s
         have hnd:¬ 2 ∣ 2^x.2.1*3^x.2.2*5^s:=by rw [h2_dvd];omega
         exact ⟨by rw [h0] at h1 hnd;omega,by rw [h0]⟩
       · simp [h0] at hxy;subst hxy
         obtain ⟨s',hs'⟩:=ih (s+1)
         refine ⟨s',hs'.trans (CPReach.single (k:=5) (hmem_base [(qz,x.1,1),(qp,x.1,5)] (by simp [hget,hc]) _ (by simp)) ?_)⟩
         simp only[cpStepRel]
         have ha:=hpos (x.2.1 - 1) x.2.2 s
         refine ⟨2^(x.2.1 - 1)*3^x.2.2*5^s - 1,?_,?_⟩
         · rw [show 2^(x.2.1 - 1)*3^x.2.2*5^(s+1)=5*(2^(x.2.1 - 1)*3^x.2.2*5^s) by
            rw [pow_succ];ring];omega
         · have hx1:x.2.1=(x.2.1 - 1)+1:=by omega
           rw [show 2^x.2.1*3^x.2.2*5^s=2*(2^(x.2.1 - 1)*3^x.2.2*5^s) by
            conv_lhs=>rw [hx1,pow_succ]
            ring];omega
     · simp [hc] at hxy
       by_cases h0:x.2.2=0
       · simp [h0] at hxy;subst hxy
         obtain ⟨s',hs'⟩:=ih s
         refine ⟨s',hs'.trans (CPReach.single (k:=2) (hmem_base [(qz,x.1,2),(qp,x.1,6)] (by simp [hget,hc]) _ (by simp)) ?_)⟩
         simp only[cpStepRel]
         have h1:=hpos x.2.1 x.2.2 s
         have hnd:¬ 3 ∣ 2^x.2.1*3^x.2.2*5^s:=by rw [h3_dvd];omega
         exact ⟨by rw [h0] at h1 hnd;omega,by rw [h0]⟩
       · simp [h0] at hxy;subst hxy
         obtain ⟨s',hs'⟩:=ih (s+1)
         refine ⟨s',hs'.trans (CPReach.single (k:=6) (hmem_base [(qz,x.1,2),(qp,x.1,6)] (by simp [hget,hc]) _ (by simp)) ?_)⟩
         simp only[cpStepRel]
         have ha:=hpos x.2.1 (x.2.2 - 1) s
         refine ⟨2^x.2.1*3^(x.2.2 - 1)*5^s - 1,?_,?_⟩
         · rw [show 2^x.2.1*3^(x.2.2 - 1)*5^(s+1)=5*(2^x.2.1*3^(x.2.2 - 1)*5^s) by
            rw [pow_succ];ring];omega
         · have hx1:x.2.2=(x.2.2 - 1)+1:=by omega
           rw [show 2^x.2.1*3^x.2.2*5^s=3*(2^x.2.1*3^(x.2.2 - 1)*5^s) by
            conv_lhs=>rw [hx1,pow_succ]
            ring];omega
  obtain ⟨s',hs'⟩:=hcomp hreach 0
  have hdrain:∀ n:ℕ,CPReach (cmTo1CP cm) (cm.length,0) (cm.length,n):=by
   intro n;induction n with
   | zero=>exact CPReach.refl _
   | succ n ih=>exact ih.trans (CPReach.single (q:=cm.length) (r:=cm.length) (k:=0) (by simp [cmTo1CP]) rfl)
  exact (hdrain _).trans (by simpa using hs')
end CounterMachines
section RMTo2CM
lemma z2M {prog:List zH} {s t1 t2:ℕ × ℕ × ℕ}
 (h1:cmStep prog s t1) (h2:cmStep prog s t2):t1=t2:=by
 simp only[cmStep] at h1 h2
 cases hp:prog[s.1]? with
 | none=>simp [hp] at h1
 | some ins =>
  simp [hp] at h1 h2
  cases ins with
  | inl cp =>
   rcases cp with ⟨⟨c,hc⟩,q⟩
   have:c=0 ∨ c=1:=by omega
   rcases this with rfl | rfl <;> simp at h1 h2 <;> exact h1.trans h2.symm
  | inr cp =>
   rcases cp with ⟨⟨c,hc⟩,qz,qp⟩
   have:c=0 ∨ c=1:=by omega
   rcases this with rfl | rfl
   · by_cases h0:s.2.1=0 <;> simp [h0] at h1 h2 <;> exact h1.trans h2.symm
   · by_cases h0:s.2.2=0 <;> simp [h0] at h1 h2 <;> exact h1.trans h2.symm
lemma z3r {prog:List zH} {s:ℕ × ℕ × ℕ} {a1 b1 a2 b2:ℕ}
 (h1:z0p prog s (prog.length,a1,b1))
 (h2:z0p prog s (prog.length,a2,b2)):a1=a2 ∧ b1=b2:=by
 induction h1 using ReflTransGen.head_induction_on with
 | refl =>
  cases h2 using ReflTransGen.head_induction_on with
  | refl=>exact ⟨rfl,rfl⟩
  | head hstep _=>exact absurd (z28 hstep) (by omega)
 | head hstep _ ih =>
  cases h2 using ReflTransGen.head_induction_on with
  | refl=>exact absurd (z28 hstep) (by omega)
  | head hstep2 hrest2 =>
   have:=z2M hstep hstep2;subst this;exact ih hrest2
noncomputable def rmBlockLen:z6 → ℕ
 | .inl (r,_)=>ithPrime r+3
 | .inr (r,_,_)=>3*ithPrime r+3
noncomputable def rmBlockOff (rm:List z6) (i:ℕ):ℕ:=
 ((rm.take i).map rmBlockLen).sum
lemma z2K (rm:List z6):rmBlockOff rm rm.length=(rm.map rmBlockLen).sum:=by
 simp [rmBlockOff]
lemma z1G {rm:List z6} {i:ℕ} (hi:i < rm.length) :
 rmBlockOff rm (i+1)=rmBlockOff rm i+rmBlockLen rm[i]:=by
 simp only[rmBlockOff,List.take_succ_eq_append_getElem hi,List.map_append,List.sum_append,
  List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
def cmMulBlock (off P exit:ℕ):List zH:=
 [.inr (0,off+P+1,off+1)] ++
 ((List.range P).map fun j=>.inl (1,if j+1=P then off else off+j+2)) ++
 [.inr (1,exit,off+P+2),.inl (0,off+P+1)]
@[simp] lemma cmMulBlock_length (off P exit:ℕ):(cmMulBlock off P exit).length=P+3:=by
 simp [cmMulBlock]
def cmDivBlock (off P qz qp:ℕ):List zH:=
 ((List.range P).map fun j =>
  .inr (0,if j=0 then off+P+1 else off+P+3+(P - 1 - j),off+j+1)) ++
 [.inl (1,off)] ++
 [.inr (1,qp,off+P+2),.inl (0,off+P+1)] ++
 ((List.range (P - 1)).map fun i=>.inl (0,off+P+3+i+1)) ++
 [.inr (1,qz,off+2*P+3)] ++
 ((List.range P).map fun i=>.inl (0,if i+1=P then off+2*P+2 else off+2*P+3+i+1))
lemma z2i (off P qz qp:ℕ) (hP:2 ≤ P) :
 (cmDivBlock off P qz qp).length=3*P+3:=by
 simp [cmDivBlock];omega
noncomputable def rmInstrTo2CM (rm:List z6) (i:ℕ) (ins:z6):List zH:=
 let off:=rmBlockOff rm i
 match ins with
 | .inl (r,q)=>cmMulBlock off (ithPrime r) (rmBlockOff rm q)
 | .inr (r,qz,qp)=>cmDivBlock off (ithPrime r) (rmBlockOff rm qz) (rmBlockOff rm qp)
lemma z0M (rm:List z6) (i:ℕ) (ins:z6) :
 (rmInstrTo2CM rm i ins).length=rmBlockLen ins:=by
 cases ins with
 | inl rq=>simp [rmInstrTo2CM,rmBlockLen]
 | inr rqq =>
  exact z2i _ _ _ _ (z0e rqq.1).two_le
noncomputable def rmTo2CM (rm:List z6):List zH:=
 (List.range rm.length).flatMap fun i =>
  match rm[i]? with
  | some ins=>rmInstrTo2CM rm i ins
  | none=>[]
lemma z1Q (rm:List z6):(rmTo2CM rm).length=rmBlockOff rm rm.length:=by
 rw [z2K]
 have h:∀ (l:List ℕ),
  (l.flatMap fun i=>match rm[i]? with | some ins=>rmInstrTo2CM rm i ins | none=>[]).length =
  (l.map fun i=>match rm[i]? with | some ins=>rmBlockLen ins | none=>0).sum:=by
  intro l;induction l with
  | nil=>simp
  | cons a as ih =>
   simp only[List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,ih]
   cases rm[a]? with
   | none=>simp
   | some ins=>simp [z0M]
 simp only[rmTo2CM,h]
 have heq:((List.range rm.length).map fun i =>
  match rm[i]? with | some ins=>rmBlockLen ins | none=>0)=rm.map rmBlockLen:=by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only[List.getElem_map,List.getElem_range]
    simp [show i < rm.length by simpa using hi2]
 rw [heq]
lemma z1u {rm:List z6} {i j:ℕ}
 (hi:i < rm.length) (hj:j < rmBlockLen rm[i]) :
 (rmTo2CM rm)[rmBlockOff rm i+j]?=(rmInstrTo2CM rm i rm[i])[j]?:=by
 have hsplit:∀ n,n ≤ rm.length →
  ((List.range n).flatMap fun k =>
   match rm[k]? with | some ins=>rmInstrTo2CM rm k ins | none=>[]).length =
  rmBlockOff rm n:=by
  intro n hn;induction n with
  | zero=>simp [rmBlockOff]
  | succ n ih =>
   rw [List.range_succ,List.flatMap_append,List.length_append,ih (by omega),
    z1G (by omega)]
   simp [show n < rm.length by omega,z0M]
 have hdecomp:rmTo2CM rm =
  ((List.range i).flatMap fun k =>
   match rm[k]? with | some ins=>rmInstrTo2CM rm k ins | none=>[]) ++
  (rmInstrTo2CM rm i rm[i]) ++
  ((List.range (rm.length - (i+1))).flatMap fun k =>
   match rm[i+1+k]? with | some ins=>rmInstrTo2CM rm (i+1+k) ins | none=>[]):=by
  have hr:List.range rm.length =
   List.range i++[i]++(List.range (rm.length - (i+1))).map (i+1+·):=by
   apply List.ext_getElem
   · simp;omega
   · intro k hk1 hk2
     simp only[List.getElem_range]
     by_cases c1:k < i
     · rw [List.getElem_append_left (by simp;omega),List.getElem_append_left (by simp;omega),List.getElem_range]
     · by_cases c2:k=i
       · subst c2;rw [List.getElem_append_left (by simp),List.getElem_append_right (by simp)];simp
       · rw [List.getElem_append_right (by simp;omega)]
         simp only[List.length_append,List.length_range,List.length_singleton,List.getElem_map,List.getElem_range];omega
  simp only[rmTo2CM,hr,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
   List.append_nil,List.flatMap_map,hi,getElem?_pos]
 rw [hdecomp,List.append_assoc,List.getElem?_append_right (by rw [hsplit i hi.le];omega)]
 rw [hsplit i hi.le,Nat.add_sub_cancel_left]
 rw [List.getElem?_append_left (by rwa [z0M])]
lemma z1n {prog:List zH} {c:Fin 2} {off n fin:ℕ} (hn:1 ≤ n)
 (hsub:∀ j < n,prog[off+j]?=some (.inl (c,if j+1=n then fin else off+j+1)))
 (a b:ℕ) :
 z0p prog (off,a,b) (fin,if c=0 then a+n else a,if c=1 then b+n else b):=by
 have haux:∀ k,1 ≤ k → k ≤ n → ∀ a b:ℕ,
  z0p prog (off+(n - k),a,b)
   (fin,if c=0 then a+k else a,if c=1 then b+k else b):=by
  intro k hk1;induction k with
  | zero=>omega
  | succ k ih =>
   intro hk a b
   have hj:n - (k+1) < n:=by omega
   have hst:=hsub (n - (k+1)) hj
   fin_cases c
   · by_cases hk0:k=0
     · subst hk0;simp only[show n - 1+1=n by omega,↓reduceIte] at hst
       exact ReflTransGen.single (by simp [cmStep,hst])
     · have hne:n - (k+1)+1 ≠ n:=by omega
       simp only[hne,↓reduceIte] at hst
       have hstep:cmStep prog (off+(n - (k+1)),a,b) (off+(n - k),a+1,b):=by
        simp [cmStep,hst];omega
       have hr:=ih (by omega) (by omega) (a+1) b
       simp only[↓reduceIte,Fin.zero_eta,Fin.isValue,show (0:Fin 2) ≠ 1 by decide] at hr ⊢
       rw [show a+1+k=a+(k+1) by omega] at hr
       exact ReflTransGen.head hstep hr
   · by_cases hk0:k=0
     · subst hk0;simp only[show n - 1+1=n by omega,↓reduceIte] at hst
       exact ReflTransGen.single (by simp [cmStep,hst])
     · have hne:n - (k+1)+1 ≠ n:=by omega
       simp only[hne,↓reduceIte] at hst
       have hstep:cmStep prog (off+(n - (k+1)),a,b) (off+(n - k),a,b+1):=by
        simp [cmStep,hst];omega
       have hr:=ih (by omega) (by omega) a (b+1)
       simp only[↓reduceIte,Fin.mk_one,Fin.isValue,show (1:Fin 2) ≠ 0 by decide] at hr ⊢
       rw [show b+1+k=b+(k+1) by omega] at hr
       exact ReflTransGen.head hstep hr
 simpa using haux n hn le_rfl a b
lemma z2j {prog:List zH} {off exit:ℕ}
 (h0:prog[off]?=some (.inr (1,exit,off+1)))
 (h1:prog[off+1]?=some (.inl (0,off))) (a b:ℕ) :
 z0p prog (off,a,b) (exit,a+b,0):=by
 induction b generalizing a with
 | zero=>exact ReflTransGen.single (by simp [cmStep,h0])
 | succ b ih =>
  have s0:cmStep prog (off,a,b+1) (off+1,a,b):=by simp [cmStep,h0]
  have s1:cmStep prog (off+1,a,b) (off,a+1,b):=by simp [cmStep,h1]
  have hr:=ih (a+1)
  rw [show a+1+b=a+(b+1) by omega] at hr
  exact ReflTransGen.head s0 (ReflTransGen.head s1 hr)
lemma z2B {prog:List zH} {off P exit:ℕ} (hP:1 ≤ P)
 (hsub:∀ j < P+3,prog[off+j]?=(cmMulBlock off P exit)[j]?) (x:ℕ) :
 z0p prog (off,x,0) (exit,P*x,0):=by
 have h0:prog[off]?=some (.inr (0,off+P+1,off+1)):=by
  have:=hsub 0 (by omega);simp [cmMulBlock] at this;exact this
 have hloop:∀ j < P,prog[off+1+j]? =
  some (.inl (1,if j+1=P then off else off+1+j+1)):=by
  intro j hj
  have:=hsub (1+j) (by omega)
  rw [show off+(1+j)=off+1+j by omega] at this
  rw [this];simp only[cmMulBlock,List.append_assoc]
  rw [List.getElem?_append_right (by simp),List.getElem?_append_left (by simp;omega)]
  simp [hj];by_cases hjP:j+1=P
  · simp [hjP]
  · simp [hjP];omega
 have hm0:prog[off+P+1]?=some (.inr (1,exit,off+P+2)):=by
  have:=hsub (P+1) (by omega)
  rw [show off+(P+1)=off+P+1 by omega] at this
  rw [this];simp only[cmMulBlock,List.append_assoc]
  rw [List.getElem?_append_right (by simp),List.getElem?_append_right (by simp)]
  simp [show P+1 - 1 - P=0 by omega]
 have hm1:prog[off+P+2]?=some (.inl (0,off+P+1)):=by
  have:=hsub (P+2) (by omega)
  rw [show off+(P+2)=off+P+2 by omega] at this
  rw [this];simp only[cmMulBlock,List.append_assoc]
  rw [List.getElem?_append_right (by simp),List.getElem?_append_right (by simp)]
  simp [show P+2 - 1 - P=1 by omega]
 have hdrain:∀ a b:ℕ,z0p prog (off,a,b) (off+P+1,0,b+P*a):=by
  intro a;induction a with
  | zero=>intro b;exact ReflTransGen.single (by simp [cmStep,h0])
  | succ a ih =>
   intro b
   have s0:cmStep prog (off,a+1,b) (off+1,a,b):=by simp [cmStep,h0]
   have sa:=z1n (prog:=prog) (c:=1) (off:=off+1) (n:=P) (fin:=off)
    hP hloop a b
   simp only[show (1:Fin 2) ≠ 0 by decide,↓reduceIte] at sa
   have hr:=ih (b+P)
   rw [show b+P+P*a=b+P*(a+1) by ring] at hr
   exact ReflTransGen.head s0 (sa.trans hr)
 have h1:=hdrain x 0;simp only[zero_add] at h1
 have h2:=z2j hm0 (by rwa [show off+P+1+1=off+P+2 by omega]) 0 (P*x)
 simp only[zero_add] at h2
 exact h1.trans h2
def cmReachN (prog:List zH):ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → Prop
 | 0,x,y=>x=y
 | n+1,x,y=>∃ m,cmStep prog x m ∧ cmReachN prog n m y
lemma cmReachN_iff {prog:List zH} {x y:ℕ × ℕ × ℕ} :
 z0p prog x y ↔ ∃ n,cmReachN prog n x y:=by
 constructor
 · intro h
   induction h using ReflTransGen.head_induction_on with
   | refl=>exact ⟨0,rfl⟩
   | head hs _ ih=>obtain ⟨n,hn⟩:=ih;exact ⟨n+1,_,hs,hn⟩
 · rintro ⟨n,hn⟩
   induction n generalizing x with
   | zero=>exact hn ▸ ReflTransGen.refl
   | succ n ih =>
    obtain ⟨m,hsm,hm⟩:=hn
    exact ReflTransGen.head hsm (ih hm)
lemma z12 {prog:List zH} {n m:ℕ} {x y z:ℕ × ℕ × ℕ}
 (h1:cmReachN prog n x y) (h2:cmReachN prog m y z):cmReachN prog (n+m) x z:=by
 induction n generalizing x with
 | zero=>simp [cmReachN] at h1;subst h1;simpa using h2
 | succ n ih =>
  obtain ⟨u,hsu,hu⟩:=h1
  rw [Nat.succ_add];exact ⟨u,hsu,ih hu⟩
lemma z2W {prog:List zH} {k n:ℕ} {x y z:ℕ × ℕ × ℕ}
 (h1:cmReachN prog k x y) (h2:cmReachN prog n x z) (hz:prog.length ≤ z.1) :
 k ≤ n ∧ cmReachN prog (n - k) y z:=by
 induction k generalizing n x with
 | zero=>simp [cmReachN] at h1;subst h1;exact ⟨Nat.zero_le n,h2⟩
 | succ k ih =>
  obtain ⟨m1,hs1,hm1⟩:=h1
  cases n with
  | zero =>
   simp [cmReachN] at h2;subst h2
   exact absurd (z28 hs1) (by omega)
  | succ n =>
   obtain ⟨m2,hs2,hm2⟩:=h2
   have:=z2M hs1 hs2;subst this
   obtain ⟨hle,hrest⟩:=ih hm1 hm2
   exact ⟨Nat.succ_le_succ hle,by simpa [Nat.succ_sub_succ] using hrest⟩
lemma z2E {prog:List zH} {off P qz qp:ℕ} (hP:2 ≤ P)
 (hsub:∀ j < 3*P+3,prog[off+j]?=(cmDivBlock off P qz qp)[j]?) (x:ℕ) :
 ∃ k:ℕ,1 ≤ k ∧ cmReachN prog k (off,x,0)
  (if P ∣ x then qp else qz,if P ∣ x then x/P else x,0):=by
 have hd:∀ j < P,prog[off+j]? =
  some (.inr (0,if j=0 then off+P+1 else off+P+3+(P - 1 - j),off+j+1)):=by
  intro j hj
  have:=hsub j (by omega)
  rw [this];simp only[cmDivBlock,List.append_assoc]
  rw [List.getElem?_append_left (by simp;omega)];simp [hj]
 have hinc1:prog[off+P]?=some (.inl (1,off)):=by
  have:=hsub P (by omega)
  rw [this];simp only[cmDivBlock,List.append_assoc]
  rw [List.getElem?_append_right (by simp),List.getElem?_append_left (by simp)]
  simp
 have hmv0:prog[off+P+1]?=some (.inr (1,qp,off+P+2)):=by
  have:=hsub (P+1) (by omega)
  rw [show off+(P+1)=off+P+1 by omega] at this
  rw [this];simp only[cmDivBlock,List.append_assoc]
  rw [List.getElem?_append_right (by simp),List.getElem?_append_right (by simp),
   List.getElem?_append_left (by simp)]
  simp
 have hmv1:prog[off+P+2]?=some (.inl (0,off+P+1)):=by
  have:=hsub (P+2) (by omega)
  rw [show off+(P+2)=off+P+2 by omega] at this
  rw [this];simp only[cmDivBlock,List.append_assoc]
  rw [List.getElem?_append_right (by simp),List.getElem?_append_right (by simp),
   List.getElem?_append_left (by simp)]
  simp
 have haddj:∀ i < P - 1,prog[off+P+3+i]?=some (.inl (0,off+P+3+i+1)):=by
  intro i hi
  have:=hsub (P+3+i) (by omega)
  rw [show off+(P+3+i)=off+P+3+i by omega] at this
  rw [this];simp only[cmDivBlock,List.append_assoc]
  rw [List.getElem?_append_right (by simp;omega),List.getElem?_append_right (by simp;omega),
   List.getElem?_append_right (by simp;omega),List.getElem?_append_left (by simp;omega)]
  simp [hi,show P+3+i - P - 1 - 2=i by omega]
 have hres0:prog[off+2*P+2]?=some (.inr (1,qz,off+2*P+3)):=by
  have:=hsub (2*P+2) (by omega)
  rw [show off+(2*P+2)=off+2*P+2 by omega] at this
  rw [this];simp only[cmDivBlock,List.append_assoc]
  rw [List.getElem?_append_right (by simp;omega),List.getElem?_append_right (by simp;omega),
   List.getElem?_append_right (by simp;omega),List.getElem?_append_right (by simp;omega),
   List.getElem?_append_left (by simp;omega)]
  simp [show 2*P+2 - P - 1 - 2 - (P - 1)=0 by omega]
 have hresL:∀ i < P,prog[off+2*P+3+i]? =
  some (.inl (0,if i+1=P then off+2*P+2 else off+2*P+3+i+1)):=by
  intro i hi
  have:=hsub (2*P+3+i) (by omega)
  rw [show off+(2*P+3+i)=off+2*P+3+i by omega] at this
  rw [this];simp only[cmDivBlock,List.append_assoc]
  rw [List.getElem?_append_right (by simp;omega),List.getElem?_append_right (by simp;omega),
   List.getElem?_append_right (by simp;omega),List.getElem?_append_right (by simp;omega),
   List.getElem?_append_right (by simp;omega)]
  simp [hi,show 2*P+3+i - P - 1 - 2 - (P - 1) - 1=i by omega]
 have hsubP:∀ (q r b:ℕ),z0p prog (off,P*q+r,b) (off,r,b+q):=by
  intro q;induction q with
  | zero=>intro r b;simp;exact ReflTransGen.refl
  | succ q ih =>
   intro r b
   have hwalk:∀ j ≤ P,z0p prog (off,P*(q+1)+r,b)
    (off+j,P*(q+1)+r - j,b):=by
    intro j;induction j with
    | zero=>intro _;simp;exact ReflTransGen.refl
    | succ j ihj =>
     intro hj
     have hstep:cmStep prog (off+j,P*(q+1)+r - j,b)
      (off+j+1,P*(q+1)+r - (j+1),b):=by
      have:=hd j (by omega)
      have hjlt:j < P*(q+1)+r:=by nlinarith
      simp [cmStep,this,show P*(q+1)+r - j ≠ 0 by omega];omega
     exact (ihj (by omega)).tail (by rwa [← add_assoc])
   have h1:=hwalk P le_rfl
   have h2:cmStep prog (off+P,P*q+r,b) (off,P*q+r,b+1):=by
    simp [cmStep,hinc1]
   rw [show P*(q+1)+r - P=P*q+r by rw [Nat.mul_succ];omega] at h1
   have h3:=ih r (b+1)
   rw [show b+1+q=b+(q+1) by omega] at h3
   exact (h1.tail h2).trans h3
 set q:=x/P;set r:=x % P
 have hxr:x=P*q+r:=(Nat.div_add_mod x P).symm
 have hrP:r < P:=Nat.mod_lt x (by omega)
 have hp1:=hsubP q r 0;rw [← hxr,zero_add] at hp1
 by_cases hr0:r=0
 · have hdvd:P ∣ x:=Nat.dvd_of_mod_eq_zero hr0
   rw [if_pos hdvd,if_pos hdvd]
   have h0:cmStep prog (off,0,q) (off+P+1,0,q):=by
    have:=hd 0 (by omega);rw [add_zero] at this;simp [cmStep,this]
   have hm:=z2j hmv0 (by rwa [show off+P+1+1=off+P+2 by omega]) 0 q
   rw [hr0] at hp1
   obtain ⟨k1,hk1⟩:=cmReachN_iff.mp hp1
   obtain ⟨k2,hk2⟩:=cmReachN_iff.mp (by simpa using hm:z0p prog (off+P+1,0,q) (qp,q,0))
   exact ⟨k1+1+k2,by omega,z12 (z12 hk1 ⟨_,h0,rfl⟩) hk2⟩
 · have hndvd:¬ P ∣ x:=fun h=>hr0 (Nat.mod_eq_zero_of_dvd h)
   rw [if_neg hndvd,if_neg hndvd]
   have hwalk:∀ j ≤ r,z0p prog (off,r,q) (off+j,r - j,q):=by
    intro j;induction j with
    | zero=>intro _;simp;exact ReflTransGen.refl
    | succ j ihj =>
     intro hj
     have hstep:cmStep prog (off+j,r - j,q) (off+j+1,r - (j+1),q):=by
      have:=hd j (by omega);simp [cmStep,this,show r - j ≠ 0 by omega];omega
     exact (ihj (by omega)).tail (by rwa [← add_assoc])
   have hjmp:cmStep prog (off+r,0,q) (off+P+3+(P - 1 - r),0,q):=by
    have:=hd r hrP;simp [cmStep,this,hr0]
   have hadd_r:∀ k ≤ P - 1,∀ a:ℕ,
    z0p prog (off+P+3+(P - 1 - k),a,q) (off+2*P+2,a+k,q):=by
    intro k;induction k with
    | zero =>
     intro _ a;simp only[Nat.sub_zero,add_zero]
     rw [show off+P+3+(P - 1)=off+2*P+2 by omega]
     exact ReflTransGen.refl
    | succ k ih =>
     intro hk a
     have hi:P - 1 - (k+1) < P - 1:=by omega
     have hst:cmStep prog (off+P+3+(P - 1 - (k+1)),a,q)
      (off+P+3+(P - 1 - k),a+1,q):=by
      have:=haddj (P - 1 - (k+1)) hi
      simp [cmStep,this];omega
     have hr:=ih (by omega) (a+1)
     rw [show a+1+k=a+(k+1) by omega] at hr
     exact ReflTransGen.head hst hr
   have hrest:∀ b a:ℕ,z0p prog (off+2*P+2,a,b) (qz,a+P*b,0):=by
    intro b;induction b with
    | zero=>intro a;simp;exact ReflTransGen.single (by simp [cmStep,hres0])
    | succ b ih =>
     intro a
     have s0:cmStep prog (off+2*P+2,a,b+1) (off+2*P+3,a,b):=by
      simp [cmStep,hres0]
     have sa:=z1n (prog:=prog) (c:=0) (off:=off+2*P+3) (n:=P)
      (fin:=off+2*P+2) (by omega) hresL a b
     simp only[↓reduceIte,show (0:Fin 2) ≠ 1 by decide] at sa
     have hr:=ih (a+P)
     rw [show a+P+P*b=a+P*(b+1) by ring] at hr
     exact ReflTransGen.head s0 (sa.trans hr)
   have h2:=hwalk r le_rfl;rw [Nat.sub_self] at h2
   have h3:=hadd_r r (by omega) 0;rw [zero_add] at h3
   have h4:=hrest q r;rw [show r+P*q=x by linarith [hxr]] at h4
   obtain ⟨k1,hk1⟩:=cmReachN_iff.mp (hp1.trans h2)
   obtain ⟨k2,hk2⟩:=cmReachN_iff.mp (h3.trans h4)
   exact ⟨k1+1+k2,by omega,z12 (z12 hk1 ⟨_,hjmp,rfl⟩) hk2⟩
noncomputable def encodeRegs (R:ℕ) (f:ℕ → ℕ):ℕ:=
 ∏ r ∈ Finset.range R,ithPrime r^f r
lemma z1A (R:ℕ):encodeRegs R (fun _=>0)=1:=by
 simp [encodeRegs]
lemma z0H {R r:ℕ} (hr:r < R) (f:ℕ → ℕ) :
 ithPrime r*encodeRegs R f=encodeRegs R (update f r (f r+1)):=by
 simp only[encodeRegs]
 have h1:=Finset.mul_prod_erase (Finset.range R) (fun i=>ithPrime i^f i) (Finset.mem_range.mpr hr)
 have h2:=Finset.mul_prod_erase (Finset.range R)
  (fun i=>ithPrime i^update f r (f r+1) i) (Finset.mem_range.mpr hr)
 have heq:∏ i ∈ (Finset.range R).erase r,ithPrime i^update f r (f r+1) i =
  ∏ i ∈ (Finset.range R).erase r,ithPrime i^f i:=
  Finset.prod_congr rfl fun i hi=>by
   simp [update_of_ne (Finset.ne_of_mem_erase hi)]
 rw [← h1,← h2,heq];simp only[update_self,pow_succ];ring
lemma z1k {R r:ℕ} (hr:r < R) (f:ℕ → ℕ) :
 ithPrime r ∣ encodeRegs R f ↔ 0 < f r:=by
 have hp:=z0e r
 simp only[encodeRegs]
 rw [← Finset.mul_prod_erase (Finset.range R) (fun i=>ithPrime i^f i) (Finset.mem_range.mpr hr)]
 constructor
 · intro hd
   rcases hp.dvd_mul.mp hd with h1 | h2
   · by_contra h0;push Not at h0;have:f r=0:=by omega
     rw [this,pow_zero] at h1;exact hp.not_dvd_one h1
   · exfalso
     rw [Prime.dvd_finset_prod_iff (Nat.prime_iff.mp hp)] at h2
     obtain ⟨i,hi,hdi⟩:=h2
     have hne:i ≠ r:=Finset.ne_of_mem_erase hi
     have hpr:=hp.dvd_of_dvd_pow hdi
     have heq:ithPrime r=ithPrime i:=by
      rcases (z0e i).eq_one_or_self_of_dvd _ hpr with h1 | h2
      · exact absurd h1 hp.ne_one
      · exact h2
     exact hne (z30 heq).symm
 · intro hpos;exact dvd_mul_of_dvd_left (dvd_pow_self _ hpos.ne') _
lemma z1J {R r:ℕ} (hr:r < R) {f:ℕ → ℕ} (hf:0 < f r) :
 encodeRegs R f/ithPrime r=encodeRegs R (update f r (f r - 1)):=by
 have hmul:ithPrime r*encodeRegs R (update f r (f r - 1))=encodeRegs R f:=by
  rw [z0H hr]
  congr 1;ext i;by_cases h:i=r
  · subst h;simp;omega
  · simp [h]
 rw [← hmul,Nat.mul_div_right _ (z0e r).pos]
theorem z2t (rm:List z6) (hwf:rmWellFormed rm) :
 (∃ g:ℕ → ℕ,ze rm (0,fun _=>0) (rm.length,g)) ↔
  (∃ c0 c1:ℕ,z0p (rmTo2CM rm) (0,1,0) ((rmTo2CM rm).length,c0,c1)):=by
 set R:=rmMaxReg rm
 have hstep_sim:∀ (q:ℕ) (f:ℕ → ℕ),q < rm.length →
  ∃ q' f' k,q' ≤ rm.length ∧ 1 ≤ k ∧ rmStep rm (q,f) (q',f') ∧
   cmReachN (rmTo2CM rm) k (rmBlockOff rm q,encodeRegs R f,0)
    (rmBlockOff rm q',encodeRegs R f',0):=by
  intro q f hq
  have hlt:=z1V hq
  have hget:rm[q]?=some rm[q]:=by simp [hq]
  have hmem:rm[q] ∈ rm:=List.getElem_mem hq
  have hwfq:=hwf rm[q] hmem
  cases hrm:rm[q] with
  | inl rq =>
   simp [hrm] at hlt hwfq
   have hsub:∀ j < ithPrime rq.1+3,
    (rmTo2CM rm)[rmBlockOff rm q+j]? =
    (cmMulBlock (rmBlockOff rm q) (ithPrime rq.1) (rmBlockOff rm rq.2))[j]?:=by
    intro j hj
    have:=z1u (rm:=rm) hq (j:=j) (by simp [hrm,rmBlockLen];exact hj)
    simpa [rmInstrTo2CM,hrm] using this
   have hsp:=z2B (z0e rq.1).pos hsub (encodeRegs R f)
   rw [z0H hlt f] at hsp
   have h0:(rmTo2CM rm)[rmBlockOff rm q]? =
    some (.inr (0,rmBlockOff rm q+ithPrime rq.1+1,rmBlockOff rm q+1)):=by
    have:=hsub 0 (by omega);simp [cmMulBlock] at this;exact this
   have hne_st:(rmBlockOff rm q,encodeRegs R f,0) ≠
    (rmBlockOff rm rq.2,encodeRegs R (update f rq.1 (f rq.1+1)),0):=by
    intro he
    have h1:encodeRegs R f=encodeRegs R (update f rq.1 (f rq.1+1)):=
     congr_arg (fun t=>t.2.1) he
    rw [← z0H hlt f] at h1
    have hpos:0 < encodeRegs R f:=
     Finset.prod_pos fun i _=>pow_pos (z0e i).pos _
    have h2:2 ≤ ithPrime rq.1:=(z0e rq.1).two_le
    nlinarith
   obtain ⟨k,hk⟩:=cmReachN_iff.mp hsp
   have hkpos:1 ≤ k:=by
    cases k with
    | zero=>simp [cmReachN] at hk;exact absurd (show (rmBlockOff rm q,encodeRegs R f,0)=(rmBlockOff rm rq.2,encodeRegs R (update f rq.1 (f rq.1+1)),0) by rw [hk.1,hk.2]) hne_st
    | succ m=>exact Nat.succ_pos m
   exact ⟨rq.2,update f rq.1 (f rq.1+1),k,hwfq,hkpos,
    by simp [rmStep,hget,hrm],hk⟩
  | inr rqq =>
   simp [hrm] at hlt hwfq
   have hsub:∀ j < 3*ithPrime rqq.1+3,
    (rmTo2CM rm)[rmBlockOff rm q+j]? =
    (cmDivBlock (rmBlockOff rm q) (ithPrime rqq.1)
     (rmBlockOff rm rqq.2.1) (rmBlockOff rm rqq.2.2))[j]?:=by
    intro j hj
    have:=z1u (rm:=rm) hq (j:=j) (by simp [hrm,rmBlockLen];exact hj)
    simpa [rmInstrTo2CM,hrm] using this
   obtain ⟨k,hkpos,hk⟩:=z2E (z0e rqq.1).two_le hsub (encodeRegs R f)
   have hdvd:=z1k hlt f
   by_cases h0:f rqq.1=0
   · have hnd:¬ ithPrime rqq.1 ∣ encodeRegs R f:=by rw [hdvd];omega
     simp only[hnd,↓reduceIte] at hk
     exact ⟨rqq.2.1,f,k,hwfq.1,hkpos,by simp [rmStep,hget,hrm,h0],hk⟩
   · have hd:ithPrime rqq.1 ∣ encodeRegs R f:=hdvd.mpr (Nat.pos_of_ne_zero h0)
     simp only[hd,↓reduceIte] at hk
     rw [z1J hlt (Nat.pos_of_ne_zero h0)] at hk
     exact ⟨rqq.2.2,update f rqq.1 (f rqq.1 - 1),k,hwfq.2,hkpos,
      by simp [rmStep,hget,hrm,h0],hk⟩
 constructor
 · rintro ⟨g,hg⟩
   have hfwd:∀ {a b:ℕ × (ℕ → ℕ)},ze rm a b →
    z0p (rmTo2CM rm) (rmBlockOff rm a.1,encodeRegs R a.2,0)
     (rmBlockOff rm b.1,encodeRegs R b.2,0):=by
    intro a b hab
    induction hab with
    | refl=>exact ReflTransGen.refl
    | @tail x y _ hxy ih =>
     have hx:=z0C hxy
     obtain ⟨q',f',_,_,_,hst,hcm⟩:=hstep_sim x.1 x.2 hx
     have:=z0w hxy hst;subst this
     exact ih.trans (cmReachN_iff.mpr ⟨_,hcm⟩)
   have:=hfwd hg
   exact ⟨encodeRegs R g,0,by simpa [rmBlockOff,z1Q,z1A] using this⟩
 · rintro ⟨c0,c1,hcm⟩
   obtain ⟨n0,hn0⟩:=cmReachN_iff.mp hcm
   have hmain:∀ n q f,q ≤ rm.length →
    cmReachN (rmTo2CM rm) n (rmBlockOff rm q,encodeRegs R f,0) ((rmTo2CM rm).length,c0,c1) →
    ∃ g:ℕ → ℕ,ze rm (q,f) (rm.length,g):=by
    intro n;induction n using Nat.strong_induction_on with
    | _ n ih =>
     intro q f hqle hn
     by_cases hq:q < rm.length
     · obtain ⟨q',f',k,hq'le,hkpos,hst,hseg⟩:=hstep_sim q f hq
       obtain ⟨hle,hrem⟩:=z2W hseg hn le_rfl
       obtain ⟨g,hg⟩:=ih (n - k) (by omega) q' f' hq'le hrem
       exact ⟨g,ReflTransGen.head hst hg⟩
     · have hqeq:q=rm.length:=by omega
       exact ⟨f,hqeq ▸ ReflTransGen.refl⟩
   exact hmain n0 0 (fun _=>0) (Nat.zero_le _) (by simpa [rmBlockOff,z1A] using hn0)
end RMTo2CM
section FinalDisproof
lemma primrec_rmShiftPC:Primrec₂ rmShiftPC:=by
 have hL:Primrec₂ fun (p:ℕ × z6) (x:ℕ × ℕ)=>(Sum.inl (x.1,x.2+p.1):z6):=
  Primrec.sumInl.comp ((Primrec.fst.comp Primrec.snd).pair
   (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)))
 have hR:Primrec₂ fun (p:ℕ × z6) (x:ℕ × ℕ × ℕ) =>
  (Sum.inr (x.1,x.2.1+p.1,x.2.2+p.1):z6):=
  Primrec.sumInr.comp ((Primrec.fst.comp Primrec.snd).pair
   ((Primrec.nat_add.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.fst.comp Primrec.fst)).pair
    (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.fst.comp Primrec.fst))))
 exact (Primrec.sumCasesOn Primrec.snd hL hR).of_eq fun p=>by
  cases p.2 <;> rfl
lemma primrec_rmShiftReg:Primrec₂ rmShiftReg:=by
 have hL:Primrec₂ fun (p:ℕ × z6) (x:ℕ × ℕ)=>(Sum.inl (x.1+p.1,x.2):z6):=
  Primrec.sumInl.comp ((Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).pair
   (Primrec.snd.comp Primrec.snd))
 have hR:Primrec₂ fun (p:ℕ × z6) (x:ℕ × ℕ × ℕ) =>
  (Sum.inr (x.1+p.1,x.2.1,x.2.2):z6):=
  Primrec.sumInr.comp ((Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).pair
   (Primrec.snd.comp Primrec.snd))
 exact (Primrec.sumCasesOn Primrec.snd hL hR).of_eq fun p=>by
  cases p.2 <;> rfl
lemma primrec_rmSeq:Primrec₂ rmSeq:=
 Primrec.list_append.comp Primrec.fst
  (Primrec.list_map Primrec.snd
   (primrec_rmShiftPC.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
lemma primrec_rmMaxReg:Primrec rmMaxReg:=by
 have hreg:Primrec₂ fun (_:List z6) (p:ℕ × z6) =>
  max p.1 (match p.2 with | .inl (r,_)=>r+1 | .inr (r,_,_)=>r+1):=by
  have hL:Primrec₂ fun (_:List z6 × (ℕ × z6)) (x:ℕ × ℕ)=>x.1+1:=
   Primrec.succ.comp (Primrec.fst.comp Primrec.snd)
  have hR:Primrec₂ fun (_:List z6 × (ℕ × z6)) (x:ℕ × ℕ × ℕ)=>x.1+1:=
   Primrec.succ.comp (Primrec.fst.comp Primrec.snd)
  have hval:Primrec fun q:List z6 × (ℕ × z6) =>
   match q.2.2 with | .inl (r,_)=>r+1 | .inr (r,_,_)=>r+1:=
   (Primrec.sumCasesOn (Primrec.snd.comp Primrec.snd) hL hR).of_eq fun q=>by cases q.2.2 <;> rfl
  exact Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) hval
 exact Primrec.list_foldl Primrec.id (Primrec.const 2) hreg
lemma primrec_rmShiftReg_list:Primrec₂ (fun (d:ℕ) (p:List z6)=>p.map (rmShiftReg d)):=
 Primrec.list_map Primrec.snd
  (primrec_rmShiftReg.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
lemma primrec_rmShiftPC_list:Primrec₂ (fun (d:ℕ) (p:List z6)=>p.map (rmShiftPC d)):=
 Primrec.list_map Primrec.snd
  (primrec_rmShiftPC.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
lemma primrec_rmClear:Primrec rmClear:=
 (Primrec.list_cons.comp
  (Primrec.sumInr.comp (Primrec.id.pair ((Primrec.const 1).pair (Primrec.const 0))))
  (Primrec.const ([]:List z6))).of_eq fun _=>rfl
lemma primrec_rmMove:Primrec₂ rmMove:=
 (Primrec.list_cons.comp
  (Primrec.sumInr.comp ((Primrec.fst).pair ((Primrec.const 2).pair (Primrec.const 1))))
  (Primrec.list_cons.comp
   (Primrec.sumInl.comp ((Primrec.snd).pair (Primrec.const 0)))
   (Primrec.const []))).of_eq fun _=>rfl
lemma primrec_rmAddTo:Primrec fun q:ℕ × ℕ × ℕ=>rmAddTo q.1 q.2.1 q.2.2:=by
 have ha:Primrec fun q:ℕ × ℕ × ℕ=>q.1:=Primrec.fst
 have hb:Primrec fun q:ℕ × ℕ × ℕ=>q.2.1:=Primrec.fst.comp Primrec.snd
 have ht:Primrec fun q:ℕ × ℕ × ℕ=>q.2.2:=Primrec.snd.comp Primrec.snd
 have p1:Primrec fun q:ℕ × ℕ × ℕ=>([.inr (q.1,3,1),.inl (q.2.1,2),.inl (q.2.2,0)]:List z6):=
  Primrec.list_cons.comp (Primrec.sumInr.comp (ha.pair (Primrec.const (3,1))))
   (Primrec.list_cons.comp (Primrec.sumInl.comp (hb.pair (Primrec.const 2)))
    (Primrec.list_cons.comp (Primrec.sumInl.comp (ht.pair (Primrec.const 0))) (Primrec.const ([]:List z6))))
 exact primrec_rmSeq.comp p1 (primrec_rmMove.comp ht ha)
lemma primrec_rmCopy:Primrec fun q:ℕ × ℕ × ℕ=>rmCopy q.1 q.2.1 q.2.2:=
 primrec_rmSeq.comp (primrec_rmClear.comp (Primrec.fst.comp Primrec.snd)) primrec_rmAddTo
set_option maxHeartbeats 400000 in
lemma primrec_rmSubTo:Primrec fun q:ℕ × ℕ × ℕ=>rmSubTo q.1 q.2.1 q.2.2:=by
 have ha:Primrec fun q:ℕ × ℕ × ℕ=>q.1:=Primrec.fst
 have hb:Primrec fun q:ℕ × ℕ × ℕ=>q.2.1:=Primrec.fst.comp Primrec.snd
 have ht:Primrec fun q:ℕ × ℕ × ℕ=>q.2.2:=Primrec.snd.comp Primrec.snd
 have p1:Primrec fun q:ℕ × ℕ × ℕ=>([.inr (q.2.1,3,1),.inl (q.2.2,2),.inr (q.1,3,0)]:List z6):=
  Primrec.list_cons.comp (Primrec.sumInr.comp (hb.pair (Primrec.const (3,1))))
   (Primrec.list_cons.comp (Primrec.sumInl.comp (ht.pair (Primrec.const 2)))
    (Primrec.list_cons.comp (Primrec.sumInr.comp (ha.pair (Primrec.const (3,0)))) (Primrec.const ([]:List z6))))
 exact primrec_rmSeq.comp p1 (primrec_rmMove.comp ht hb)
lemma primrec_rmIfZero:Primrec fun q:(ℕ × ℕ) × (List z6 × List z6) =>
 rmIfZero q.1.1 q.1.2 q.2.1 q.2.2:=by
 have hr:Primrec fun q:(ℕ × ℕ) × (List z6 × List z6)=>q.1.1:=Primrec.fst.comp Primrec.fst
 have hz:Primrec fun q:(ℕ × ℕ) × (List z6 × List z6)=>q.1.2:=Primrec.snd.comp Primrec.fst
 have pT:Primrec fun q:(ℕ × ℕ) × (List z6 × List z6)=>q.2.1:=Primrec.fst.comp Primrec.snd
 have pE:Primrec fun q:(ℕ × ℕ) × (List z6 × List z6)=>q.2.2:=Primrec.snd.comp Primrec.snd
 have lT:=Primrec.list_length.comp pT
 have lE:=Primrec.list_length.comp pE
 have i0:Primrec fun q:(ℕ × ℕ) × (List z6 × List z6) =>
  (Sum.inr (q.1.1,q.2.2.length+3,1):z6):=
  Primrec.sumInr.comp (hr.pair ((Primrec.nat_add.comp lE (Primrec.const 3)).pair (Primrec.const 1)))
 have i1:Primrec fun q:(ℕ × ℕ) × (List z6 × List z6) =>
  (Sum.inl (q.1.1,2):z6):=
  Primrec.sumInl.comp (hr.pair (Primrec.const 2))
 have eM:=primrec_rmShiftPC_list.comp (Primrec.const 2) pE
 have iJ:Primrec fun q:(ℕ × ℕ) × (List z6 × List z6) =>
  (Sum.inr (q.1.2,q.2.2.length+q.2.1.length+3,q.2.2.length+q.2.1.length+3):z6):=
  Primrec.sumInr.comp (hz.pair
   ((Primrec.nat_add.comp (Primrec.nat_add.comp lE lT) (Primrec.const 3)).pair
    (Primrec.nat_add.comp (Primrec.nat_add.comp lE lT) (Primrec.const 3))))
 have tM:=primrec_rmShiftPC_list.comp (Primrec.nat_add.comp lE (Primrec.const 3)) pT
 exact (Primrec.list_cons.comp i0
  (Primrec.list_cons.comp i1
   (Primrec.list_append.comp eM (Primrec.list_cons.comp iJ tM)))).of_eq fun q=>by
  simp [rmIfZero,List.append_assoc];omega
lemma primrec_rmLt:Primrec fun q:(ℕ × ℕ × ℕ) × (ℕ × ℕ) =>
 rmLt q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2:=by
 have ha:Primrec fun q:(ℕ × ℕ × ℕ) × (ℕ × ℕ)=>q.1.1:=Primrec.fst.comp Primrec.fst
 have hb:Primrec fun q:(ℕ × ℕ × ℕ) × (ℕ × ℕ)=>q.1.2.1:=Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
 have ho:Primrec fun q:(ℕ × ℕ × ℕ) × (ℕ × ℕ)=>q.1.2.2:=Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
 have t1:Primrec fun q:(ℕ × ℕ × ℕ) × (ℕ × ℕ)=>q.2.1:=Primrec.fst.comp Primrec.snd
 have t2:Primrec fun q:(ℕ × ℕ × ℕ) × (ℕ × ℕ)=>q.2.2:=Primrec.snd.comp Primrec.snd
 have p4:=primrec_rmIfZero.comp ((t1.pair t2).pair
  ((Primrec.const ([]:List z6)).pair (Primrec.list_cons.comp (Primrec.sumInl.comp (ho.pair (Primrec.const 1))) (Primrec.const ([]:List z6)))))
 exact primrec_rmSeq.comp (primrec_rmCopy.comp (hb.pair (t1.pair t2)))
  (primrec_rmSeq.comp (primrec_rmSubTo.comp (t1.pair (ha.pair t2)))
   (primrec_rmSeq.comp (primrec_rmClear.comp ho)
    (primrec_rmSeq.comp p4 (primrec_rmClear.comp t1))))
lemma primrec_rmMul:Primrec fun q:(ℕ × ℕ × ℕ) × (ℕ × ℕ) =>
 rmMul q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2:=by
 have ha:Primrec fun q:(ℕ × ℕ × ℕ) × (ℕ × ℕ)=>q.1.1:=Primrec.fst.comp Primrec.fst
 have hb:Primrec fun q:(ℕ × ℕ × ℕ) × (ℕ × ℕ)=>q.1.2.1:=Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
 have ho:Primrec fun q:(ℕ × ℕ × ℕ) × (ℕ × ℕ)=>q.1.2.2:=Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
 have t1:Primrec fun q:(ℕ × ℕ × ℕ) × (ℕ × ℕ)=>q.2.1:=Primrec.fst.comp Primrec.snd
 have t2:Primrec fun q:(ℕ × ℕ × ℕ) × (ℕ × ℕ)=>q.2.2:=Primrec.snd.comp Primrec.snd
 have body:=primrec_rmAddTo.comp (hb.pair (ho.pair t2))
 have bl:=Primrec.list_length.comp body
 have loop:=Primrec.list_cons.comp
  (Primrec.sumInr.comp (ha.pair ((Primrec.nat_add.comp bl (Primrec.const 3)).pair (Primrec.const 1))))
  (Primrec.list_cons.comp
   (Primrec.sumInl.comp (t1.pair (Primrec.const 2)))
   (Primrec.list_append.comp (primrec_rmShiftPC_list.comp (Primrec.const 2) body)
    (Primrec.list_cons.comp (Primrec.sumInr.comp (t2.pair (Primrec.const (0,0)))) (Primrec.const []))))
 exact (primrec_rmSeq.comp (primrec_rmClear.comp ho)
  (primrec_rmSeq.comp loop (primrec_rmMove.comp t1 ha))).of_eq fun q=>by
  simp [rmMul]
lemma primrec_rmSq:Primrec fun q:(ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
 rmSq q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2:=by
 have ha:Primrec fun q:(ℕ × ℕ) × (ℕ × ℕ × ℕ)=>q.1.1:=Primrec.fst.comp Primrec.fst
 have ho:Primrec fun q:(ℕ × ℕ) × (ℕ × ℕ × ℕ)=>q.1.2:=Primrec.snd.comp Primrec.fst
 have s1:Primrec fun q:(ℕ × ℕ) × (ℕ × ℕ × ℕ)=>q.2.1:=Primrec.fst.comp Primrec.snd
 have s2:Primrec fun q:(ℕ × ℕ) × (ℕ × ℕ × ℕ)=>q.2.2.1:=Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
 have s3:Primrec fun q:(ℕ × ℕ) × (ℕ × ℕ × ℕ)=>q.2.2.2:=Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
 exact primrec_rmSeq.comp (primrec_rmCopy.comp (ha.pair (s1.pair s3)))
  (primrec_rmSeq.comp (primrec_rmMul.comp ((ha.pair (s1.pair ho)).pair (s2.pair s3)))
   (primrec_rmClear.comp s1))
set_option maxHeartbeats 800000 in
lemma primrec_rmPair:Primrec fun q:(ℕ × ℕ × ℕ) × ℕ =>
 rmPair q.1.1 q.1.2.1 q.1.2.2 q.2:=by
 have ha:Primrec fun q:(ℕ × ℕ × ℕ) × ℕ=>q.1.1:=Primrec.fst.comp Primrec.fst
 have hb:Primrec fun q:(ℕ × ℕ × ℕ) × ℕ=>q.1.2.1:=Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
 have ho:Primrec fun q:(ℕ × ℕ × ℕ) × ℕ=>q.1.2.2:=Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
 have base:Primrec fun q:(ℕ × ℕ × ℕ) × ℕ=>q.2:=Primrec.snd
 have b1:Primrec fun q:(ℕ × ℕ × ℕ) × ℕ=>q.2+1:=Primrec.nat_add.comp base (Primrec.const 1)
 have b2:Primrec fun q:(ℕ × ℕ × ℕ) × ℕ=>q.2+2:=Primrec.nat_add.comp base (Primrec.const 2)
 have b3:Primrec fun q:(ℕ × ℕ × ℕ) × ℕ=>q.2+3:=Primrec.nat_add.comp base (Primrec.const 3)
 have pT:Primrec fun q:(ℕ × ℕ × ℕ) × ℕ=>rmSeq (rmSq q.1.1 q.1.2.2 (q.2+1) (q.2+2) (q.2+3)) (rmSeq (rmAddTo q.1.1 q.1.2.2 (q.2+1)) (rmAddTo q.1.2.1 q.1.2.2 (q.2+1))):=
  primrec_rmSeq.comp (primrec_rmSq.comp ((ha.pair ho).pair (b1.pair (b2.pair b3))))
   (primrec_rmSeq.comp (primrec_rmAddTo.comp (ha.pair (ho.pair b1)))
    (primrec_rmAddTo.comp (hb.pair (ho.pair b1))))
 have pE:Primrec fun q:(ℕ × ℕ × ℕ) × ℕ=>rmSeq (rmSq q.1.2.1 q.1.2.2 (q.2+1) (q.2+2) (q.2+3)) (rmAddTo q.1.1 q.1.2.2 (q.2+1)):=
  primrec_rmSeq.comp (primrec_rmSq.comp ((hb.pair ho).pair (b1.pair (b2.pair b3))))
   (primrec_rmAddTo.comp (ha.pair (ho.pair b1)))
 have hlt:Primrec fun q:(ℕ × ℕ × ℕ) × ℕ=>rmLt q.1.1 q.1.2.1 q.2 (q.2+1) (q.2+2):=
  primrec_rmLt.comp ((ha.pair (hb.pair base)).pair (b1.pair b2))
 have hif:Primrec fun q:(ℕ × ℕ × ℕ) × ℕ =>
  rmIfZero q.2 (q.2+3)
   (rmSeq (rmSq q.1.1 q.1.2.2 (q.2+1) (q.2+2) (q.2+3)) (rmSeq (rmAddTo q.1.1 q.1.2.2 (q.2+1)) (rmAddTo q.1.2.1 q.1.2.2 (q.2+1))))
   (rmSeq (rmSq q.1.2.1 q.1.2.2 (q.2+1) (q.2+2) (q.2+3)) (rmAddTo q.1.1 q.1.2.2 (q.2+1))):=
  primrec_rmIfZero.comp ((base.pair b3).pair (pT.pair pE))
 have hcl:Primrec fun q:(ℕ × ℕ × ℕ) × ℕ=>rmClear q.2:=primrec_rmClear.comp base
 exact primrec_rmSeq.comp hlt (primrec_rmSeq.comp hif hcl)
lemma primrec_rmSqrt:Primrec fun q:ℕ × ℕ × ℕ=>rmSqrt q.1 q.2.1 q.2.2:=by
 have hx:Primrec fun q:ℕ × ℕ × ℕ=>q.1:=Primrec.fst
 have ho:Primrec fun q:ℕ × ℕ × ℕ=>q.2.1:=Primrec.fst.comp Primrec.snd
 have base:Primrec fun q:ℕ × ℕ × ℕ=>q.2.2:=Primrec.snd.comp Primrec.snd
 have s1:=base
 have sq:=Primrec.nat_add.comp base (Primrec.const 1)
 have lt:=Primrec.nat_add.comp base (Primrec.const 2)
 have t1:=Primrec.nat_add.comp base (Primrec.const 3)
 have t2:=Primrec.nat_add.comp base (Primrec.const 4)
 have t3:=Primrec.nat_add.comp base (Primrec.const 5)
 have body:=primrec_rmSeq.comp (primrec_rmCopy.comp (ho.pair (s1.pair t1)))
  (primrec_rmSeq.comp (Primrec.list_cons.comp (Primrec.sumInl.comp (s1.pair (Primrec.const 1))) (Primrec.const []))
   (primrec_rmSeq.comp (primrec_rmSq.comp ((s1.pair sq).pair (t1.pair (t2.pair t3))))
    (primrec_rmSeq.comp (primrec_rmLt.comp ((hx.pair (sq.pair lt)).pair (t1.pair t2)))
     (primrec_rmSeq.comp (primrec_rmClear.comp s1) (primrec_rmClear.comp sq)))))
 have bl:=Primrec.list_length.comp body
 have tail:=Primrec.list_cons.comp
  (Primrec.sumInr.comp (lt.pair ((Primrec.nat_add.comp bl (Primrec.const 1)).pair (Primrec.nat_add.comp bl (Primrec.const 2)))))
  (Primrec.list_cons.comp (Primrec.sumInl.comp (ho.pair (Primrec.const 0))) (Primrec.const []))
 exact primrec_rmSeq.comp (primrec_rmClear.comp ho) (Primrec.list_append.comp body tail)
lemma primrec_rmUnpair:Primrec fun q:(ℕ × ℕ) × (ℕ × ℕ) =>
 rmUnpair q.1.1 q.1.2 q.2.1 q.2.2:=by
 have hx:Primrec fun q:(ℕ × ℕ) × (ℕ × ℕ)=>q.1.1:=Primrec.fst.comp Primrec.fst
 have ha:Primrec fun q:(ℕ × ℕ) × (ℕ × ℕ)=>q.1.2:=Primrec.snd.comp Primrec.fst
 have hb:Primrec fun q:(ℕ × ℕ) × (ℕ × ℕ)=>q.2.1:=Primrec.fst.comp Primrec.snd
 have base:Primrec fun q:(ℕ × ℕ) × (ℕ × ℕ)=>q.2.2:=Primrec.snd.comp Primrec.snd
 have s:=base
 have rem:=Primrec.nat_add.comp base (Primrec.const 1)
 have cmp:=Primrec.nat_add.comp base (Primrec.const 2)
 have sub:=Primrec.nat_add.comp base (Primrec.const 3)
 have sub1:=Primrec.nat_add.comp sub (Primrec.const 1)
 have sub2:=Primrec.nat_add.comp sub (Primrec.const 2)
 have thenP:=primrec_rmSeq.comp (primrec_rmCopy.comp (rem.pair (ha.pair sub)))
  (primrec_rmCopy.comp (s.pair (hb.pair sub)))
 have elseP:=primrec_rmSeq.comp (primrec_rmCopy.comp (s.pair (ha.pair sub)))
  (primrec_rmSeq.comp (primrec_rmSubTo.comp (rem.pair (s.pair sub)))
   (primrec_rmCopy.comp (rem.pair (hb.pair sub))))
 exact primrec_rmSeq.comp (primrec_rmSqrt.comp (hx.pair (s.pair sub)))
  (primrec_rmSeq.comp (primrec_rmSq.comp ((s.pair rem).pair (sub.pair (sub1.pair sub2))))
   (primrec_rmSeq.comp (primrec_rmCopy.comp (hx.pair (cmp.pair sub)))
    (primrec_rmSeq.comp (primrec_rmSubTo.comp (cmp.pair (rem.pair sub)))
     (primrec_rmSeq.comp (primrec_rmClear.comp rem)
      (primrec_rmSeq.comp (primrec_rmMove.comp cmp rem)
       (primrec_rmSeq.comp (primrec_rmLt.comp ((rem.pair (s.pair cmp)).pair (sub.pair sub1)))
        (primrec_rmSeq.comp (primrec_rmIfZero.comp ((cmp.pair sub).pair (elseP.pair thenP)))
         (primrec_rmSeq.comp (primrec_rmClear.comp s)
          (primrec_rmSeq.comp (primrec_rmClear.comp rem) (primrec_rmClear.comp cmp))))))))))
private def z0S (_:Nat.Partrec.Code)
 (p:Nat.Partrec.Code × Nat.Partrec.Code × List z6 × List z6):List z6:=
 let pf:=p.2.2.1;let pg:=p.2.2.2
 let df:=2;let dg:=2+rmMaxReg pf;let base:=dg+rmMaxReg pg
 rmSeq (rmCopy 0 df base) (rmSeq (pf.map (rmShiftReg df)) (rmSeq (rmCopy 0 dg base)
  (rmSeq (pg.map (rmShiftReg dg)) (rmSeq (rmPair (df+1) (dg+1) 1 base)
   (rmSeq (rmClear df) (rmSeq (rmClear (df+1)) (rmSeq (rmClear dg) (rmClear (dg+1)))))))))
private def z0P (_:Nat.Partrec.Code)
 (p:Nat.Partrec.Code × Nat.Partrec.Code × List z6 × List z6):List z6:=
 let pf:=p.2.2.1;let pg:=p.2.2.2
 let dg:=2;let df:=2+rmMaxReg pg;let base:=df+rmMaxReg pf
 rmSeq (rmCopy 0 dg base) (rmSeq (pg.map (rmShiftReg dg)) (rmSeq (rmCopy (dg+1) df base)
  (rmSeq (pf.map (rmShiftReg df)) (rmSeq (rmClear 1) (rmSeq (rmMove (df+1) 1)
   (rmSeq (rmClear dg) (rmSeq (rmClear (dg+1)) (rmClear df))))))))
private def z0V (_:Nat.Partrec.Code)
 (p:Nat.Partrec.Code × Nat.Partrec.Code × List z6 × List z6):List z6:=
 let pf:=p.2.2.1;let pg:=p.2.2.2
 let df:=6;let dg:=6+rmMaxReg pf;let tmp:=dg+rmMaxReg pg;let base:=tmp+1
 let body:=rmSeq (rmPair 4 5 tmp base) (rmSeq (rmPair 2 tmp dg base) (rmSeq (rmClear tmp)
  (rmSeq (pg.map (rmShiftReg dg)) (rmSeq (rmClear 5) (rmSeq (rmMove (dg+1) 5)
   (rmSeq (rmClear dg) [.inl (4,1)]))))))
 let loop:=[.inr (3,body.length+2,1)]++body.map (rmShiftPC 1)++[.inr (tmp,0,0)]
 rmSeq (rmUnpair 0 2 3 base) (rmSeq (rmCopy 2 df base) (rmSeq (pf.map (rmShiftReg df))
  (rmSeq (rmMove (df+1) 5) (rmSeq (rmClear df) (rmSeq loop (rmSeq (rmClear 1)
   (rmSeq (rmMove 5 1) (rmSeq (rmClear 2) (rmClear 4)))))))))
private def z0K (_:Nat.Partrec.Code)
 (p:Nat.Partrec.Code × List z6):List z6:=
 let pf:=p.2
 let df:=6;let tmp:=6+rmMaxReg pf;let base:=tmp+1
 let body:=rmSeq (rmAddTo 4 5 tmp) (rmSeq (rmAddTo 3 5 tmp) (rmSeq (rmPair 2 5 df base)
  (rmSeq (rmClear 5) (rmSeq (pf.map (rmShiftReg df)) (rmClear df)))))
 let loop:=body++[.inr (df+1,body.length+3,body.length+1),
  .inr (df+1,body.length+2,body.length+1),.inl (4,0)]
 rmSeq (rmUnpair 0 2 3 base) (rmSeq loop (rmSeq (rmClear 1)
  (rmSeq (rmMove 4 1) (rmSeq (rmMove 3 1) (rmClear 2)))))
private lemma z1Y:Primrec₂ z0S:=by
 let α:=Nat.Partrec.Code × Nat.Partrec.Code × Nat.Partrec.Code × List z6 × List z6
 have pf:Primrec fun q:α=>q.2.2.2.1:=Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
 have pg:Primrec fun q:α=>q.2.2.2.2:=Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
 have df:Primrec fun _:α=>(2:ℕ):=Primrec.const 2
 have dg:Primrec fun q:α=>2+rmMaxReg q.2.2.2.1:=Primrec.nat_add.comp (Primrec.const 2) (primrec_rmMaxReg.comp pf)
 have base:Primrec fun q:α=>2+rmMaxReg q.2.2.2.1+rmMaxReg q.2.2.2.2:=Primrec.nat_add.comp dg (primrec_rmMaxReg.comp pg)
 have df1:=Primrec.nat_add.comp df (Primrec.const 1)
 have dg1:=Primrec.nat_add.comp dg (Primrec.const 1)
 have c1:=primrec_rmCopy.comp ((Primrec.const 0).pair (df.pair base))
 have c2:=primrec_rmShiftReg_list.comp df pf
 have c3:=primrec_rmCopy.comp ((Primrec.const 0).pair (dg.pair base))
 have c4:=primrec_rmShiftReg_list.comp dg pg
 have c5:=primrec_rmPair.comp ((df1.pair (dg1.pair (Primrec.const 1))).pair base)
 have c6:=primrec_rmClear.comp df
 have c7:=primrec_rmClear.comp df1
 have c8:=primrec_rmClear.comp dg
 have c9:=primrec_rmClear.comp dg1
 have s8:=primrec_rmSeq.comp c8 c9
 have s7:=primrec_rmSeq.comp c7 s8
 have s6:=primrec_rmSeq.comp c6 s7
 have s5:=primrec_rmSeq.comp c5 s6
 have s4:=primrec_rmSeq.comp c4 s5
 have s3:=primrec_rmSeq.comp c3 s4
 have s2:=primrec_rmSeq.comp c2 s3
 exact (primrec_rmSeq.comp c1 s2).of_eq fun _=>rfl
private lemma z1W:Primrec₂ z0P:=by
 let α:=Nat.Partrec.Code × Nat.Partrec.Code × Nat.Partrec.Code × List z6 × List z6
 have pf:Primrec fun q:α=>q.2.2.2.1:=Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
 have pg:Primrec fun q:α=>q.2.2.2.2:=Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
 have dg:Primrec fun _:α=>(2:ℕ):=Primrec.const 2
 have df:Primrec fun q:α=>2+rmMaxReg q.2.2.2.2:=Primrec.nat_add.comp (Primrec.const 2) (primrec_rmMaxReg.comp pg)
 have base:Primrec fun q:α=>2+rmMaxReg q.2.2.2.2+rmMaxReg q.2.2.2.1:=Primrec.nat_add.comp df (primrec_rmMaxReg.comp pf)
 have dg1:=Primrec.nat_add.comp dg (Primrec.const 1)
 have df1:=Primrec.nat_add.comp df (Primrec.const 1)
 have c1:=primrec_rmCopy.comp ((Primrec.const 0).pair (dg.pair base))
 have c2:=primrec_rmShiftReg_list.comp dg pg
 have c3:=primrec_rmCopy.comp (dg1.pair (df.pair base))
 have c4:=primrec_rmShiftReg_list.comp df pf
 have c5:Primrec fun _:α=>rmClear 1:=primrec_rmClear.comp (Primrec.const 1)
 have c6:=primrec_rmMove.comp df1 (Primrec.const 1)
 have c7:=primrec_rmClear.comp dg
 have c8:=primrec_rmClear.comp dg1
 have c9:=primrec_rmClear.comp df
 have s8:=primrec_rmSeq.comp c8 c9
 have s7:=primrec_rmSeq.comp c7 s8
 have s6:=primrec_rmSeq.comp c6 s7
 have s5:=primrec_rmSeq.comp c5 s6
 have s4:=primrec_rmSeq.comp c4 s5
 have s3:=primrec_rmSeq.comp c3 s4
 have s2:=primrec_rmSeq.comp c2 s3
 exact (primrec_rmSeq.comp c1 s2).of_eq fun _=>rfl
private lemma z1Z:Primrec₂ z0V:=by
 let α:=Nat.Partrec.Code × Nat.Partrec.Code × Nat.Partrec.Code × List z6 × List z6
 have pf:Primrec fun q:α=>q.2.2.2.1:=Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
 have pg:Primrec fun q:α=>q.2.2.2.2:=Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
 have df:Primrec fun _:α=>(6:ℕ):=Primrec.const 6
 have dg:=Primrec.nat_add.comp (Primrec.const 6) (primrec_rmMaxReg.comp pf)
 have tmp:=Primrec.nat_add.comp dg (primrec_rmMaxReg.comp pg)
 have base:=Primrec.nat_add.comp tmp (Primrec.const 1)
 have body:=primrec_rmSeq.comp (primrec_rmPair.comp (((Primrec.const 4).pair ((Primrec.const 5).pair tmp)).pair base))
  (primrec_rmSeq.comp (primrec_rmPair.comp (((Primrec.const 2).pair (tmp.pair dg)).pair base))
   (primrec_rmSeq.comp (primrec_rmClear.comp tmp)
    (primrec_rmSeq.comp (primrec_rmShiftReg_list.comp dg pg)
     (primrec_rmSeq.comp (primrec_rmClear.comp (Primrec.const 5))
      (primrec_rmSeq.comp (primrec_rmMove.comp (Primrec.nat_add.comp dg (Primrec.const 1)) (Primrec.const 5))
       (primrec_rmSeq.comp (primrec_rmClear.comp dg) (Primrec.const [.inl (4,1)])))))))
 have bl:=Primrec.list_length.comp body
 have loop:=Primrec.list_cons.comp
  (Primrec.sumInr.comp ((Primrec.const 3).pair ((Primrec.nat_add.comp bl (Primrec.const 2)).pair (Primrec.const 1))))
  (Primrec.list_append.comp (primrec_rmShiftPC_list.comp (Primrec.const 1) body)
   (Primrec.list_cons.comp (Primrec.sumInr.comp (tmp.pair (Primrec.const (0,0)))) (Primrec.const [])))
 exact (primrec_rmSeq.comp (primrec_rmUnpair.comp ((Primrec.const (0,2)).pair ((Primrec.const 3).pair base)))
  (primrec_rmSeq.comp (primrec_rmCopy.comp ((Primrec.const 2).pair (df.pair base)))
   (primrec_rmSeq.comp (primrec_rmShiftReg_list.comp df pf)
    (primrec_rmSeq.comp (primrec_rmMove.comp (Primrec.nat_add.comp df (Primrec.const 1)) (Primrec.const 5))
     (primrec_rmSeq.comp (primrec_rmClear.comp df)
      (primrec_rmSeq.comp loop
       (primrec_rmSeq.comp (primrec_rmClear.comp (Primrec.const 1))
        (primrec_rmSeq.comp (primrec_rmMove.comp (Primrec.const 5) (Primrec.const 1))
         (primrec_rmSeq.comp (primrec_rmClear.comp (Primrec.const 2)) (primrec_rmClear.comp (Primrec.const 4))))))))))).of_eq
  fun _=>by dsimp only;rfl
private lemma z1L:Primrec₂ z0K:=by
 let α:=Nat.Partrec.Code × Nat.Partrec.Code × List z6
 have pf:Primrec fun q:α=>q.2.2:=Primrec.snd.comp Primrec.snd
 have df:Primrec fun _:α=>(6:ℕ):=Primrec.const 6
 have tmp:=Primrec.nat_add.comp (Primrec.const 6) (primrec_rmMaxReg.comp pf)
 have base:=Primrec.nat_add.comp tmp (Primrec.const 1)
 have body:=primrec_rmSeq.comp (primrec_rmAddTo.comp ((Primrec.const 4).pair ((Primrec.const 5).pair tmp)))
  (primrec_rmSeq.comp (primrec_rmAddTo.comp ((Primrec.const 3).pair ((Primrec.const 5).pair tmp)))
   (primrec_rmSeq.comp (primrec_rmPair.comp (((Primrec.const 2).pair ((Primrec.const 5).pair df)).pair base))
    (primrec_rmSeq.comp (primrec_rmClear.comp (Primrec.const 5))
     (primrec_rmSeq.comp (primrec_rmShiftReg_list.comp df pf) (primrec_rmClear.comp df)))))
 have bl:=Primrec.list_length.comp body
 have tail:=Primrec.list_cons.comp
  (Primrec.sumInr.comp ((Primrec.const 7).pair
   ((Primrec.nat_add.comp bl (Primrec.const 3)).pair (Primrec.nat_add.comp bl (Primrec.const 1)))))
  (Primrec.list_cons.comp
   (Primrec.sumInr.comp ((Primrec.const 7).pair
    ((Primrec.nat_add.comp bl (Primrec.const 2)).pair (Primrec.nat_add.comp bl (Primrec.const 1)))))
   (Primrec.const [.inl (4,0)]))
 have loop:=Primrec.list_append.comp body tail
 exact primrec_rmSeq.comp (primrec_rmUnpair.comp ((Primrec.const (0,2)).pair ((Primrec.const 3).pair base)))
  (primrec_rmSeq.comp loop
   (primrec_rmSeq.comp (primrec_rmClear.comp (Primrec.const 1))
    (primrec_rmSeq.comp (primrec_rmMove.comp (Primrec.const 4) (Primrec.const 1))
     (primrec_rmSeq.comp (primrec_rmMove.comp (Primrec.const 3) (Primrec.const 1))
      (primrec_rmClear.comp (Primrec.const 2))))))
lemma primrec_compileCode:Primrec zg:=by
 have hrec':=Nat.Partrec.Code.primrec_recOn' (α:=Nat.Partrec.Code) (σ:=List z6)
  (c:=id) Primrec.id
  (Primrec.const (zg .zero)) (Primrec.const (zg .succ))
  (Primrec.const (zg .left)) (Primrec.const (zg .right))
  (pr:=z0S) z1Y
  (co:=z0P) z1W
  (pc:=z0V) z1Z
  (rf:=z0K) z1L
 have hF:∀ (a c:Nat.Partrec.Code),
  Nat.Partrec.Code.recOn c (zg .zero) (zg .succ)
   (zg .left) (zg .right)
   (fun cf cg hf hg=>z0S a (cf,cg,hf,hg))
   (fun cf cg hf hg=>z0P a (cf,cg,hf,hg))
   (fun cf cg hf hg=>z0V a (cf,cg,hf,hg))
   (fun cf hf=>z0K a (cf,hf))=zg c:=by
  intro a c;induction c with
  | zero=>rfl
  | succ=>rfl
  | left=>rfl
  | right=>rfl
  | pair cf cg ihf ihg=>exact congrArg₂ (fun hf hg=>z0S a (cf,cg,hf,hg)) ihf ihg
  | comp cf cg ihf ihg=>exact congrArg₂ (fun hf hg=>z0P a (cf,cg,hf,hg)) ihf ihg
  | prec cf cg ihf ihg=>exact congrArg₂ (fun hf hg=>z0V a (cf,cg,hf,hg)) ihf ihg
  | rfind' cf ihf=>exact congrArg (fun hf=>z0K a (cf,hf)) ihf
 exact hrec'.of_eq fun c=>hF c c
lemma computable_ithPrime:Computable ithPrime:=by
 have hstep:Computable₂ (fun (_:ℕ) (p:ℕ × ℕ)=>nextPrime (p.2+1)):=
  computable_nextPrime.comp (Computable.succ.comp (Computable.snd.comp Computable.snd))
 exact (Computable.nat_rec Computable.id (Computable.const 2) hstep).of_eq fun k=>by
  change Nat.rec 2 (fun _ IH=>nextPrime (IH+1)) k=ithPrime k
  induction k with
  | zero=>rfl
  | succ k ih=>exact congrArg (fun x=>nextPrime (x+1)) ih
lemma z19 {α β σ} [Primcodable α] [Primcodable β] [Primcodable σ]
 {f:α → List β} {g:α → β → σ} (hf:Computable f) (hg:Computable₂ g) :
 Computable fun a=>(f a).map (g a):=by
 have hget:Computable fun q:α × ℕ × List σ=>(f q.1)[q.2.1]?:=
  Primrec.list_getElem?.to_comp.comp (hf.comp Computable.fst) (Computable.fst.comp Computable.snd)
 have hsome:Computable₂ fun (q:α × ℕ × List σ) (x:β)=>q.2.2++[g q.1 x]:=
  Primrec.list_append.to_comp.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
   (Primrec.list_cons.to_comp.comp (hg.comp (Computable.fst.comp Computable.fst) Computable.snd) (Computable.const ([]:List σ)))
 have hstep:Computable₂ fun (a:α) (p:ℕ × List σ) =>
  match (f a)[p.1]? with | some x=>p.2++[g a x] | none=>p.2:=
  (Computable.option_casesOn hget (Computable.snd.comp Computable.snd) hsome).of_eq fun q=>by
   dsimp only;cases (f q.1)[q.2.1]? <;> rfl
 exact (Computable.nat_rec (Computable.list_length.comp hf) (Computable.const ([]:List σ)) hstep).of_eq fun a=>by
  have hinv:∀ k ≤ (f a).length,
   Nat.rec ([]:List σ) (fun i acc=>match (f a)[i]? with | some x=>acc++[g a x] | none=>acc) k =
   ((f a).take k).map (g a):=fun k=>by
   induction k with
   | zero=>intro _;simp
   | succ k ih =>
    intro hk
    rw [List.take_succ_eq_append_getElem (by omega),List.map_append,List.map_singleton]
    dsimp only
    rw [ih (by omega),show (f a)[k]?=some (f a)[k] by simp [show k < (f a).length by omega]]
  simpa using hinv (f a).length le_rfl
lemma z1h {α β σ} [Primcodable α] [Primcodable β] [Primcodable σ]
 {f:α → List β} {g:α → β → List σ} (hf:Computable f) (hg:Computable₂ g) :
 Computable fun a=>(f a).flatMap (g a):=by
 have hget:Computable fun q:α × ℕ × List σ=>(f q.1)[q.2.1]?:=
  Primrec.list_getElem?.to_comp.comp (hf.comp Computable.fst) (Computable.fst.comp Computable.snd)
 have hsome:Computable₂ fun (q:α × ℕ × List σ) (x:β)=>q.2.2++g q.1 x:=
  Primrec.list_append.to_comp.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
   (hg.comp (Computable.fst.comp Computable.fst) Computable.snd)
 have hstep:Computable₂ fun (a:α) (p:ℕ × List σ) =>
  match (f a)[p.1]? with | some x=>p.2++g a x | none=>p.2:=
  (Computable.option_casesOn hget (Computable.snd.comp Computable.snd) hsome).of_eq fun q=>by
   dsimp only;cases (f q.1)[q.2.1]? <;> rfl
 exact (Computable.nat_rec (Computable.list_length.comp hf) (Computable.const ([]:List σ)) hstep).of_eq fun a=>by
  have hinv:∀ k ≤ (f a).length,
   Nat.rec ([]:List σ) (fun i acc=>match (f a)[i]? with | some x=>acc++g a x | none=>acc) k =
   ((f a).take k).flatMap (g a):=fun k=>by
   induction k with
   | zero=>intro _;simp
   | succ k ih =>
    intro hk
    rw [List.take_succ_eq_append_getElem (by omega),List.flatMap_append,List.flatMap_singleton]
    dsimp only
    rw [ih (by omega),show (f a)[k]?=some (f a)[k] by simp [show k < (f a).length by omega]]
  simpa using hinv (f a).length le_rfl
lemma computable_rmBlockLen:Computable rmBlockLen:=by
 have hL:Computable₂ fun (_:z6) (x:ℕ × ℕ)=>ithPrime x.1+3:=
  Primrec.nat_add.to_comp.comp (computable_ithPrime.comp (Computable.fst.comp Computable.snd))
   (Computable.const 3)
 have hR:Computable₂ fun (_:z6) (x:ℕ × ℕ × ℕ)=>3*ithPrime x.1+3:=
  Primrec.nat_add.to_comp.comp
   (Primrec.nat_mul.to_comp.comp (Computable.const 3)
    (computable_ithPrime.comp (Computable.fst.comp Computable.snd)))
   (Computable.const 3)
 exact (Computable.sumCasesOn Computable.id hL hR).of_eq fun ins=>by cases ins <;> simp [rmBlockLen]
lemma computable_list_sum_nat:Computable (List.sum:List ℕ → ℕ):=by
 have hadd:Primrec₂ fun (_:List ℕ) (p:ℕ × ℕ)=>p.1+p.2:=Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
 exact (Primrec.list_foldl Primrec.id (Primrec.const 0) hadd).to_comp.of_eq fun l=>by
  have h:∀ (l:List ℕ) (a:ℕ),l.foldl (·+·) a=a+l.sum:=fun l=>by
   induction l with
   | nil=>intro a;simp
   | cons x xs ih=>intro a;simp only[List.foldl_cons,List.sum_cons,ih];omega
  exact (h l 0).trans (zero_add _)
lemma computable_rmBlockOff:Computable₂ rmBlockOff:=by
 have htake:Primrec₂ (fun (rm:List z6) (i:ℕ)=>rm.take i):=by
  have hstep:Primrec₂ (fun (a:List z6 × ℕ) (b:ℕ × List z6) =>
   if b.1 < a.2 then match a.1[b.1]? with | some x=>b.2++[x] | none=>b.2
   else b.2):=by
   have hcond:PrimrecPred fun q:(List z6 × ℕ) × (ℕ × List z6)=>q.2.1 < q.1.2:=PrimrecRel.comp Primrec.nat_lt (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)
   have hget:Primrec fun q:(List z6 × ℕ) × (ℕ × List z6)=>q.1.1[q.2.1]?:=Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
   have hsome:Primrec₂ fun (q:(List z6 × ℕ) × (ℕ × List z6)) (x:z6)=>q.2.2++[x]:=Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.list_cons.comp Primrec.snd (Primrec.const ([]:List z6)))
   have hopt:=Primrec.option_casesOn hget (Primrec.snd.comp Primrec.snd) hsome
   exact Primrec.ite hcond (hopt.of_eq fun q=>by cases q.1.1[q.2.1]? <;> rfl) (Primrec.snd.comp Primrec.snd)
  have hrec:=Primrec.nat_rec' (Primrec.snd) (Primrec.const ([]:List z6)) hstep
  exact hrec.of_eq fun q=>by
   have hinv:∀ k ≤ q.2,Nat.rec ([]:List z6)
    (fun j acc=>if j < q.2 then match q.1[j]? with | some x=>acc++[x] | none=>acc else acc) k =
    q.1.take k:=fun k=>by
    induction k with
    | zero=>intro _;simp
    | succ k ih =>
     intro hk;change (if k < q.2 then match q.1[k]? with | some x=>Nat.rec ([]:List z6) (fun j acc=>if j < q.2 then match q.1[j]? with | some x=>acc++[x] | none=>acc else acc) k++[x] | none=>Nat.rec ([]:List z6) (fun j acc=>if j < q.2 then match q.1[j]? with | some x=>acc++[x] | none=>acc else acc) k else Nat.rec ([]:List z6) (fun j acc=>if j < q.2 then match q.1[j]? with | some x=>acc++[x] | none=>acc else acc) k)=q.1.take (k+1)
     rw [ih (by omega),if_pos (by omega:k < q.2)]
     by_cases hlt:k < q.1.length
     · rw [List.take_succ_eq_append_getElem hlt];simp [hlt]
     · simp [List.getElem?_eq_none (by omega:q.1.length ≤ k),
        List.take_of_length_le (by omega:q.1.length ≤ k+1),
        List.take_of_length_le (by omega:q.1.length ≤ k)]
   exact hinv q.2 le_rfl
 exact computable_list_sum_nat.comp (z19 htake.to_comp (computable_rmBlockLen.comp Computable.snd))
lemma z1z:Computable fun q:ℕ × ℕ × ℕ=>cmMulBlock q.1 q.2.1 q.2.2:=by
 have off:Primrec fun q:ℕ × ℕ × ℕ=>q.1:=Primrec.fst
 have P:Primrec fun q:ℕ × ℕ × ℕ=>q.2.1:=Primrec.fst.comp Primrec.snd
 have ex:Primrec fun q:ℕ × ℕ × ℕ=>q.2.2:=Primrec.snd.comp Primrec.snd
 have i0:Primrec fun q:ℕ × ℕ × ℕ=>(Sum.inr (0,q.1+q.2.1+1,q.1+1):zH):=
  Primrec.sumInr.comp ((Primrec.const (0:Fin 2)).pair
   ((Primrec.nat_add.comp (Primrec.nat_add.comp off P) (Primrec.const 1)).pair
    (Primrec.nat_add.comp off (Primrec.const 1))))
 have hmap_fn:Primrec₂ fun (q:ℕ × ℕ × ℕ) (j:ℕ) =>
  (Sum.inl (1,if j+1=q.2.1 then q.1 else q.1+j+2):zH):=
  Primrec.sumInl.comp ((Primrec.const (1:Fin 2)).pair
   (Primrec.ite (PrimrecRel.comp Primrec.eq (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)) (P.comp Primrec.fst))
    (off.comp Primrec.fst)
    (Primrec.nat_add.comp (Primrec.nat_add.comp (off.comp Primrec.fst) Primrec.snd) (Primrec.const 2))))
 have hmap:=Primrec.list_map (Primrec.list_range.comp P) hmap_fn
 have i1:Primrec fun q:ℕ × ℕ × ℕ=>(Sum.inr (1,q.2.2,q.1+q.2.1+2):zH):=
  Primrec.sumInr.comp ((Primrec.const (1:Fin 2)).pair
   (ex.pair (Primrec.nat_add.comp (Primrec.nat_add.comp off P) (Primrec.const 2))))
 have i2:Primrec fun q:ℕ × ℕ × ℕ=>(Sum.inl (0,q.1+q.2.1+1):zH):=
  Primrec.sumInl.comp ((Primrec.const (0:Fin 2)).pair
   (Primrec.nat_add.comp (Primrec.nat_add.comp off P) (Primrec.const 1)))
 exact (Primrec.list_cons.comp i0
  (Primrec.list_append.comp hmap
   (Primrec.list_cons.comp i1 (Primrec.list_cons.comp i2 (Primrec.const []))))).to_comp.of_eq fun q=>by
  simp [cmMulBlock]
lemma z1D:Computable fun q:(ℕ × ℕ) × (ℕ × ℕ)=>cmDivBlock q.1.1 q.1.2 q.2.1 q.2.2:=by
 have off:Primrec fun q:(ℕ × ℕ) × (ℕ × ℕ)=>q.1.1:=Primrec.fst.comp Primrec.fst
 have P:Primrec fun q:(ℕ × ℕ) × (ℕ × ℕ)=>q.1.2:=Primrec.snd.comp Primrec.fst
 have qz:Primrec fun q:(ℕ × ℕ) × (ℕ × ℕ)=>q.2.1:=Primrec.fst.comp Primrec.snd
 have qp:Primrec fun q:(ℕ × ℕ) × (ℕ × ℕ)=>q.2.2:=Primrec.snd.comp Primrec.snd
 have m1_fn:Primrec₂ fun (q:(ℕ × ℕ) × (ℕ × ℕ)) (j:ℕ) =>
  (Sum.inr (0,if j=0 then q.1.1+q.1.2+1 else q.1.1+q.1.2+3+(q.1.2 - 1 - j),q.1.1+j+1):zH):=
  Primrec.sumInr.comp ((Primrec.const (0:Fin 2)).pair
   ((Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.snd (Primrec.const 0))
    (Primrec.nat_add.comp (Primrec.nat_add.comp (off.comp Primrec.fst) (P.comp Primrec.fst)) (Primrec.const 1))
    (Primrec.nat_add.comp
     (Primrec.nat_add.comp (Primrec.nat_add.comp (off.comp Primrec.fst) (P.comp Primrec.fst)) (Primrec.const 3))
     (Primrec.nat_sub.comp (Primrec.nat_sub.comp (P.comp Primrec.fst) (Primrec.const 1)) Primrec.snd))).pair
    (Primrec.nat_add.comp (Primrec.nat_add.comp (off.comp Primrec.fst) Primrec.snd) (Primrec.const 1))))
 have m1:=Primrec.list_map (Primrec.list_range.comp P) m1_fn
 have mid:=Primrec.list_cons.comp
  (Primrec.sumInl.comp ((Primrec.const (1:Fin 2)).pair off))
  (Primrec.list_cons.comp
   (Primrec.sumInr.comp ((Primrec.const (1:Fin 2)).pair
    (qp.pair (Primrec.nat_add.comp (Primrec.nat_add.comp off P) (Primrec.const 2)))))
   (Primrec.list_cons.comp
    (Primrec.sumInl.comp ((Primrec.const (0:Fin 2)).pair
     (Primrec.nat_add.comp (Primrec.nat_add.comp off P) (Primrec.const 1)))) (Primrec.const [])))
 have m2_fn:Primrec₂ fun (q:(ℕ × ℕ) × (ℕ × ℕ)) (i:ℕ) =>
  (Sum.inl (0,q.1.1+q.1.2+3+i+1):zH):=
  Primrec.sumInl.comp ((Primrec.const (0:Fin 2)).pair
   (Primrec.nat_add.comp
    (Primrec.nat_add.comp
     (Primrec.nat_add.comp (Primrec.nat_add.comp (off.comp Primrec.fst) (P.comp Primrec.fst)) (Primrec.const 3))
     Primrec.snd) (Primrec.const 1)))
 have m2:=Primrec.list_map (Primrec.list_range.comp (Primrec.nat_sub.comp P (Primrec.const 1))) m2_fn
 have mid2:=Primrec.list_cons.comp
  (Primrec.sumInr.comp ((Primrec.const (1:Fin 2)).pair
   (qz.pair (Primrec.nat_add.comp (Primrec.nat_add.comp off (Primrec.nat_mul.comp (Primrec.const 2) P)) (Primrec.const 3)))))
  (Primrec.const ([]:List zH))
 have m3_fn:Primrec₂ fun (q:(ℕ × ℕ) × (ℕ × ℕ)) (i:ℕ) =>
  (Sum.inl (0,if i+1=q.1.2 then q.1.1+2*q.1.2+2 else q.1.1+2*q.1.2+3+i+1):zH):=
  Primrec.sumInl.comp ((Primrec.const (0:Fin 2)).pair
   (Primrec.ite (PrimrecRel.comp Primrec.eq (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)) (P.comp Primrec.fst))
    (Primrec.nat_add.comp (Primrec.nat_add.comp (off.comp Primrec.fst) (Primrec.nat_mul.comp (Primrec.const 2) (P.comp Primrec.fst))) (Primrec.const 2))
    (Primrec.nat_add.comp
     (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp (off.comp Primrec.fst) (Primrec.nat_mul.comp (Primrec.const 2) (P.comp Primrec.fst))) (Primrec.const 3))
      Primrec.snd) (Primrec.const 1))))
 have m3:=Primrec.list_map (Primrec.list_range.comp P) m3_fn
 exact (Primrec.list_append.comp m1
  (Primrec.list_append.comp mid
   (Primrec.list_append.comp m2 (Primrec.list_append.comp mid2 m3)))).to_comp.of_eq fun q=>by
  simp [cmDivBlock,List.append_assoc]
private lemma z3x {α β γ δ σ} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ] [Primcodable σ]
 (F:β × γ × δ → σ) (a:α → β) (b:α → γ) (c:α → δ)
 (hF:Computable F) (ha:Computable a) (hb:Computable b) (hc:Computable c) :
 Computable fun x=>F (a x,b x,c x):=
 hF.comp (ha.pair (hb.pair hc))
private lemma z3A {α β γ δ ε σ} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ] [Primcodable ε] [Primcodable σ]
 (F:(β × γ) × (δ × ε) → σ) (a:α → β) (b:α → γ) (c:α → δ) (d:α → ε)
 (hF:Computable F) (ha:Computable a) (hb:Computable b) (hc:Computable c) (hd:Computable d) :
 Computable fun x=>F ((a x,b x),(c x,d x)):=
 hF.comp ((ha.pair hb).pair (hc.pair hd))
private lemma z2T {α β γ σ} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]
 (s:α → β ⊕ γ) (f:α → β → σ) (g:α → γ → σ)
 (hs:Computable s) (hf:Computable₂ f) (hg:Computable₂ g) :
 Computable fun a=>Sum.elim (f a) (g a) (s a):=
 (Computable.sumCasesOn hs hf hg).of_eq fun a=>by cases s a <;> rfl
private lemma z3l:Computable fun p:(List z6 × ℕ × z6) × (ℕ × ℕ)=>rmBlockOff p.1.1 p.1.2.1:=
 computable_rmBlockOff.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp (Computable.snd.comp Computable.fst))
private lemma z3g:Computable fun p:(List z6 × ℕ × z6) × (ℕ × ℕ)=>ithPrime p.2.1:=
 computable_ithPrime.comp (Computable.fst.comp Computable.snd)
private lemma z3e:Computable fun p:(List z6 × ℕ × z6) × (ℕ × ℕ)=>rmBlockOff p.1.1 p.2.2:=
 computable_rmBlockOff.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.snd)
private lemma z1r :
 Computable fun p:(List z6 × ℕ × z6) × (ℕ × ℕ) =>
  cmMulBlock (rmBlockOff p.1.1 p.1.2.1) (ithPrime p.2.1) (rmBlockOff p.1.1 p.2.2):=
 z3x (fun q:ℕ × ℕ × ℕ=>cmMulBlock q.1 q.2.1 q.2.2) _ _ _
  z1z z3l z3g z3e
private lemma z3f:Computable fun p:(List z6 × ℕ × z6) × (ℕ × ℕ × ℕ)=>rmBlockOff p.1.1 p.1.2.1:=
 computable_rmBlockOff.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp (Computable.snd.comp Computable.fst))
private lemma z3k:Computable fun p:(List z6 × ℕ × z6) × (ℕ × ℕ × ℕ)=>ithPrime p.2.1:=
 computable_ithPrime.comp (Computable.fst.comp Computable.snd)
private lemma z3d:Computable fun p:(List z6 × ℕ × z6) × (ℕ × ℕ × ℕ)=>rmBlockOff p.1.1 p.2.2.1:=
 computable_rmBlockOff.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp (Computable.snd.comp Computable.snd))
private lemma z3i:Computable fun p:(List z6 × ℕ × z6) × (ℕ × ℕ × ℕ)=>rmBlockOff p.1.1 p.2.2.2:=
 computable_rmBlockOff.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp (Computable.snd.comp Computable.snd))
private lemma z1p :
 Computable fun p:(List z6 × ℕ × z6) × (ℕ × ℕ × ℕ) =>
  cmDivBlock (rmBlockOff p.1.1 p.1.2.1) (ithPrime p.2.1) (rmBlockOff p.1.1 p.2.2.1) (rmBlockOff p.1.1 p.2.2.2):=
 z3A (fun q:(ℕ × ℕ) × (ℕ × ℕ)=>cmDivBlock q.1.1 q.1.2 q.2.1 q.2.2) _ _ _ _
  z1D z3f z3k z3d z3i
private lemma z3G {α β σ} [Primcodable α] [Primcodable β] [Primcodable σ]
 (F:β → σ) (g:α → β) (hF:Computable F) (hg:Computable g) :
 Computable fun a=>F (g a):=
 hF.comp hg
private lemma z2P {α β σ} [Primcodable α] [Primcodable β] [Primcodable σ]
 (o:α → Option β) (z:α → σ) (s:α → β → σ)
 (ho:Computable o) (hz:Computable z) (hs:Computable₂ s) :
 Computable fun a=>Option.elim (o a) (z a) (s a):=
 (Computable.option_casesOn ho hz hs).of_eq fun a=>by cases o a <;> rfl
lemma computable_rmTo2CM:Computable rmTo2CM:=by
 have hinstr:Computable fun p:List z6 × ℕ × z6=>rmInstrTo2CM p.1 p.2.1 p.2.2:=
  (z2T (fun p:List z6 × ℕ × z6=>p.2.2)
   (fun p x=>cmMulBlock (rmBlockOff p.1 p.2.1) (ithPrime x.1) (rmBlockOff p.1 x.2))
   (fun p x=>cmDivBlock (rmBlockOff p.1 p.2.1) (ithPrime x.1) (rmBlockOff p.1 x.2.1) (rmBlockOff p.1 x.2.2))
   (Computable.snd.comp Computable.snd) z1r z1p).of_eq fun p=>by
   cases p.2.2 <;> rfl
 have hsome:Computable₂ fun (p:List z6 × ℕ) (ins:z6)=>rmInstrTo2CM p.1 p.2 ins:=
  z3G (fun q:List z6 × ℕ × z6=>rmInstrTo2CM q.1 q.2.1 q.2.2)
   (fun q:(List z6 × ℕ) × z6=>(q.1.1,q.1.2,q.2))
   hinstr ((Computable.fst.comp Computable.fst).pair ((Computable.snd.comp Computable.fst).pair Computable.snd))
 have hbody:Computable₂ fun (rm:List z6) (i:ℕ) =>
  Option.elim (rm[i]?) ([]:List zH) (fun ins=>rmInstrTo2CM rm i ins):=
  z2P (fun p:List z6 × ℕ=>p.1[p.2]?)
   (fun _=>([]:List zH))
   (fun p ins=>rmInstrTo2CM p.1 p.2 ins)
   Primrec.list_getElem?.to_comp (Computable.const ([]:List zH)) hsome
 exact (z1h (Primrec.list_range.comp Primrec.list_length).to_comp hbody).of_eq fun rm=>by
  simp only[rmTo2CM]
  congr 1;funext i;cases rm[i]? <;> rfl
lemma primrec_cmTo1CP:Primrec cmTo1CP:=by
 have hbody:Primrec₂ fun (cm:List zH) (q:ℕ) =>
  match cm[q]? with
  | some (.inl (⟨0,_⟩,r))=>[(r,q,(3:Fin 7))]
  | some (.inl (⟨1,_⟩,r))=>[(r,q,(4:Fin 7))]
  | some (.inr (⟨0,_⟩,qz,qp))=>[(qz,q,(1:Fin 7)),(qp,q,(5:Fin 7))]
  | some (.inr (⟨1,_⟩,qz,qp))=>[(qz,q,(2:Fin 7)),(qp,q,(6:Fin 7))]
  | none=>[]:=by
  have hL:Primrec₂ fun (a:List zH × ℕ) (x:Fin 2 × ℕ) =>
   match x.1 with | ⟨0,_⟩=>[(x.2,a.2,(3:Fin 7))] | ⟨1,_⟩=>[(x.2,a.2,(4:Fin 7))]:=
   (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const (0:Fin 2)))
    (Primrec.list_cons.comp ((Primrec.snd.comp Primrec.snd).pair
     ((Primrec.snd.comp Primrec.fst).pair (Primrec.const (3:Fin 7)))) (Primrec.const ([]:List zD)))
    (Primrec.list_cons.comp ((Primrec.snd.comp Primrec.snd).pair
     ((Primrec.snd.comp Primrec.fst).pair (Primrec.const (4:Fin 7)))) (Primrec.const ([]:List zD)))).of_eq fun p=>by
    rcases p.2 with ⟨⟨c,hc⟩,r⟩;have:c=0 ∨ c=1:=by omega
    rcases this with rfl | rfl <;> rfl
  have hR:Primrec₂ fun (a:List zH × ℕ) (x:Fin 2 × ℕ × ℕ) =>
   match x.1 with
   | ⟨0,_⟩=>[(x.2.1,a.2,(1:Fin 7)),(x.2.2,a.2,(5:Fin 7))]
   | ⟨1,_⟩=>[(x.2.1,a.2,(2:Fin 7)),(x.2.2,a.2,(6:Fin 7))]:=
   (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const (0:Fin 2)))
    (Primrec.list_cons.comp ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
     ((Primrec.snd.comp Primrec.fst).pair (Primrec.const (1:Fin 7))))
     (Primrec.list_cons.comp ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).pair
      ((Primrec.snd.comp Primrec.fst).pair (Primrec.const (5:Fin 7)))) (Primrec.const ([]:List zD))))
    (Primrec.list_cons.comp ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
     ((Primrec.snd.comp Primrec.fst).pair (Primrec.const (2:Fin 7))))
     (Primrec.list_cons.comp ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).pair
      ((Primrec.snd.comp Primrec.fst).pair (Primrec.const (6:Fin 7)))) (Primrec.const ([]:List zD))))).of_eq fun p=>by
    rcases p.2 with ⟨⟨c,hc⟩,qz,qp⟩;have:c=0 ∨ c=1:=by omega
    rcases this with rfl | rfl <;> rfl
  have hL':Primrec₂ fun (p:(List zH × ℕ) × zH) (x:Fin 2 × ℕ) =>
   match x.1 with | ⟨0,_⟩=>[(x.2,p.1.2,(3:Fin 7))] | ⟨1,_⟩=>[(x.2,p.1.2,(4:Fin 7))]:=
   hL.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hR':Primrec₂ fun (p:(List zH × ℕ) × zH) (x:Fin 2 × ℕ × ℕ) =>
   match x.1 with
   | ⟨0,_⟩=>[(x.2.1,p.1.2,(1:Fin 7)),(x.2.2,p.1.2,(5:Fin 7))]
   | ⟨1,_⟩=>[(x.2.1,p.1.2,(2:Fin 7)),(x.2.2,p.1.2,(6:Fin 7))]:=
   hR.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hsome:Primrec₂ fun (a:List zH × ℕ) (ins:zH)=>match ins with | .inl (⟨0,_⟩,r)=>[(r,a.2,(3:Fin 7))] | .inl (⟨1,_⟩,r)=>[(r,a.2,(4:Fin 7))] | .inr (⟨0,_⟩,qz,qp)=>[(qz,a.2,(1:Fin 7)),(qp,a.2,(5:Fin 7))] | .inr (⟨1,_⟩,qz,qp)=>[(qz,a.2,(2:Fin 7)),(qp,a.2,(6:Fin 7))]:=
   (Primrec.sumCasesOn Primrec.snd hL' hR').of_eq fun p=>by
    cases p.2 with
    | inl cp=>rcases cp with ⟨⟨c,hc⟩,r⟩;match c,hc with | 0,_=>rfl | 1,_=>rfl
    | inr cp=>rcases cp with ⟨⟨c,hc⟩,qz,qp⟩;match c,hc with | 0,_=>rfl | 1,_=>rfl
  exact (Primrec.option_casesOn Primrec.list_getElem? (Primrec.const ([]:List zD)) hsome).of_eq fun p=>by
   dsimp only
   cases hget:p.1[p.2]? with
   | none=>simp
   | some ins=>cases ins with
    | inl cp=>rcases cp with ⟨⟨c,hc⟩,r⟩;match c,hc with | 0,_=>simp | 1,_=>simp
    | inr cp=>rcases cp with ⟨⟨c,hc⟩,qz,qp⟩;match c,hc with | 0,_=>simp | 1,_=>simp
 exact (Primrec.list_cons.comp
  (Primrec.list_length.pair (Primrec.list_length.pair (Primrec.const (0:Fin 7))))
  (Primrec.list_flatMap (Primrec.list_range.comp Primrec.list_length) hbody)).of_eq fun _=>rfl
noncomputable def pickPrime (N:ℕ):ℕ:=nextPrime (max 7 (6*N+7))
lemma z2J (N:ℕ) :
 7 ≤ pickPrime N ∧ 6*N+6 < pickPrime N ∧ (pickPrime N).Prime:=by
 have h:=z11 (max 7 (6*N+7))
 exact ⟨by dsimp [pickPrime];omega,by dsimp [pickPrime];omega,h.2⟩
lemma computable_pickPrime:Computable pickPrime:=
 computable_nextPrime.comp (Primrec.nat_max.comp (Primrec.const 7)
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 6) Primrec.id) (Primrec.const 7))).to_comp
private lemma z0l (n:ℕ):Encodable.encode (Int.ofNat n)=2*n:=by
 simp [Encodable.encode,Equiv.intEquivNat,Equiv.intEquivNatSumNat,Equiv.natSumNatEquivNat_apply];rfl
private lemma enc_coe (n:ℕ):Encodable.encode (n:ℤ)=2*n:=z0l n
private lemma z2v:Encodable.encode (0:ℤ)=0:=z0l 0
private lemma z0i (n:ℕ):Encodable.encode (Int.negSucc n)=2*n+1:=by
 simp [Encodable.encode,Equiv.intEquivNat,Equiv.intEquivNatSumNat,Equiv.natSumNatEquivNat_apply]
private lemma z2h (n:ℕ):(2*n).bodd=false:=by simp [Nat.bodd_mul]
private lemma z1I (n:ℕ):(2*n+1).bodd=true:=by simp [Nat.bodd_mul]
private lemma z2e (n:ℕ):(2*n).div2=n:=by rw [Nat.div2_val];omega
private lemma z1H (n:ℕ):(2*n+1).div2=n:=by rw [Nat.div2_val];omega
lemma primrec_ofNat_int:Primrec (Int.ofNat:ℕ → ℤ):=
 Primrec.encode_iff.mp <|
  (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).of_eq fun n=>(z0l n).symm
lemma primrec_int_neg:Primrec (Neg.neg:ℤ → ℤ):=by
 have he:∀ z:ℤ,Encodable.encode (-z) =
  let e:=Encodable.encode z
  if e % 2=0 then (if e=0 then 0 else e - 1) else e+1:=by
  intro z;cases z with
  | ofNat n =>
   cases n with
   | zero=>simp [z2v]
   | succ k =>
    have hneg : -(Int.ofNat (k+1))=Int.negSucc k:=rfl
    rw [hneg,z0i,z0l];simp;omega
  | negSucc k =>
   have hneg : -(Int.negSucc k)=Int.ofNat (k+1):=rfl
   rw [hneg,z0l,z0i];simp;omega
 exact Primrec.encode_iff.mp <|
  (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 0))
   (Primrec.ite (Primrec.eq.comp Primrec.encode (Primrec.const 0)) (Primrec.const 0)
    (Primrec.nat_sub.comp Primrec.encode (Primrec.const 1)))
   (Primrec.nat_add.comp Primrec.encode (Primrec.const 1))).of_eq fun z=>(he z).symm
lemma primrec_int_add:Primrec₂ ((·+·):ℤ → ℤ → ℤ):=by
 let encAdd (ea eb:ℕ):ℕ:=
  let sa:=ea.bodd;let sb:=eb.bodd
  let ma:=if sa then ea.div2+1 else ea.div2
  let mb:=if sb then eb.div2+1 else eb.div2
  if sa=sb then (if sa then 2*(ma+mb - 1)+1 else 2*(ma+mb))
  else if ma ≤ mb then (if sb then (if mb=ma then 0 else 2*(mb - ma - 1)+1) else 2*(mb - ma))
  else (if sa then 2*(ma - mb - 1)+1 else 2*(ma - mb))
 have hspec:∀ a b:ℤ,Encodable.encode (a+b)=encAdd (Encodable.encode a) (Encodable.encode b):=by
  intro a b
  cases a with
  | ofNat ma =>
   cases b with
   | ofNat mb =>
    simp only[encAdd,z0l,z2h,z2e,Bool.false_eq_true,↓reduceIte];rw [show Int.ofNat ma+Int.ofNat mb=Int.ofNat (ma+mb) from rfl,z0l]
   | negSucc nb =>
    simp only[encAdd,z0l,z0i,z2h,z1I,z2e,z1H,Bool.false_eq_true,↓reduceIte]
    by_cases h:ma ≤ nb+1
    · by_cases he:nb+1=ma
      · have hsum:(Int.ofNat ma)+(Int.negSucc nb)=0:=by
         change (ma:ℤ)+-((nb+1:ℕ):ℤ)=0;omega
        rw [hsum,z2v];simp [he]
      · have hsum:(Int.ofNat ma)+(Int.negSucc nb)=Int.negSucc (nb - ma):=by
         change (ma:ℤ)+-((nb+1:ℕ):ℤ) = -((nb - ma+1:ℕ):ℤ);omega
        rw [hsum,z0i];simp [h,he];omega
    · have hsum:(Int.ofNat ma)+(Int.negSucc nb)=Int.ofNat (ma - (nb+1)):=by
       change (ma:ℤ)+-((nb+1:ℕ):ℤ)=((ma - (nb+1):ℕ):ℤ);omega
      rw [hsum,z0l];simp [h]
  | negSucc na =>
   cases b with
   | ofNat mb =>
    simp only[encAdd,z0l,z0i,z2h,z1I,z2e,z1H,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte]
    by_cases h:na+1 ≤ mb
    · have hsum:(Int.negSucc na)+(Int.ofNat mb)=Int.ofNat (mb - (na+1)):=by
       change -((na+1:ℕ):ℤ)+(mb:ℤ)=((mb - (na+1):ℕ):ℤ);omega
      rw [hsum,z0l];simp [h]
    · have hsum:(Int.negSucc na)+(Int.ofNat mb)=Int.negSucc (na - mb):=by
       change -((na+1:ℕ):ℤ)+(mb:ℤ) = -((na - mb+1:ℕ):ℤ);omega
      rw [hsum,z0i];simp [h];omega
   | negSucc nb =>
    have:(Int.negSucc na)+(Int.negSucc nb)=Int.negSucc (na+nb+1):=by omega
    simp only[encAdd,this,z0i,z1I,z1H,↓reduceIte]
    omega
 have ea:Primrec fun q:ℤ × ℤ=>Encodable.encode q.1:=Primrec.encode.comp Primrec.fst
 have eb:Primrec fun q:ℤ × ℤ=>Encodable.encode q.2:=Primrec.encode.comp Primrec.snd
 have sa:=Primrec.nat_bodd.comp ea
 have sb:=Primrec.nat_bodd.comp eb
 have ma:=Primrec.cond sa (Primrec.nat_add.comp (Primrec.nat_div2.comp ea) (Primrec.const 1)) (Primrec.nat_div2.comp ea)
 have mb:=Primrec.cond sb (Primrec.nat_add.comp (Primrec.nat_div2.comp eb) (Primrec.const 1)) (Primrec.nat_div2.comp eb)
 have h1:=Primrec.cond sa
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp (Primrec.nat_add.comp ma mb) (Primrec.const 1))) (Primrec.const 1))
  (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp ma mb))
 have h2:=Primrec.cond sb
  (Primrec.ite (Primrec.eq.comp mb ma) (Primrec.const 0)
   (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp (Primrec.nat_sub.comp mb ma) (Primrec.const 1))) (Primrec.const 1)))
  (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp mb ma))
 have h3:=Primrec.cond sa
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp (Primrec.nat_sub.comp ma mb) (Primrec.const 1))) (Primrec.const 1))
  (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp ma mb))
 exact Primrec.encode_iff.mp <|
  (Primrec.ite (Primrec.eq.comp sa sb) h1 (Primrec.ite (Primrec.nat_le.comp ma mb) h2 h3)).of_eq
   fun q=>by rw [hspec q.1 q.2];simp only[encAdd];cases (Encodable.encode q.1).bodd <;> cases (Encodable.encode q.2).bodd <;> simp
lemma primrec_int_sub:Primrec₂ ((· - ·):ℤ → ℤ → ℤ):=
 (primrec_int_add.comp Primrec.fst (primrec_int_neg.comp Primrec.snd)).of_eq fun q=>(sub_eq_add_neg q.1 q.2).symm
lemma primrec_int_mul:Primrec₂ ((·*·):ℤ → ℤ → ℤ):=by
 let encMul (ea eb:ℕ):ℕ:=
  let sa:=ea.bodd;let sb:=eb.bodd
  let ma:=if sa then ea.div2+1 else ea.div2
  let mb:=if sb then eb.div2+1 else eb.div2
  let m:=ma*mb
  if m=0 then 0 else if sa=sb then 2*m else 2*(m - 1)+1
 have hspec:∀ a b:ℤ,Encodable.encode (a*b)=encMul (Encodable.encode a) (Encodable.encode b):=by
  intro a b
  cases a with
  | ofNat ma =>
   cases b with
   | ofNat mb =>
    simp only[encMul,z0l,z2h,z2e,Bool.false_eq_true,↓reduceIte];rw [show Int.ofNat ma*Int.ofNat mb=Int.ofNat (ma*mb) from rfl,z0l]
    split_ifs with h <;> simp [h]
   | negSucc nb =>
    simp only[encMul,z0l,z0i,z2h,z1I,z2e,z1H,Bool.false_eq_true,↓reduceIte]
    by_cases h:ma=0
    · subst h;simp [z2v]
    · have hm:ma*(nb+1) ≠ 0:=Nat.mul_ne_zero h (Nat.succ_ne_zero nb)
      have hmul:(Int.ofNat ma)*(Int.negSucc nb)=Int.negSucc (ma*(nb+1) - 1):=by
       have:Int.negSucc nb = -((nb+1:ℕ):ℤ):=rfl
       rw [this];change (ma:ℤ)*-((nb+1:ℕ):ℤ) = -((ma*(nb+1) - 1+1:ℕ):ℤ)
       rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)];push_cast;ring
      rw [hmul,z0i];simp [hm]
  | negSucc na =>
   cases b with
   | ofNat mb =>
    simp only[encMul,z0l,z0i,z2h,z1I,z2e,z1H,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte]
    by_cases h:mb=0
    · subst h;simp [z2v]
    · have hm:(na+1)*mb ≠ 0:=Nat.mul_ne_zero (Nat.succ_ne_zero na) h
      have hmul:(Int.negSucc na)*(Int.ofNat mb)=Int.negSucc ((na+1)*mb - 1):=by
       have:Int.negSucc na = -((na+1:ℕ):ℤ):=rfl
       rw [this];change -((na+1:ℕ):ℤ)*(mb:ℤ) = -(((na+1)*mb - 1+1:ℕ):ℤ)
       rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)];push_cast;ring
      rw [hmul,z0i];simp [hm]
   | negSucc nb =>
    have hmul:(Int.negSucc na)*(Int.negSucc nb)=Int.ofNat ((na+1)*(nb+1)):=by
     change -((na+1:ℕ):ℤ)*-((nb+1:ℕ):ℤ)=((na+1)*(nb+1):ℕ)
     push_cast;ring
    have hm:(na+1)*(nb+1) ≠ 0:=Nat.mul_ne_zero (Nat.succ_ne_zero na) (Nat.succ_ne_zero nb)
    simp only[encMul,hmul,hm,z0l,z0i,z1I,z1H,↓reduceIte]
 have ea:Primrec fun q:ℤ × ℤ=>Encodable.encode q.1:=Primrec.encode.comp Primrec.fst
 have eb:Primrec fun q:ℤ × ℤ=>Encodable.encode q.2:=Primrec.encode.comp Primrec.snd
 have sa:=Primrec.nat_bodd.comp ea
 have sb:=Primrec.nat_bodd.comp eb
 have ma:=Primrec.cond sa (Primrec.nat_add.comp (Primrec.nat_div2.comp ea) (Primrec.const 1)) (Primrec.nat_div2.comp ea)
 have mb:=Primrec.cond sb (Primrec.nat_add.comp (Primrec.nat_div2.comp eb) (Primrec.const 1)) (Primrec.nat_div2.comp eb)
 have m:=Primrec.nat_mul.comp ma mb
 exact Primrec.encode_iff.mp <|
  (Primrec.ite (Primrec.eq.comp m (Primrec.const 0)) (Primrec.const 0)
   (Primrec.ite (Primrec.eq.comp sa sb) (Primrec.nat_mul.comp (Primrec.const 2) m)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp m (Primrec.const 1))) (Primrec.const 1)))).of_eq
   fun q=>by rw [hspec q.1 q.2];simp only[encMul];cases (Encodable.encode q.1).bodd <;> cases (Encodable.encode q.2).bodd <;> simp
lemma primrec_shiftOf:Primrec shiftOf:=
 primrec_int_add.comp (primrec_int_mul.comp (Primrec.const (6:ℤ)) primrec_ofNat_int) (Primrec.const (2:ℤ))
lemma primrec_mul4:Primrec₂ mul4:=by
 have a00:Primrec fun q:Mat4 × Mat4=>q.1.1:=Primrec.fst.comp Primrec.fst
 have a01:Primrec fun q:Mat4 × Mat4=>q.1.2.1:=Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
 have a10:Primrec fun q:Mat4 × Mat4=>q.1.2.2.1:=Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
 have a11:Primrec fun q:Mat4 × Mat4=>q.1.2.2.2:=Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
 have b00:Primrec fun q:Mat4 × Mat4=>q.2.1:=Primrec.fst.comp Primrec.snd
 have b01:Primrec fun q:Mat4 × Mat4=>q.2.2.1:=Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
 have b10:Primrec fun q:Mat4 × Mat4=>q.2.2.2.1:=Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
 have b11:Primrec fun q:Mat4 × Mat4=>q.2.2.2.2:=Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
 exact (primrec_int_add.comp (primrec_int_mul.comp a00 b00) (primrec_int_mul.comp a01 b10)).pair
  ((primrec_int_add.comp (primrec_int_mul.comp a00 b01) (primrec_int_mul.comp a01 b11)).pair
   ((primrec_int_add.comp (primrec_int_mul.comp a10 b00) (primrec_int_mul.comp a11 b10)).pair
    (primrec_int_add.comp (primrec_int_mul.comp a10 b01) (primrec_int_mul.comp a11 b11))))
lemma primrec_edgeMat:Primrec₂ edgeMat:=by
 have pz:Primrec fun q:ℕ × Edge=>(q.1:ℤ):=primrec_ofNat_int.comp Primrec.fst
 have s:Primrec fun q:ℕ × Edge=>shiftOf q.2.1:=primrec_shiftOf.comp (Primrec.fst.comp Primrec.snd)
 have t:Primrec fun q:ℕ × Edge=>shiftOf q.2.2.1:=primrec_shiftOf.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
 have e:Primrec fun q:ℕ × Edge=>q.2.2.2.1:=Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
 have a:Primrec fun q:ℕ × Edge=>q.2.2.2.2.1:=Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
 have c:Primrec fun q:ℕ × Edge=>q.2.2.2.2.2:=Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
 have cM:=(Primrec.const (1:ℤ)).pair (t.pair ((Primrec.const (0:ℤ)).pair (Primrec.const (1:ℤ))))
 have ciM:=(Primrec.const (1:ℤ)).pair ((primrec_int_neg.comp s).pair ((Primrec.const (0:ℤ)).pair (Primrec.const (1:ℤ))))
 have dM:=(Primrec.const (1:ℤ)).pair ((primrec_int_neg.comp e).pair ((Primrec.const (0:ℤ)).pair pz))
 have mM:=a.pair ((Primrec.const (0:ℤ)).pair ((primrec_int_mul.comp c pz).pair (Primrec.const (1:ℤ))))
 exact (primrec_mul4.comp cM (primrec_mul4.comp mM (primrec_mul4.comp dM ciM))).of_eq fun _=>rfl
lemma primrec_startMat:Primrec₂ startMat:=by
 have pz:Primrec fun q:ℕ × ℕ=>(q.1:ℤ):=primrec_ofNat_int.comp Primrec.fst
 have qh:Primrec fun q:ℕ × ℕ=>q.2:=Primrec.snd
 have one_p:=primrec_int_sub.comp (Primrec.const (1:ℤ)) pz
 have one_p2:=primrec_int_sub.comp (Primrec.const (1:ℤ)) (primrec_int_mul.comp pz pz)
 have c0:=primrec_int_add.comp (Primrec.const (1:ℤ)) (primrec_int_mul.comp one_p (primrec_shiftOf.comp qh))
 have c1:=one_p
 have r0:=one_p2
 have r1:=primrec_int_neg.comp (primrec_int_add.comp pz (primrec_int_mul.comp one_p2 (Primrec.const (shiftOf 0))))
 exact ((primrec_int_mul.comp c0 r0).pair
  ((primrec_int_mul.comp c0 r1).pair
   ((primrec_int_mul.comp c1 r0).pair (primrec_int_mul.comp c1 r1)))).of_eq fun _=>rfl
lemma primrec_moduleEdges:Primrec fun q:(ℕ × ℕ) × (ℕ × zD)=>z4 q.1.1 q.1.2 q.2.1 q.2.2:=by
 have K:Primrec fun q:(ℕ × ℕ) × (ℕ × zD)=>q.1.1:=Primrec.fst.comp Primrec.fst
 have p:Primrec fun q:(ℕ × ℕ) × (ℕ × zD)=>q.1.2:=Primrec.snd.comp Primrec.fst
 have pz:Primrec fun q:(ℕ × ℕ) × (ℕ × zD)=>(q.1.2:ℤ):=primrec_ofNat_int.comp p
 have idx:Primrec fun q:(ℕ × ℕ) × (ℕ × zD)=>q.2.1:=Primrec.fst.comp Primrec.snd
 have src:Primrec fun q:(ℕ × ℕ) × (ℕ × zD)=>q.2.2.1:=Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
 have dst:Primrec fun q:(ℕ × ℕ) × (ℕ × zD)=>q.2.2.2.1:=Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
 have ki:Primrec fun q:(ℕ × ℕ) × (ℕ × zD)=>q.2.2.2.2:=Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
 have b:=Primrec.nat_add.comp K (Primrec.nat_mul.comp (Primrec.const 16) idx)
 have hmk:∀ (s t:(ℕ × ℕ) × (ℕ × zD) → ℕ) (e a c:(ℕ × ℕ) × (ℕ × zD) → ℤ),
  Primrec s → Primrec t → Primrec e → Primrec a → Primrec c →
  Primrec fun q=>((s q,t q,e q,a q,c q):Edge):=
  fun _ _ _ _ _ hs ht he ha hc=>hs.pair (ht.pair (he.pair (ha.pair hc)))
 have bA (k:ℕ):Primrec fun q:(ℕ × ℕ) × (ℕ × zD)=>q.1.1+16*q.2.1+k:=
  Primrec.nat_add.comp b (Primrec.const k)
 have h0:Primrec fun q:(ℕ × ℕ) × (ℕ × zD) =>
  ([(q.2.2.1,z5 q.1.1 q.2.1,0,1,(q.1.2:ℤ) - (q.1.2:ℤ)*(q.1.2:ℤ)),
   (q.2.2.1,z5 q.1.1 q.2.1+1,1,1,1 - (q.1.2:ℤ)),
   (z5 q.1.1 q.2.1+1,q.2.2.2.1,1,1,0),
   (z5 q.1.1 q.2.1,z5 q.1.1 q.2.1,0,1,0),
   (z5 q.1.1 q.2.1,q.2.2.2.1,1,1,0)]:List Edge):=
  Primrec.list_cons.comp (hmk _ _ _ _ _ src b (Primrec.const 0) (Primrec.const 1)
   (primrec_int_sub.comp pz (primrec_int_mul.comp pz pz)))
  (Primrec.list_cons.comp (hmk _ _ _ _ _ src (bA 1) (Primrec.const 1) (Primrec.const 1)
   (primrec_int_sub.comp (Primrec.const 1) pz))
  (Primrec.list_cons.comp (hmk _ _ _ _ _ (bA 1) dst (Primrec.const 1) (Primrec.const 1) (Primrec.const 0))
  (Primrec.list_cons.comp (hmk _ _ _ _ _ b b (Primrec.const 0) (Primrec.const 1) (Primrec.const 0))
  (Primrec.list_cons.comp (hmk _ _ _ _ _ b dst (Primrec.const 1) (Primrec.const 1) (Primrec.const 0))
   (Primrec.const ([]:List Edge))))))
 have h1:Primrec fun q:(ℕ × ℕ) × (ℕ × zD) =>
  z4 q.1.1 q.1.2 q.2.1 (q.2.2.1,q.2.2.2.1,1):=by
  simp only[z4]
  exact Primrec.list_cons.comp (hmk _ _ _ _ _ src (bA 1) (Primrec.const 0) (Primrec.const 1) (Primrec.const 0))
   (Primrec.list_cons.comp (hmk _ _ _ _ _ b (bA 1) (Primrec.const 0) (Primrec.const 1) (Primrec.const 0))
   (Primrec.list_cons.comp (hmk _ _ _ _ _ (bA 1) b (Primrec.const 0) (Primrec.const 1) (Primrec.const 0))
   (Primrec.list_cons.comp (hmk _ _ _ _ _ b dst (Primrec.const 1) (Primrec.const 1) (Primrec.const 0))
   (Primrec.list_cons.comp (hmk _ _ _ _ _ src dst (Primrec.const 1) (Primrec.const 1) (Primrec.const 0))
    (Primrec.const ([]:List Edge))))))
 have h2:Primrec fun q:(ℕ × ℕ) × (ℕ × zD) =>
  z4 q.1.1 q.1.2 q.2.1 (q.2.2.1,q.2.2.2.1,2):=by
  simp only[z4]
  exact Primrec.list_cons.comp (hmk _ _ _ _ _ src (bA 1) (Primrec.const 0) (Primrec.const 1) (Primrec.const 0))
   (Primrec.list_cons.comp (hmk _ _ _ _ _ b (bA 1) (Primrec.const 0) (Primrec.const 1) (Primrec.const 0))
   (Primrec.list_cons.comp (hmk _ _ _ _ _ (bA 1) (bA 2) (Primrec.const 0) (Primrec.const 1) (Primrec.const 0))
   (Primrec.list_cons.comp (hmk _ _ _ _ _ (bA 2) b (Primrec.const 0) (Primrec.const 1) (Primrec.const 0))
   (Primrec.list_cons.comp (hmk _ _ _ _ _ src dst (Primrec.const 1) (Primrec.const 1) (Primrec.const 0))
   (Primrec.list_cons.comp (hmk _ _ _ _ _ b dst (Primrec.const 1) (Primrec.const 1) (Primrec.const 0))
   (Primrec.list_cons.comp (hmk _ _ _ _ _ (bA 1) dst (Primrec.const 1) (Primrec.const 1) (Primrec.const 0))
 (Primrec.const ([]:List Edge))))))))
 have hscan:∀ (s t:(ℕ × ℕ) × (ℕ × zD) → ℕ) (e a c:ℤ),
  Primrec s → Primrec t → Primrec fun q=>za (s q) (t q) e a c:=
  fun _ _ e a c hs ht =>
   Primrec.list_cons.comp (hmk _ _ _ _ _ hs hs (Primrec.const 0) (Primrec.const 1) (Primrec.const 0))
    (Primrec.list_cons.comp (hmk _ _ _ _ _ hs ht (Primrec.const e) (Primrec.const a) (Primrec.const c))
     (Primrec.const ([]:List Edge)))
 have h3:Primrec fun q:(ℕ × ℕ) × (ℕ × zD) =>
  z4 q.1.1 q.1.2 q.2.1 (q.2.2.1,q.2.2.2.1,3):=by
  have he:∀ q:(ℕ × ℕ) × (ℕ × zD),
   z4 q.1.1 q.1.2 q.2.1 (q.2.2.1,q.2.2.2.1,3) =
   [(q.2.2.1,z5 q.1.1 q.2.1,0,1,0),(q.2.2.1,z5 q.1.1 q.2.1+1,0,1,-1),
    (z5 q.1.1 q.2.1,z5 q.1.1 q.2.1,0,1,0),(z5 q.1.1 q.2.1,z5 q.1.1 q.2.1+1,0,1,-1)] ++
   za (z5 q.1.1 q.2.1+1) (z5 q.1.1 q.2.1+2) 1 1 0 ++
   za (z5 q.1.1 q.2.1+2) (z5 q.1.1 q.2.1+3) 1 1 1 ++
   za (z5 q.1.1 q.2.1+3) q.2.2.2.1 2 (-1) 2:=fun _=>rfl
  exact (Primrec.list_append.comp
   (Primrec.list_append.comp
    (Primrec.list_append.comp
     (Primrec.list_cons.comp (hmk _ _ _ _ _ src b (Primrec.const 0) (Primrec.const 1) (Primrec.const 0))
      (Primrec.list_cons.comp (hmk _ _ _ _ _ src (bA 1) (Primrec.const 0) (Primrec.const 1) (Primrec.const (-1)))
       (Primrec.list_cons.comp (hmk _ _ _ _ _ b b (Primrec.const 0) (Primrec.const 1) (Primrec.const 0))
        (Primrec.list_cons.comp (hmk _ _ _ _ _ b (bA 1) (Primrec.const 0) (Primrec.const 1) (Primrec.const (-1))) (Primrec.const [])))))
     (hscan _ _ 1 1 0 (bA 1) (bA 2)))
    (hscan _ _ 1 1 1 (bA 2) (bA 3)))
   (hscan _ _ 2 (-1) 2 (bA 3) dst)).of_eq fun q=>(he q).symm
 have h4:Primrec fun q:(ℕ × ℕ) × (ℕ × zD) =>
  z4 q.1.1 q.1.2 q.2.1 (q.2.2.1,q.2.2.2.1,4):=by
  have he:∀ q:(ℕ × ℕ) × (ℕ × zD),
   z4 q.1.1 q.1.2 q.2.1 (q.2.2.1,q.2.2.2.1,4) =
   [(q.2.2.1,z5 q.1.1 q.2.1,0,1,0),(q.2.2.1,z5 q.1.1 q.2.1+1,0,1,-1),
    (z5 q.1.1 q.2.1,z5 q.1.1 q.2.1,0,1,0),(z5 q.1.1 q.2.1,z5 q.1.1 q.2.1+1,0,1,-1)] ++
   za (z5 q.1.1 q.2.1+1) (z5 q.1.1 q.2.1+2) 1 1 0 ++
   za (z5 q.1.1 q.2.1+2) (z5 q.1.1 q.2.1+3) 1 1 0 ++
   za (z5 q.1.1 q.2.1+3) (z5 q.1.1 q.2.1+4) 1 1 1 ++
   za (z5 q.1.1 q.2.1+4) (z5 q.1.1 q.2.1+5) 2 (-1) 1 ++
   za (z5 q.1.1 q.2.1+5) q.2.2.2.1 1 1 (-1):=fun _=>rfl
  exact (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
   (Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_cons.comp (hmk _ _ _ _ _ src b (Primrec.const 0) (Primrec.const 1) (Primrec.const 0))
     (Primrec.list_cons.comp (hmk _ _ _ _ _ src (bA 1) (Primrec.const 0) (Primrec.const 1) (Primrec.const (-1)))
      (Primrec.list_cons.comp (hmk _ _ _ _ _ b b (Primrec.const 0) (Primrec.const 1) (Primrec.const 0))
       (Primrec.list_cons.comp (hmk _ _ _ _ _ b (bA 1) (Primrec.const 0) (Primrec.const 1) (Primrec.const (-1))) (Primrec.const [])))))
    (hscan _ _ 1 1 0 (bA 1) (bA 2)))
   (hscan _ _ 1 1 0 (bA 2) (bA 3)))
   (hscan _ _ 1 1 1 (bA 3) (bA 4)))
   (hscan _ _ 2 (-1) 1 (bA 4) (bA 5)))
   (hscan _ _ 1 1 (-1) (bA 5) dst)).of_eq fun q=>(he q).symm
 have h5:Primrec fun q:(ℕ × ℕ) × (ℕ × zD) =>
  z4 q.1.1 q.1.2 q.2.1 (q.2.2.1,q.2.2.2.1,5):=by
  have he:∀ q:(ℕ × ℕ) × (ℕ × zD),
   z4 q.1.1 q.1.2 q.2.1 (q.2.2.1,q.2.2.2.1,5) =
   [(q.2.2.1,z5 q.1.1 q.2.1,0,1,0),(q.2.2.1,z5 q.1.1 q.2.1+1,0,1,-1),
    (z5 q.1.1 q.2.1,z5 q.1.1 q.2.1,0,1,0),(z5 q.1.1 q.2.1,z5 q.1.1 q.2.1+1,0,1,-1)] ++
   (za (z5 q.1.1 q.2.1+1) (z5 q.1.1 q.2.1+2) 1 1 0 ++
    za (z5 q.1.1 q.2.1+2) (z5 q.1.1 q.2.1+3) 1 1 0 ++
    za (z5 q.1.1 q.2.1+3) (z5 q.1.1 q.2.1+4) 1 1 0 ++
    za (z5 q.1.1 q.2.1+4) (z5 q.1.1 q.2.1+5) 1 1 0) ++
   (za (z5 q.1.1 q.2.1+5) (z5 q.1.1 q.2.1+6) 1 1 1 ++
    za (z5 q.1.1 q.2.1+6) (z5 q.1.1 q.2.1+7) 2 (-1) 1 ++
    za (z5 q.1.1 q.2.1+7) (z5 q.1.1 q.2.1+8) 1 1 0 ++
    za (z5 q.1.1 q.2.1+8) (z5 q.1.1 q.2.1+9) 1 1 1 ++
    za (z5 q.1.1 q.2.1+9) (z5 q.1.1 q.2.1+10) 1 1 0 ++
    za (z5 q.1.1 q.2.1+10) (z5 q.1.1 q.2.1+11) 0 1 1 ++
    za (z5 q.1.1 q.2.1+11) (z5 q.1.1 q.2.1+12) (-1) 1 (-2) ++
    za (z5 q.1.1 q.2.1+12) (z5 q.1.1 q.2.1+13) 1 1 0 ++
    za (z5 q.1.1 q.2.1+13) q.2.2.2.1 1 1 0):=fun _=>by simp [z4,za]
  have pA:=Primrec.list_cons.comp (hmk _ _ _ _ _ src b (Primrec.const 0) (Primrec.const 1) (Primrec.const 0))
   (Primrec.list_cons.comp (hmk _ _ _ _ _ src (bA 1) (Primrec.const 0) (Primrec.const 1) (Primrec.const (-1)))
    (Primrec.list_cons.comp (hmk _ _ _ _ _ b b (Primrec.const 0) (Primrec.const 1) (Primrec.const 0))
     (Primrec.list_cons.comp (hmk _ _ _ _ _ b (bA 1) (Primrec.const 0) (Primrec.const 1) (Primrec.const (-1))) (Primrec.const []))))
  have pB:=Primrec.list_append.comp (Primrec.list_append.comp
   (Primrec.list_append.comp (hscan _ _ 1 1 0 (bA 1) (bA 2)) (hscan _ _ 1 1 0 (bA 2) (bA 3)))
   (hscan _ _ 1 1 0 (bA 3) (bA 4))) (hscan _ _ 1 1 0 (bA 4) (bA 5))
  have pC:=Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
   (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.list_append.comp
     (hscan _ _ 1 1 1 (bA 5) (bA 6)) (hscan _ _ 2 (-1) 1 (bA 6) (bA 7)))
    (hscan _ _ 1 1 0 (bA 7) (bA 8))) (hscan _ _ 1 1 1 (bA 8) (bA 9)))
    (hscan _ _ 1 1 0 (bA 9) (bA 10))) (hscan _ _ 0 1 1 (bA 10) (bA 11)))
    (hscan _ _ (-1) 1 (-2) (bA 11) (bA 12))) (hscan _ _ 1 1 0 (bA 12) (bA 13)))
    (hscan _ _ 1 1 0 (bA 13) dst)
  exact (Primrec.list_append.comp (Primrec.list_append.comp pA pB) pC).of_eq fun q=>(he q).symm
 have h6:Primrec fun q:(ℕ × ℕ) × (ℕ × zD) =>
  z4 q.1.1 q.1.2 q.2.1 (q.2.2.1,q.2.2.2.1,6):=by
  have he:∀ q:(ℕ × ℕ) × (ℕ × zD),
   z4 q.1.1 q.1.2 q.2.1 (q.2.2.1,q.2.2.2.1,6) =
   [(q.2.2.1,z5 q.1.1 q.2.1,0,1,0),(q.2.2.1,z5 q.1.1 q.2.1+1,0,1,-1),
    (z5 q.1.1 q.2.1,z5 q.1.1 q.2.1,0,1,0),(z5 q.1.1 q.2.1,z5 q.1.1 q.2.1+1,0,1,-1)] ++
   (za (z5 q.1.1 q.2.1+1) (z5 q.1.1 q.2.1+2) 1 1 0 ++
    za (z5 q.1.1 q.2.1+2) (z5 q.1.1 q.2.1+3) 1 1 0 ++
    za (z5 q.1.1 q.2.1+3) (z5 q.1.1 q.2.1+4) 1 1 0 ++
    za (z5 q.1.1 q.2.1+4) (z5 q.1.1 q.2.1+5) 1 1 0) ++
   (za (z5 q.1.1 q.2.1+5) (z5 q.1.1 q.2.1+6) 1 1 1 ++
    za (z5 q.1.1 q.2.1+6) (z5 q.1.1 q.2.1+7) 2 (-1) 1 ++
    za (z5 q.1.1 q.2.1+7) (z5 q.1.1 q.2.1+8) 1 1 1 ++
    za (z5 q.1.1 q.2.1+8) (z5 q.1.1 q.2.1+9) 1 1 0 ++
    za (z5 q.1.1 q.2.1+9) (z5 q.1.1 q.2.1+10) 0 1 1 ++
    za (z5 q.1.1 q.2.1+10) (z5 q.1.1 q.2.1+11) 0 1 1 ++
    za (z5 q.1.1 q.2.1+11) (z5 q.1.1 q.2.1+12) (-1) 1 (-2) ++
    za (z5 q.1.1 q.2.1+12) (z5 q.1.1 q.2.1+13) 1 1 0 ++
    za (z5 q.1.1 q.2.1+13) (z5 q.1.1 q.2.1+14) 1 1 0 ++
    za (z5 q.1.1 q.2.1+14) q.2.2.2.1 1 1 0):=fun _=>by simp [z4,za]
  have pA:=Primrec.list_cons.comp (hmk _ _ _ _ _ src b (Primrec.const 0) (Primrec.const 1) (Primrec.const 0))
   (Primrec.list_cons.comp (hmk _ _ _ _ _ src (bA 1) (Primrec.const 0) (Primrec.const 1) (Primrec.const (-1)))
    (Primrec.list_cons.comp (hmk _ _ _ _ _ b b (Primrec.const 0) (Primrec.const 1) (Primrec.const 0))
     (Primrec.list_cons.comp (hmk _ _ _ _ _ b (bA 1) (Primrec.const 0) (Primrec.const 1) (Primrec.const (-1))) (Primrec.const []))))
  have pB:=Primrec.list_append.comp (Primrec.list_append.comp
   (Primrec.list_append.comp (hscan _ _ 1 1 0 (bA 1) (bA 2)) (hscan _ _ 1 1 0 (bA 2) (bA 3)))
   (hscan _ _ 1 1 0 (bA 3) (bA 4))) (hscan _ _ 1 1 0 (bA 4) (bA 5))
  have pC:=Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
   (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
     (hscan _ _ 1 1 1 (bA 5) (bA 6)) (hscan _ _ 2 (-1) 1 (bA 6) (bA 7)))
    (hscan _ _ 1 1 1 (bA 7) (bA 8))) (hscan _ _ 1 1 0 (bA 8) (bA 9)))
    (hscan _ _ 0 1 1 (bA 9) (bA 10))) (hscan _ _ 0 1 1 (bA 10) (bA 11)))
    (hscan _ _ (-1) 1 (-2) (bA 11) (bA 12))) (hscan _ _ 1 1 0 (bA 12) (bA 13)))
    (hscan _ _ 1 1 0 (bA 13) (bA 14))) (hscan _ _ 1 1 0 (bA 14) dst)
  exact (Primrec.list_append.comp (Primrec.list_append.comp pA pB) pC).of_eq fun q=>(he q).symm
 exact (Primrec.ite (Primrec.eq.comp ki (Primrec.const 0)) h0
  (Primrec.ite (Primrec.eq.comp ki (Primrec.const 1)) h1
  (Primrec.ite (Primrec.eq.comp ki (Primrec.const 2)) h2
  (Primrec.ite (Primrec.eq.comp ki (Primrec.const 3)) h3
  (Primrec.ite (Primrec.eq.comp ki (Primrec.const 4)) h4
  (Primrec.ite (Primrec.eq.comp ki (Primrec.const 5)) h5 h6)))))).of_eq fun ⟨⟨K',p'⟩,⟨i',⟨s',d',k'⟩⟩⟩=>by
  fin_cases k' <;> rfl
lemma primrec_allEdges:Primrec fun q:(ℕ × ℕ) × List zD=>allEdges q.1.1 q.1.2 q.2:=by
 have hget:Primrec fun q:((ℕ × ℕ) × List zD) × ℕ=>q.1.2[q.2]?:=
  Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
 have hmod:Primrec₂ fun (q:((ℕ × ℕ) × List zD) × ℕ) (ins:zD) =>
  z4 q.1.1.1 q.1.1.2 q.2 ins:=
  primrec_moduleEdges.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
   ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
 have hbody:Primrec₂ fun (q:(ℕ × ℕ) × List zD) (i:ℕ) =>
  match q.2[i]? with | some ins=>z4 q.1.1 q.1.2 i ins | none=>[]:=
  (Primrec.option_casesOn hget (Primrec.const ([]:List Edge)) hmod).of_eq fun q=>by
   dsimp only;cases q.1.2[q.2]? <;> rfl
 exact (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd)) hbody).of_eq
  fun _=>rfl
noncomputable def compile1CP_mats (c:Nat.Partrec.Code):List (ℤ × ℤ × ℤ × ℤ):=
 let cm:=rmTo2CM (zg c)
 let prog:=cmTo1CP cm
 let K:=cm.length+1
 let p:=pickPrime (K+16*prog.length)
 startMat p cm.length :: (allEdges K p prog).map (edgeMat p)
lemma computable_compile1CP_mats:Computable compile1CP_mats:=by
 have hstep:Computable fun cm:List zH =>
  let prog:=cmTo1CP cm
  let K:=cm.length+1
  let p:=pickPrime (K+16*prog.length)
  startMat p cm.length :: (allEdges K p prog).map (edgeMat p):=by
  have hprog:Computable cmTo1CP:=primrec_cmTo1CP.to_comp
  have hlen:Computable (List.length:List zH → ℕ):=Primrec.list_length.to_comp
  have hK:Computable fun cm:List zH=>cm.length+1:=Computable.succ.comp hlen
  have hp:Computable fun cm:List zH=>pickPrime (cm.length+1+16*(cmTo1CP cm).length):=
   computable_pickPrime.comp (Primrec.nat_add.to_comp.comp hK
    (Primrec.nat_mul.to_comp.comp (Computable.const 16) (Primrec.list_length.to_comp.comp hprog)))
  have hstart:Computable fun cm:List zH =>
   startMat (pickPrime (cm.length+1+16*(cmTo1CP cm).length)) cm.length:=
   primrec_startMat.to_comp.comp hp hlen
  have hE:Computable fun cm:List zH =>
   allEdges (cm.length+1) (pickPrime (cm.length+1+16*(cmTo1CP cm).length)) (cmTo1CP cm):=
   primrec_allEdges.to_comp.comp ((hK.pair hp).pair hprog)
  have hg:Computable₂ fun (cm:List zH) (e:Edge) =>
   edgeMat (pickPrime (cm.length+1+16*(cmTo1CP cm).length)) e:=
   primrec_edgeMat.to_comp.comp (hp.comp Computable.fst) Computable.snd
  exact Computable.list_cons.comp hstart (z19 hE hg)
 exact (hstep.comp (computable_rmTo2CM.comp primrec_compileCode.to_comp)).of_eq fun _=>rfl
lemma z0R {rm:List z6} {i j:ℕ} (h:i ≤ j) :
 rmBlockOff rm i ≤ rmBlockOff rm j:=by
 simp only[rmBlockOff]
 have htake:rm.take j=rm.take i++(rm.drop i).take (j - i):=by
  conv_lhs=>rw [show j=i+(j - i) by omega]
  exact List.take_add
 rw [htake,List.map_append,List.sum_append]
 exact Nat.le_add_right _ _
lemma z2f {rm:List z6} (hwf:rmWellFormed rm) :
 ∀ ins ∈ rmTo2CM rm,match ins with
  | .inl (_,q)=>q ≤ (rmTo2CM rm).length
  | .inr (_,qz,qp)=>qz ≤ (rmTo2CM rm).length ∧ qp ≤ (rmTo2CM rm).length:=by
 intro ins hmem
 rw [z1Q]
 simp only[rmTo2CM,List.mem_flatMap,List.mem_range] at hmem
 obtain ⟨i,hi,hblock⟩:=hmem
 have hget:rm[i]?=some rm[i]:=by simp [hi]
 rw [hget] at hblock
 have hwf_i:=hwf rm[i] (List.getElem_mem hi)
 have hsucc:rmBlockOff rm i+rmBlockLen rm[i] ≤ rmBlockOff rm rm.length:=by
  rw [← z1G hi];exact z0R (by omega)
 cases hrm:rm[i] with
 | inl rq =>
  simp [hrm,rmInstrTo2CM,cmMulBlock,rmBlockLen] at hblock hwf_i hsucc
  have hq:rmBlockOff rm rq.2 ≤ rmBlockOff rm rm.length:=z0R hwf_i
  rcases hblock with rfl | ⟨j,hj,rfl⟩ | rfl | rfl
  · exact ⟨by omega,by omega⟩
  · split_ifs <;> omega
  · exact ⟨hq,by omega⟩
  · omega
 | inr rqq =>
  simp [hrm,rmInstrTo2CM,cmDivBlock,rmBlockLen] at hblock hwf_i hsucc
  have hP:2 ≤ ithPrime rqq.1:=(z0e rqq.1).two_le
  have hqz:rmBlockOff rm rqq.2.1 ≤ rmBlockOff rm rm.length:=z0R hwf_i.1
  have hqp:rmBlockOff rm rqq.2.2 ≤ rmBlockOff rm rm.length:=z0R hwf_i.2
  rcases hblock with ⟨j,hj,hins⟩ | hins | hins | hins | ⟨j,hj,hins⟩ | hins | ⟨j,hj,hins⟩
  · rw [← hins];dsimp only;split_ifs <;> omega
  · rw [hins];dsimp only;omega
  · rw [hins];exact ⟨hqp,by omega⟩
  · rw [hins];dsimp only;omega
  · rw [← hins];dsimp only;omega
  · rw [hins];exact ⟨hqz,by omega⟩
  · rw [← hins];dsimp only;split_ifs <;> omega
lemma z2H {rm:List z6} (hwf:rmWellFormed rm) :
 ∀ ins ∈ cmTo1CP (rmTo2CM rm),ins.1 < (rmTo2CM rm).length+1 ∧ ins.2.1 < (rmTo2CM rm).length+1:=by
 intro ins hmem
 simp only[cmTo1CP,List.mem_cons,List.mem_flatMap,List.mem_range] at hmem
 rcases hmem with rfl | ⟨q,hq,hsub⟩
 · exact ⟨by dsimp;omega,by dsimp;omega⟩
 · have hget:(rmTo2CM rm)[q]?=some (rmTo2CM rm)[q]:=by simp [hq]
   rw [hget] at hsub
   have hb:=z2f hwf _ (List.getElem_mem hq)
   cases hcm:(rmTo2CM rm)[q] with
   | inl cp =>
    rw [hcm] at hb
    rcases cp with ⟨⟨c,hc⟩,r⟩;have:c=0 ∨ c=1:=by omega
    rcases this with rfl | rfl <;> (simp [hcm] at hsub;subst hsub;exact ⟨by dsimp;omega,by dsimp;omega⟩)
   | inr cp =>
    rw [hcm] at hb
    rcases cp with ⟨⟨c,hc⟩,qz,qp⟩;have:c=0 ∨ c=1:=by omega
    rcases this with rfl | rfl <;> (simp [hcm] at hsub;rcases hsub with rfl | rfl <;> exact ⟨by dsimp;omega,by dsimp;omega⟩)
theorem compile1CP_mats_mortal_iff (c:Nat.Partrec.Code) :
 Mortal (compile1CP_mats c) ↔ (c.eval 0).Dom:=by
 set rm:=zg c
 set cm:=rmTo2CM rm
 set prog:=cmTo1CP cm
 set K:=cm.length+1
 set p:=pickPrime (K+16*prog.length)
 obtain ⟨hp7,hpN,hpp⟩:=z2J (K+16*prog.length)
 have:Fact p.Prime:=⟨hpp⟩
 have h1:Mortal (compile1CP_mats c) ↔ CPReach prog (cm.length,0) (0,1):=
  z1w (p:=p) (K:=K) (qh:=cm.length) (prog:=prog)
   (z2H (zt c)) (by omega) hp7 hpN
 have h2:CPReach prog (cm.length,0) (0,1) ↔
  ∃ c0 c1:ℕ,z0p cm (0,1,0) (cm.length,c0,c1):=
  z37 cm
 have h3:(∃ g:ℕ → ℕ,ze rm (0,fun _=>0) (rm.length,g)) ↔
  ∃ c0 c1:ℕ,z0p cm (0,1,0) (cm.length,c0,c1):=
  z2t rm (zt c)
 have h4:(∃ g:ℕ → ℕ,ze rm (0,fun _=>0) (rm.length,g)) ↔ (c.eval 0).Dom:=by
  obtain ⟨hfwd,hbwd⟩:=z1y c
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨y,hy,_⟩:=hbwd 0 (fun _=>0) g rfl (fun _ _=>rfl) hg
    exact Part.dom_iff_mem.mpr ⟨y,hy⟩
  · intro hdom
    obtain ⟨y,hy⟩:=Part.dom_iff_mem.mp hdom
    exact ⟨update (fun _=>0) 1 y,hfwd 0 y (fun _=>0) rfl (fun _ _=>rfl) hy⟩
 exact h1.trans (h2.trans (h3.symm.trans h4))
end FinalDisproof
end Mort2x2

/-- Disproof of the 2 x 2 integer matrix mortality decidability conjecture
(`wpc-mortality-2x2`), via a computable reduction from the halting problem for
`Nat.Partrec.Code` at input `0` through register machines, two-counter machines,
reversed one-counter arithmetic programs, and `p`-adic `SL`/`GL` Mobius gadgets.
Pure-math method follows arXiv:2611.06562v1 and hexagon:2612.08015. -/
theorem OMA.disproof:¬ (type_of% @OMA.S_wpc_mortality_2x2.main):=by
 intro h
 change ComputablePred Mort2x2.Mortal at h
 obtain ⟨hdec,hcomp⟩:=h
 have hhalt:ComputablePred fun c:Nat.Partrec.Code=>(c.eval 0).Dom:=by
  refine ⟨fun c=>decidable_of_iff _ (Mort2x2.compile1CP_mats_mortal_iff c),?_⟩
  exact (hcomp.comp Mort2x2.computable_compile1CP_mats).of_eq fun c=>by
   simp [Mort2x2.compile1CP_mats_mortal_iff c]
 exact ComputablePred.halting_problem 0 hhalt
