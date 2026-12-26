import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

open Filter MeasureTheory Real Set Function
open scoped Topology Interval ContDiff


open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane Real Filter Finset MeasureTheory Set
open scoped Classical MatrixGroups BigOperators ComplexConjugate InnerProductSpace Interval ContDiff Pointwise

namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1


private theorem cross_literal_taylor_continuous (t : ℝ) :
    Continuous (fun x : ℝ => smoothTransition (2048*x-1)*smoothTransition (2-x/24)*max (x-t) 0^5/120) := by
  have hs : Continuous (smoothTransition : ℝ → ℝ) :=
    (show ContDiff ℝ 1 (smoothTransition : ℝ → ℝ) from smoothTransition.contDiff).continuous
  have h₁ : Continuous (fun x : ℝ => 2048*x-1) :=
    (continuous_const.mul continuous_id).sub continuous_const
  have h₂ : Continuous (fun x : ℝ => 2-x/24) :=
    continuous_const.sub (continuous_id.div_const _)
  have h₃ : Continuous (fun x : ℝ => max (x-t) 0) :=
    (continuous_id.sub continuous_const).max continuous_const
  exact (((hs.comp h₁).mul (hs.comp h₂)).mul (h₃.pow 5)).div_const _

private theorem cross_literal_taylor_zero (t x : ℝ) (hx : x ∉ Set.Icc (1/4096:ℝ) 64) :
    smoothTransition (2048*x-1)*smoothTransition (2-x/24)*max (x-t) 0^5/120=0 := by
  by_cases h : x<1/4096
  · simp only [smoothTransition.zero_of_nonpos (by linarith only [h] : 2048*x-1≤0),zero_mul,zero_div]
  · have h' : 64<x := lt_of_not_ge (fun hle => hx ⟨le_of_not_gt h,hle⟩)
    simp only [smoothTransition.zero_of_nonpos (by linarith only [h'] : 2-x/24≤0),mul_zero,zero_mul,zero_div]

private theorem cross_interval_positive_abs {P : ℝ} (hP : 0<P) {A : ℤ} {I : ℕ}
    (hA : P≤(A:ℝ)) (hI : ∀i∈Finset.range I,(A:ℝ)+i≤2*P) :
    ∀i∈Finset.range I,((A+(i:ℤ)).natAbs:ℝ)∈Set.Icc P (2*P) := by
  intro i hi
  have h : P≤((A+(i:ℤ)):ℝ) := by
    simpa only [Int.cast_add,Int.cast_natCast] using
      hA.trans (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) i))
  have h₀ : 0≤A+(i:ℤ) := by exact_mod_cast (hP.trans_le h).le
  have hn : ((A+(i:ℤ)).natAbs:ℝ)=((A+(i:ℤ)):ℝ) := by
    simpa only [Int.cast_add,Int.cast_natCast] using
      congrArg (Int.cast (R:=ℝ)) (Int.natAbs_of_nonneg h₀)
  exact ⟨h.trans_eq hn.symm,hn.trans_le (by simpa only [Int.cast_add,Int.cast_natCast] using hI i hi)⟩

private theorem cross_literal_height_support {P N Y t : ℝ}
    (hP : 1≤P) (hN : 1≤N) (hY : 0<Y) (ht : 1≤t) (ht' : t≤2*(P+N))
    (φ : ℝ→ℝ) (hφ : ∀ x∉Set.Icc (1/4096:ℝ) 64,φ x=0)
    (y : ℝ) (hy : y∉Set.Icc ((1/4096:ℝ)/(2*(P+N)*Y)) (64/Y)) :
    φ (Y*(t*y))/sqrt Y=0 := by
  suffices hh : φ (Y*(t*y))=0 by rw [hh,zero_div]
  have hT : 0<t := zero_lt_one.trans_le ht
  have hPN : 0<2*(P+N) := by linarith only [hP,hN]
  apply hφ
  rintro ⟨hl,hh⟩
  have hy₀ : 0≤y := by
    have h : 0<(Y*t)*y := (by norm_num : (0:ℝ)<1/4096).trans_le
      (by simpa only [mul_assoc] using hl)
    by_contra! hn
    exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hY.le hT.le) hn.le)
  apply hy
  constructor
  · apply (div_le_iff₀ (mul_pos hPN hY)).2
    refine hl.trans ?_
    calc
      Y*(t*y) = t*(Y*y) := by ring
      _ ≤ (2*(P+N))*(Y*y) := mul_le_mul_of_nonneg_right ht' (mul_nonneg hY.le hy₀)
      _ = _ := by ring
  · apply (le_div_iff₀ hY).2
    calc
      y*Y = 1*(Y*y) := by ring
      _ ≤ t*(Y*y) := mul_le_mul_of_nonneg_right ht (mul_nonneg hY.le hy₀)
      _ = Y*(t*y) := by ring
      _ ≤ _ := hh

def H1 : Prop :=
  let A:=MulAction.toPermHom (SL(2,ℤ)) ℍ
 let G (q:ℕ):=(CongruenceSubgroup.Gamma0 q).map A.rangeRestrict
 let μ (q:ℕ):=volume.restrict (⋃ i:A.range⧸G q,i.out⁻¹ • fdo)
 let U (q:ℕ):Subgroup (G q):=Subgroup.closure {g|(g:A.range)=A.rangeRestrict ModularGroup.T}
 let F (q:ℕ)(n:ℤ)(f:ℝ→ℝ)(z:ℍ):ℂ:=∑' i:G q⧸U q,let w:ℍ:=i.out⁻¹ • z;
 (f (n.natAbs*w.im):ℂ)*Complex.exp (2*π*Complex.I*n*w.re)/(sqrt (n.natAbs:ℝ):ℂ)
 let Z (u s:ℕ)(j n:ℤ)(f g:ℝ→ℝ):ℂ:=∫ z,
 let x:ℂ:=z;let w:=ofComplex ((u*x-(u.gcdB s:ℂ))/(((u*s:ℕ):ℂ)*x+u*(u.gcdA s:ℂ)));
 F (u*s) (-n) f z*conj (F (u*s) (-j) g w) ∂μ (u*s)

 let O (u s K:ℕ)(j n:ℤ)(f g:ℝ→ℝ):ℂ:=
 ∑ b∈((Finset.Icc 1 K).filter (fun c=>s∣c∧u.Coprime c)).attach,
 let c:=b.val;let hb:=Finset.mem_filter.mp b.property
 letI:NeZero c:=⟨(zero_lt_one.trans_le (Finset.mem_Icc.mp hb.1).1).ne'⟩
 let k:=∑ a:ZMod c,if IsUnit a then
 ZMod.stdAddChar ((((j:ZMod c)*(↑((ZMod.unitOfCoprime u hb.2.2)⁻¹):ZMod c))*a)+
 (n:ZMod c)*a⁻¹) else 0
 let C:=↑c*sqrt u;let N:ℝ:=n.natAbs;let M:ℝ:=j.natAbs
 C⁻¹ • (k*∫ x in Set.Ioi (0:ℝ),∫ ξ:ℝ,
 let R:=ξ^2+(C*x/N)^2
 (N/(x^2*sqrt (N*M))) • (((f x*g (M*x/N/R):ℝ):ℂ)*
 Complex.exp ((2*π*(ξ/C*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/R)):ℝ)*Complex.I)))

 ∀ (u s K:ℕ)(j n:ℤ)(f g:ℝ→ℝ)(lo hi:ℝ),1<u→0<s→u.Coprime s→j≠0→n≠0→
 Continuous f→ Continuous g→0<lo→lo≤hi→⌊sqrt (hi/lo)/lo⌋₊≤K→
 (∀y∉Set.Icc lo hi,f (n.natAbs*y)=0)→(∀y∉Set.Icc lo hi,g (j.natAbs*y)=0)→
 O u s K j n f g=Z u s j n f g

def H2 : Prop :=
  let A:=MulAction.toPermHom (SL(2,ℤ)) ℍ
 let G (q:ℕ):=(CongruenceSubgroup.Gamma0 q).map A.rangeRestrict
 let μ (q:ℕ):=volume.restrict (⋃ i:A.range⧸G q,i.out⁻¹ • fdo)
 let U (q:ℕ):Subgroup (G q):=Subgroup.closure {g|(g:A.range)=A.rangeRestrict ModularGroup.T}
 let F (q:ℕ)(n:ℤ)(f:ℝ→ℝ)(z:ℍ):ℂ:=∑' i:G q⧸U q,let w:ℍ:=i.out⁻¹ • z;
 (f (n.natAbs*w.im):ℂ)*Complex.exp (2*π*Complex.I*n*w.re)/(sqrt (n.natAbs:ℝ):ℂ)
 let O (u s K:ℕ)(j n:ℤ)(f g:ℝ→ℝ):ℂ:=
 ∑ b∈((Finset.Icc 1 K).filter (fun c=>s∣c∧u.Coprime c)).attach,
 let c:=b.val;let hb:=Finset.mem_filter.mp b.property
 letI:NeZero c:=⟨(zero_lt_one.trans_le (Finset.mem_Icc.mp hb.1).1).ne'⟩
 let k:=∑ a:ZMod c,if IsUnit a then
 ZMod.stdAddChar ((((j:ZMod c)*(↑((ZMod.unitOfCoprime u hb.2.2)⁻¹):ZMod c))*a)+
 (n:ZMod c)*a⁻¹) else 0
 let C:=↑c*sqrt u;let N:ℝ:=n.natAbs;let M:ℝ:=j.natAbs
 C⁻¹ • (k*∫ x in Set.Ioi (0:ℝ),∫ ξ:ℝ,
 let R:=ξ^2+(C*x/N)^2
 (N/(x^2*sqrt (N*M))) • (((f x*g (M*x/N/R):ℝ):ℂ)*
 Complex.exp ((2*π*(ξ/C*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/R)):ℝ)*Complex.I)))
 let ρ (x:ℝ):=x*smoothTransition (x-2)*smoothTransition (3-x)/
 (∫ t in (0:ℝ)..1,smoothTransition t*smoothTransition (1-t))
 let M (P Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ):ℝ:=
 let d:ℂ:=∫ x in Set.Ioi (0:ℝ),(ρ x^2/x^2:ℝ)
 let r (x:ℝ):=ρ (Y*x)/sqrt Y
 ∑ q∈Q,‖I*d+∑i∈Finset.range I,∑j∈Finset.range I,O 1 q ⌊8192*sqrt 524288*(P*Y)⌋₊ (A+i) (A+j) r r‖
 let M₀ (Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ):ℝ:=∑ q∈Q,∫ z,
 ‖∑ i∈Finset.range I,F q (-(A+i)) (fun x=>ρ (Y*x)/sqrt Y) z‖^2 ∂μ q
 ∀ (P Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ),0<P→0<Y→(∀q∈Q,0<q)→
 (∀i∈Finset.range I,((A+(i:ℤ)).natAbs:ℝ)∈Set.Icc P (2*P))→M P Y Q A I=M₀ Y Q A I


def H3 : Prop :=
  let A:=MulAction.toPermHom (SL(2,ℤ)) ℍ
 let G (q:ℕ):=(CongruenceSubgroup.Gamma0 q).map A.rangeRestrict
 let μ (q:ℕ):=volume.restrict (⋃ i:A.range⧸G q,i.out⁻¹•fdo)
 let U (q:ℕ):Subgroup (G q):=Subgroup.closure {g|(g:A.range)=A.rangeRestrict ModularGroup.T}
 let F (q:ℕ)(n:ℤ)(f:ℝ → ℝ)(z:ℍ):ℂ:=∑' i:G q⧸U q,let w:ℍ:=i.out⁻¹•z;
 (f (n.natAbs*w.im):ℂ)*Complex.exp (2*π*Complex.I*n*w.re)/(sqrt (n.natAbs:ℝ):ℂ)
 let Z (u s:ℕ)(j n:ℤ)(f g:ℝ → ℝ):ℂ:=∫ z,
 let x:ℂ:=z;let w:=ofComplex ((u*x-(u.gcdB s:ℂ))/(((u*s:ℕ):ℂ)*x+u*(u.gcdA s:ℂ)));
 F (u*s) (-n) f z*conj (F (u*s) (-j) g w) ∂μ (u*s)
 let ρ (x:ℝ):=x*smoothTransition (x-2)*smoothTransition (3-x)/(∫ t in (0:ℝ)..1,smoothTransition t*smoothTransition (1-t))
 let M (Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ):ℝ:=∑ q∈Q,∫ z,
 ‖∑ i∈Finset.range I,F q (-(A+i)) (fun x=>ρ (Y*x)/sqrt Y) z‖^2 ∂μ q
 let f (Y t x:ℝ):=smoothTransition (2048*(Y*x)-1)*smoothTransition (2-(Y*x)/24)*max (Y*x-t) 0^5/120/sqrt Y
 ∀e>(0:ℝ),∃ n:ℕ,∀ D≥(0:ℝ),∃ C≥(0:ℝ),∀ (P N L m Y:ℝ)(Q:Finset (ℕ×ℕ))(A B:ℤ)(I J:ℕ),
 1≤P → P≤L → 1≤N → N≤L → P≤(A:ℝ) → (I:ℝ)≤2*P→
 (∀i∈Finset.range I,(A:ℝ)+i≤2*P) → (∀j∈Finset.range J,((B+(j:ℤ)).natAbs:ℝ)∈Set.Icc N (2*N))→
 (∀q∈Q,1<q.1∧q.1.Coprime q.2∧↑(q.1*q.2)∈Set.Icc L (2*L)∧((q.1*q.2).divisors.card:ℝ) ≤ m) → 1 ≤ Y→
 let Y₁:=P*(L/P)^(2-(n+1:ℝ)⁻¹)
 (∀i∈Finset.range I,M Y₁ (Q.image (fun q=>q.1*q.2)) A (i+1) ≤ D*(L*P)*(L*P)^(e/2))→
 ∀ (d:Q → ℕ → ℂ)(t s:ℝ),t∈Set.Icc 0 64 → s∈Set.Icc 0 64→
 (∑ q∈Q.attach,‖∑ i∈Finset.range I,∑ j∈Finset.range J,d q j*Z q.1.1 q.1.2 (A+i) (B+j) (f Y t) (f Y s)‖)≤
 C*(1+log Y)^2*(sqrt ((Q.card:ℝ)*P)+sqrt (m*(L*P)*(L*P)^e*(1+sqrt (N*max 1 (Y^2*P/L^2)/L))*(1+sqrt (N/L))))*
 sqrt (∑ q∈Q.attach,∑ j∈Finset.range J,‖d q j‖^2)

theorem main : H1→H2→H3→OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro hOrb hMassEq hRaw
  unfold OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1
  intro O boxes p m f ρ Mass ε hε
  obtain ⟨n,hn⟩ := hRaw ε hε
  refine ⟨n,?_⟩
  intro D hD hMass
  obtain ⟨C,hC,hBound⟩ := hn D hD
  refine ⟨C,hC,?_⟩
  intro P N L μ Y Q A B I J hBox hY d t s ht hs lo
  obtain ⟨hP,hPL,hN,hNL,hPA,hIP,hI,hJ,hQ⟩ := hBox
  have hP₀ : 0<P := zero_lt_one.trans_le hP
  have hL₀ : 0<L := hP₀.trans_le hPL
  have hN₀ : 0<N := zero_lt_one.trans_le hN
  have hY₀ : 0<Y := zero_lt_one.trans_le hY
  let Q₀ := Q.image (fun q=>q.1*q.2)
  have hLevel (q : ℕ×ℕ) (hq : q∈Q) : 1<q.1∧q.1.Coprime q.2∧
      ((q.1*q.2:ℕ):ℝ)∈Set.Icc L (2*L)∧((q.1*q.2).divisors.card:ℝ)≤μ := hQ ⟨q,hq⟩
  have hPos₂ (q : ℕ×ℕ) (hq : q∈Q) : 0<q.2 := by
    have hqr : 0<(q.1*q.2:ℕ) := Nat.cast_pos.mp (hL₀.trans_le (hLevel q hq).2.2.1.1)
    exact Nat.pos_of_ne_zero (fun hz => hqr.ne' (by simp only [hz,mul_zero]))
  have hL₀Q (q : ℕ) (hq : q∈Q₀) : 2≤q∧(q:ℝ)∈Set.Icc L (2*L) := by
    obtain ⟨r,hr,rfl⟩ := mem_image.1 hq
    refine ⟨?_,(hLevel r hr).2.2.1⟩
    have h₂ : 2≤r.1 := (hLevel r hr).1
    have h₁ : 1≤r.2 := hPos₂ r hr
    simpa only [mul_one] using Nat.mul_le_mul h₂ h₁
  have hIA := cross_interval_positive_abs hP₀ hPA hI
  let Y₁ := P*(L/P)^(2-(n+1:ℝ)⁻¹)
  have hY₁ : 0<Y₁ := mul_pos hP₀ (rpow_pos_of_pos (div_pos hL₀ hP₀) _)
  have hMass' (i : ℕ) (hi : i∈Finset.range I) :
      (∑ q∈Q₀,∫ z,
        ‖∑ k∈Finset.range (i+1),
          (let g:=MulAction.toPermHom (SL(2,ℤ)) ℍ
           let G:=(CongruenceSubgroup.Gamma0 q).map g.rangeRestrict
           let U:Subgroup G:=Subgroup.closure {a|(a:g.range)=g.rangeRestrict ModularGroup.T}
           let n:=-(A+(k:ℤ))
           ∑' j:G⧸U,let w:ℍ:=j.out⁻¹•z;
           ((ρ (Y₁*(n.natAbs*w.im))/sqrt Y₁:ℝ):ℂ)*Complex.exp (2*π*Complex.I*n*w.re)/(sqrt (n.natAbs:ℝ):ℂ))‖^2
        ∂(let g:=MulAction.toPermHom (SL(2,ℤ)) ℍ
          let G:=(CongruenceSubgroup.Gamma0 q).map g.rangeRestrict
          volume.restrict (⋃ i:g.range⧸G,i.out⁻¹•fdo)))≤D*(L*P)*(L*P)^(ε/2) := by
    have hiI : i+1≤I := mem_range.mp hi
    have hCo : ((i+1:ℕ):ℝ)≤2*P := (Nat.cast_le.mpr hiI).trans hIP
    have hMem (k : ℕ) (hk : k∈Finset.range (i+1)) : k∈Finset.range I :=
      mem_range.mpr ((mem_range.mp hk).trans_le hiI)
    have hMassB := hMass P L Q₀ A (i+1) hP hPL hL₀Q hPA hCo (fun k hk=>hI k (hMem k hk))
    have hEq := hMassEq P Y₁ Q₀ A (i+1) hP₀ hY₁
      (fun q hq=>by have hh := (hL₀Q q hq).1; omega)
      (fun k hk=>hIA k (hMem k hk))
    exact (le_of_eq hEq.symm).trans hMassB
  have hB := hBound P N L μ Y Q A B I J hP hPL hN hNL hPA hIP hI hJ hLevel hY hMass' d t s ht hs
  have hfs := cross_literal_taylor_zero t
  have hgs := cross_literal_taylor_zero s
  have hCf : Continuous (f Y t) :=
    ((cross_literal_taylor_continuous t).comp (continuous_const.mul continuous_id)).div_const _
  have hCg : Continuous (f Y s) :=
    ((cross_literal_taylor_continuous s).comp (continuous_const.mul continuous_id)).div_const _
  have hLo : 0<lo := by dsimp only [lo]; positivity
  have hHi : lo≤64/Y := by
    have hPN : 0<2*(P+N) := by positivity
    have hh : (1/4096:ℝ)/(2*(P+N))≤64 :=
      (div_le_iff₀ hPN).2 (by nlinarith only [hP,hN])
    calc
      lo = ((1/4096:ℝ)/(2*(P+N)))/Y := by dsimp only [lo]; simp only [div_div, mul_assoc]
      _ ≤ 64/Y := div_le_div_of_nonneg_right hh hY₀.le
  refine (le_of_eq ?_).trans (hB.trans_eq ?_)
  swap
  · dsimp only [p,m]
    ring
  apply sum_congr rfl
  intro q _
  congr 1
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  have hA₂ := hIA i hi
  have hB₂ := hJ j hj
  have hni : A+(i:ℤ)≠0 := Int.natAbs_pos.1 (Nat.cast_pos.1 (hP₀.trans_le hA₂.1))
  have hnj : B+(j:ℤ)≠0 := Int.natAbs_pos.1 (Nat.cast_pos.1 (hN₀.trans_le hB₂.1))
  have ha (y : ℝ) (hy : y∉Set.Icc lo (64/Y)) : f Y s ((A+(i:ℤ)).natAbs*y)=0 := by
    refine cross_literal_height_support hP hN hY₀ (hP.trans hA₂.1) ?_ _ hgs y hy
    exact hA₂.2.trans (by linarith only [hN])
  have hb (y : ℝ) (hy : y∉Set.Icc lo (64/Y)) : f Y t ((B+(j:ℤ)).natAbs*y)=0 := by
    refine cross_literal_height_support hP hN hY₀ (hN.trans hB₂.1) ?_ _ hfs y hy
    exact hB₂.2.trans (by linarith only [hP])
  have hq := hLevel q.val q.property
  exact congrArg (d q j*·) (hOrb q.val.1 q.val.2 ⌊sqrt ((64/Y)/lo)/lo⌋₊
    (A+i) (B+j) (f Y t) (f Y s) lo (64/Y) hq.1 (hPos₂ q.val q.property) hq.2.1 hni hnj
       hCf hCg hLo hHi le_rfl hb ha)

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
