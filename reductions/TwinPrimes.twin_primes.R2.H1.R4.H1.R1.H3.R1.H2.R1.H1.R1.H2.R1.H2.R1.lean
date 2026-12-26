import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Separate the explicit cross-cusp analytic bound from two exact Gram identities. -/
open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open Function MeasureTheory
open scoped MatrixGroups Pointwise Topology InnerProductSpace ComplexConjugate ContDiff
open scoped Interval
open Filter Finset Real
open scoped Topology Classical BigOperators FourierTransform ContDiff ArithmeticFunction.zeta
open scoped SchwartzMap
open MeasureTheory
open scoped Interval
open scoped NNReal ENNReal
open CongruenceSubgroup
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1


private theorem taylor_height_zero {P N Y : ℝ}
    (hP : 1≤P) (hN : 1≤N) (hY : 0<Y) {r : ℝ} (hr : 1≤r) (hr' : r≤2*(P+N))
    (θ y : ℝ) (hy : y∉Set.Icc ((1/4096:ℝ)/(2*(P+N)*Y)) (64/Y)) :
    smoothTransition (2048*(Y*(r*y))-1)*smoothTransition (2-(Y*(r*y))/24)*
      max (Y*(r*y)-θ) 0^5/120/sqrt Y = 0 := by
  have hr₀ := zero_lt_one.trans_le hr
  have hPN : 0<2*(P+N) := by linarith only [hP,hN]
  have hz : Y*(r*y)∉Set.Icc (1/4096:ℝ) 64 := by
    rintro ⟨hl,hh⟩
    have hy₀ : 0≤y := by
      have hp : 0<(Y*r)*y := (by norm_num : (0:ℝ)<1/4096).trans_le (by simpa only [mul_assoc] using hl)
      by_contra! hn₀
      exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hY.le hr₀.le) hn₀.le)
    apply hy
    exact ⟨(div_le_iff₀ (mul_pos hPN hY)).2 (calc
      (1/4096:ℝ) ≤ Y*(r*y) := hl
      _ = r*(Y*y) := by ring
      _ ≤ (2*(P+N))*(Y*y) := mul_le_mul_of_nonneg_right hr' (mul_nonneg hY.le hy₀)
      _ = _ := by ring),
      (le_div_iff₀ hY).2 (calc
      y*Y = 1*(Y*y) := by ring
      _ ≤ r*(Y*y) := mul_le_mul_of_nonneg_right hr (mul_nonneg hY.le hy₀)
      _ = Y*(r*y) := by ring
      _ ≤ 64 := hh)⟩
  by_cases h₀ : Y*(r*y)<1/4096
  · simp only [smoothTransition.zero_of_nonpos (by linarith only [h₀] : 2048*(Y*(r*y))-1≤0),
      zero_mul,zero_div]
  · have h₁ : 64<Y*(r*y) := lt_of_not_ge fun hh => hz ⟨le_of_not_gt h₀,hh⟩
    simp only [smoothTransition.zero_of_nonpos (by linarith only [h₁] : 2-(Y*(r*y))/24≤0),
      mul_zero,zero_mul,zero_div]

private theorem taylor_continuous (Y t : ℝ) :
    Continuous (fun x : ℝ=>smoothTransition (2048*(Y*x)-1)*smoothTransition (2-(Y*x)/24)*
      max (Y*x-t) 0^5/120/sqrt Y) := by
  have hs : ContDiff ℝ 1 (smoothTransition : ℝ→ℝ) := smoothTransition.contDiff
  have h₀ := hs.continuous
  exact ((((h₀.comp (by fun_prop : Continuous fun x : ℝ => 2048*(Y*x)-1)).mul
    (h₀.comp (by fun_prop : Continuous fun x : ℝ => 2-(Y*x)/24))).mul
     (((continuous_const.mul continuous_id).sub continuous_const).max continuous_const |>.pow 5)).div_const _).div_const _

private theorem initial_abs_bounds {P : ℝ} {A : ℤ} {I : ℕ}
    (hP : 0<P) (hA : P≤(A:ℝ)) (hAu : ∀i∈range I,(A:ℝ)+i≤2*P) :
    ∀ i∈range I,((A+(i:ℤ)).natAbs:ℝ)∈Set.Icc P (2*P) := by
  intro i hi
  have hs : P ≤ (A:ℝ)+(i:ℝ) := hA.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have h₀ : 0≤A+(i:ℤ) := by exact_mod_cast ((show (0:ℝ)≤P from hP.le).trans hs)
  have hn : ((A+(i:ℤ)).natAbs:ℝ) = (A:ℝ)+(i:ℝ) := by
    simpa only [Int.cast_natCast, Int.cast_add] using
      congrArg (fun z : ℤ => (z:ℝ)) (Int.natAbs_of_nonneg h₀)
  exact ⟨hs.trans_eq hn.symm,hn.trans_le (hAu i hi)⟩

def H1 : Prop :=
  let O (u s K:ℕ)(j n:ℤ)(f g:ℝ→ℝ):ℂ:=
 ∑ b∈((Icc 1 K).filter (fun c=>s∣c∧u.Coprime c)).attach,
 let c:=b.val;let hb:=mem_filter.mp b.property
 letI:NeZero c:=⟨(zero_lt_one.trans_le (mem_Icc.mp hb.1).1).ne'⟩
 let k:=∑ a:ZMod c,if IsUnit a then
 ZMod.stdAddChar ((j:ZMod c)*↑((ZMod.unitOfCoprime u hb.2.2)⁻¹)*a+(n:ZMod c)*a⁻¹) else 0
 let C:=↑c*sqrt u;let N:ℝ:=n.natAbs;let M:ℝ:=j.natAbs
 C⁻¹ • (k*∫ x in Set.Ioi (0:ℝ),∫ ξ:ℝ,
 let R:=ξ^2+(C*x/N)^2
 (N/(x^2*sqrt (N*M))) • (((f x*g (M*x/N/R):ℝ):ℂ)*
 Complex.exp ((2*π*(ξ/C*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/R)):ℝ)*Complex.I)))
 let boxes (P N L μ:ℝ)(Q:Finset (ℕ×ℕ))(A B:ℤ)(I J:ℕ):=
 1≤P∧P≤L∧1≤N∧N≤L∧P≤(A:ℝ)∧(I:ℝ)≤2*P∧
 (∀i∈range I,(A:ℝ)+i≤2*P)∧
 (∀j∈range J,((B+(j:ℤ)).natAbs:ℝ)∈Set.Icc N (2*N))∧
 (∀ q:Q,let (u,s):=q.val
 1<u∧u.Coprime s∧↑(u*s)∈Set.Icc L (2*L)∧((u*s).divisors.card:ℝ)≤μ)
 let p (e P N L μ Y r A:ℝ):ℝ:=
 (1+log Y)^2*(sqrt (r*P)+sqrt (μ*(L*P)*(L*P)^e*(1+sqrt (N*max 1 (Y^2*P/L^2)/L))*(1+sqrt (N/L))))*sqrt A
 let m (Q:Finset (ℕ×ℕ))(J:ℕ)(d:Q→ℕ→ℂ):ℝ:=∑ q∈Q.attach,∑ j∈range J,‖d q j‖^2
 let f (Y t x:ℝ):=smoothTransition (2048*(Y*x)-1)*smoothTransition (2-(Y*x)/24)*max (Y*x-t) 0^5/120/sqrt Y
 let ρ (x:ℝ):=x*smoothTransition (x-2)*smoothTransition (3-x)/
 (∫ t in (0:ℝ)..1,smoothTransition t*smoothTransition (1-t))
 let M (P Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ):ℝ:=
 let d:ℂ:=∫ x in Set.Ioi (0:ℝ),(ρ x^2/x^2:ℝ)
 let r (x:ℝ):=ρ (Y*x)/sqrt Y
 ∑ q∈Q,‖I*d+∑i∈range I,∑j∈range I,O 1 q ⌊8192*sqrt 524288*(P*Y)⌋₊ (A+i) (A+j) r r‖
 ∀ e>(0:ℝ),∃ n:ℕ,∀ D≥(0:ℝ),
 (∀ (P L:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ),
 1≤P→P≤L→(∀q∈Q,2≤q∧(q:ℝ)∈Set.Icc L (2*L))→
 P≤(A:ℝ)→(I:ℝ)≤2*P→(∀i∈range I,(A:ℝ)+i≤2*P)→
 M P (P*(L/P)^(2-(n+1:ℝ)⁻¹)) Q A I≤D*(L*P)*(L*P)^(e/2))→
 ∃ V≥(0:ℝ),∀ (P N L μ Y:ℝ)(Q:Finset (ℕ×ℕ))(A B:ℤ)(I J:ℕ),
 boxes P N L μ Q A B I J→1≤Y→∀ (d:Q→ℕ→ℂ)(t s:ℝ),
 t∈Set.Icc 0 64→s∈Set.Icc 0 64→
 let lo:=(1/4096:ℝ)/(2*(P+N)*Y)
 (∑ q∈Q.attach,‖∑ i∈range I,∑ j∈range J,d q j*O q.1.1 q.1.2 ⌊sqrt ((64/Y)/lo)/lo⌋₊ (A+i) (B+j) (f Y t) (f Y s)‖)≤
 V*p e P N L μ Y Q.card (m Q J d)

def H2 : Prop :=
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
 ∑ b∈((Icc 1 K).filter (fun c=>s∣c∧u.Coprime c)).attach,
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

def H3 : Prop :=
  let A:=MulAction.toPermHom (SL(2,ℤ)) ℍ
 let G (q:ℕ):=(Gamma0 q).map A.rangeRestrict
 let μ (q:ℕ):=volume.restrict (⋃ i:A.range⧸G q,i.out⁻¹ • fdo)
 let U (q:ℕ):Subgroup (G q):=Subgroup.closure {g|(g:A.range)=A.rangeRestrict T}
 let F (q:ℕ)(n:ℤ)(f:ℝ→ℝ)(z:ℍ):ℂ:=∑' i:G q⧸U q,let w:ℍ:=i.out⁻¹ • z;
 (f (n.natAbs*w.im):ℂ)*Complex.exp (2*π*Complex.I*n*w.re)/(sqrt (n.natAbs:ℝ):ℂ)
 let O (u s K:ℕ)(j n:ℤ)(f g:ℝ→ℝ):ℂ:=
 ∑ b∈((Icc 1 K).filter (fun c=>s∣c∧u.Coprime c)).attach,
 let c:=b.val;let hb:=mem_filter.mp b.property
 letI:NeZero c:=⟨(zero_lt_one.trans_le (mem_Icc.mp hb.1).1).ne'⟩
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
 ∑ q∈Q,‖I*d+∑i∈range I,∑j∈range I,O 1 q ⌊8192*sqrt 524288*(P*Y)⌋₊ (A+i) (A+j) r r‖
 let M₀ (Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ):ℝ:=∑ q∈Q,∫ z,
 ‖∑ i∈range I,F q (-(A+i)) (fun x=>ρ (Y*x)/sqrt Y) z‖^2 ∂μ q
 ∀ (P Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ),0<P→0<Y→(∀q∈Q,0<q)→
 (∀i∈range I,((A+(i:ℤ)).natAbs:ℝ)∈Set.Icc P (2*P))→M P Y Q A I=M₀ Y Q A I


set_option maxRecDepth 3800 in
theorem main : H1 → H2 → H3 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro hOrbit hGeom hRef
  unfold H1 at hOrbit
  unfold H2 at hGeom
  unfold H3 at hRef
  unfold OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2
  intro act G μ U F Z Qs boxes z p m h f ρ M mass hMass e he
  obtain ⟨n, hEndpoint⟩ := hOrbit e he
  obtain ⟨D,hD,hMeasure⟩ := hMass (e/2) (half_pos he) n
  obtain ⟨V,hV,hEst⟩ := hEndpoint D hD (by
    intro P L Q A I hP hPL hQ hA hI hAu
    let X := P*(L/P)^(2-(n+1:ℝ)⁻¹)
    have hp := zero_lt_one.trans_le hP
    have hn : (n+1:ℝ)⁻¹≤1 := (inv_le_one₀ (by positivity)).2 (by
      have hnn : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
    have hX : 1≤X := one_le_mul_of_one_le_of_one_le hP
      (one_le_rpow ((one_le_div hp).2 hPL) (by linarith only [hn]))
    have hg := hRef P X Q A I hp (zero_lt_one.trans_le hX)
      (fun q hq => zero_lt_one.trans_le ((show 1≤(2:ℕ) by decide).trans (hQ q hq).1))
      (initial_abs_bounds hp hA hAu)
    exact hg.le.trans (hMeasure P L X Q A I hP hPL hX le_rfl hQ hA hI hAu))
  refine ⟨V,hV,?_⟩
  intro P N L ν Y Q A B I J hbox hY d t s ht hs
  have hb := hEst P N L ν Y Q A B I J hbox hY d t s ht hs
  refine (le_of_eq ?_).trans hb
  refine sum_congr rfl (fun q hq => congrArg norm ?_)
  refine sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => ?_))
  obtain ⟨hP,hPL,hN,hNL,hA,hI,hAu,hJ,hQ⟩ := hbox
  obtain ⟨hu,hcop,hlevel,hdiv⟩ := hQ q
  have hy := zero_lt_one.trans_le hY
  have hp := zero_lt_one.trans_le hP
  have hn := zero_lt_one.trans_le hN
  have hh := (hp.trans_le hPL).trans_le hlevel.1
  have hProd : 0<q.val.1*q.val.2 := Nat.cast_pos.1 hh
  have hs₀ : 0 < q.val.2 := by
    by_contra! hn₀
    have hz : q.val.2 = 0 := by omega
    simp [hz] at hProd
  have hiP := initial_abs_bounds hp hA hAu i hi
  have hjN := hJ j hj
  have hi₀ := Int.natAbs_pos.1 (Nat.cast_pos.1 (hp.trans_le hiP.1))
  have hj₀ := Int.natAbs_pos.1 (Nat.cast_pos.1 (hn.trans_le hjN.1))
  let lo := (1/4096:ℝ)/(2*(P+N)*Y)
  let hi' := 64/Y
  let K := ⌊sqrt (hi'/lo)/lo⌋₊
  have hlo : 0<lo := by dsimp [lo]; positivity
  have hlohi : lo≤hi' := by
    dsimp only [lo,hi']
    rw [← div_div]
    exact div_le_div_of_nonneg_right
      ((div_le_iff₀ (by positivity : 0<2*(P+N))).2 (by linarith only [hP,hN])) hy.le
  have heq := hGeom q.val.1 q.val.2 K (A+i) (B+j) (f Y t) (f Y s) lo hi'
    hu hs₀ hcop hi₀ hj₀ (taylor_continuous Y t) (taylor_continuous Y s) hlo hlohi le_rfl
    (fun y hy₀ => taylor_height_zero hP hN hy (hN.trans hjN.1)
      (hjN.2.trans (by linarith only [hP])) t y hy₀)
    (fun y hy₀ => taylor_height_zero hP hN hy (hP.trans hiP.1)
      (hiP.2.trans (by linarith only [hN])) s y hy₀)
  exact congrArg (d q j*·) heq.symm

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
