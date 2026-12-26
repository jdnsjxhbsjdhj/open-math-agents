import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1
import Mathlib

/-! The Taylor orbital sum is a pairing of two periodized radial modes at complementary cusps. -/
open Filter Finset Real
open scoped Topology Classical BigOperators FourierTransform ContDiff ArithmeticFunction.zeta
open scoped SchwartzMap
open MeasureTheory
open scoped Interval
open UpperHalfPlane MatrixGroups ModularGroup
open scoped MatrixGroups ComplexConjugate Pointwise
open Matrix Matrix.SpecialLinearGroup
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  let A:=MulAction.toPermHom (SL(2,ℤ)) ℍ
 let G(q:ℕ):=(CongruenceSubgroup.Gamma0 q).map A.rangeRestrict
 let μ(q:ℕ):=volume.restrict (⋃ i:A.range⧸G q,i.out⁻¹ • fdo)
 let U(q:ℕ):Subgroup (G q):=Subgroup.closure {g|(g:A.range)=A.rangeRestrict ModularGroup.T}
 let F(q:ℕ)(n:ℤ)(f:ℝ→ℝ)(z:ℍ):ℂ:=∑' i:G q⧸U q,let w:ℍ:=i.out⁻¹ • z;
 (f (n.natAbs*w.im):ℂ)*Complex.exp (2*π*Complex.I*n*w.re)/(sqrt (n.natAbs:ℝ):ℂ)
 let Z(u s:ℕ)(j n:ℤ)(f g:ℝ→ℝ):ℂ:=∫ z,
 let x:ℂ:=z;let w:=ofComplex ((u*x-(u.gcdB s:ℂ))/(((u*s:ℕ):ℂ)*x+u*(u.gcdA s:ℂ)));
 F (u*s) (-n) f z*conj (F (u*s) (-j) g w) ∂μ (u*s)
 let k(q:ℕ)(m n:ℤ):=if h:0<q then (letI:NeZero q:=⟨h.ne'⟩;
 ∑ z:ZMod q,ZMod.stdAddChar ((m:ZMod q)*z)*
 (if IsUnit z then ZMod.stdAddChar ((n:ZMod q)*z⁻¹) else 0)) else 0
 let g(u s K:ℕ)(j n:ℤ)(F:ℝ→ℝ→ℝ):=
 ∑ c∈(Icc 1 K).filter (fun c=>s∣c∧u.Coprime c),
 let w:ℝ:=c*sqrt u;let N:ℝ:=n.natAbs;let M:ℝ:=j.natAbs
 w⁻¹ • (k c (j*u.gcdA c) n*∫ x in Set.Ioi (0:ℝ),∫ z:ℝ,
 let r:=z^2+(w*x/N)^2
 (N/(x^2*sqrt (N*M))) • ((F x (M*x/N/r):ℂ)*
 Complex.exp ((2*π*(z/w*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/r)):ℝ)*Complex.I)))
 ∀ (u s K:ℕ)(j n:ℤ)(f h:ℝ→ℝ)(l b:ℝ),
 1<u→0<s→u.Coprime s→j≠0→n≠0 → Continuous f → Continuous h → 0<l→l≤b→⌊sqrt (b/l)/l⌋₊≤K→
 (∀ y∉Set.Icc l b,f (n.natAbs*y)=0)→(∀ y∉Set.Icc l b,h (j.natAbs*y)=0)→
 g u s K j n (fun x y=>f x*h y)=Z u s j n f h

def H2 : Prop :=
  let A:=MulAction.toPermHom (SL(2,ℤ)) ℍ
 let G(q:ℕ):=(CongruenceSubgroup.Gamma0 q).map A.rangeRestrict
 let μ(q:ℕ):=volume.restrict (⋃ i:A.range⧸G q,i.out⁻¹ • fdo)
 let U(q:ℕ):Subgroup (G q):=Subgroup.closure {g|(g:A.range)=A.rangeRestrict ModularGroup.T}
 let F(q:ℕ)(n:ℤ)(f:ℝ→ℝ)(z:ℍ):ℂ:=∑' i:G q⧸U q,let w:ℍ:=i.out⁻¹ • z;
 (f (n.natAbs*w.im):ℂ)*Complex.exp (2*π*Complex.I*n*w.re)/(sqrt (n.natAbs:ℝ):ℂ)
 let Z(u s:ℕ)(j n:ℤ)(f g:ℝ→ℝ):ℂ:=∫ z,
 let x:ℂ:=z;let w:=ofComplex ((u*x-(u.gcdB s:ℂ))/(((u*s:ℕ):ℂ)*x+u*(u.gcdA s:ℂ)));
 F (u*s) (-n) f z*conj (F (u*s) (-j) g w) ∂μ (u*s)
 let Qs:=Finset (ℕ×ℕ)
 let boxes(P N L μ:ℝ)(Q:Qs)(A B:ℤ)(I J:ℕ):=
 1≤P∧P≤L∧1≤N∧N≤L∧P≤(A:ℝ)∧(I:ℝ)≤2*P∧
 (∀ i∈range I,(A:ℝ)+i≤2*P)∧
 (∀ j∈range J,((B+(j:ℤ)).natAbs:ℝ)∈Set.Icc N (2*N))∧
 (∀ q:Q,let (u,s):=q.val
 1<u∧u.Coprime s∧↑(u*s)∈Set.Icc L (2*L)∧((u*s).divisors.card:ℝ)≤μ)
 let z(P L Y:ℝ):ℝ:=max 1 (Y^2*P/L^2)
 let p(e P N L μ Y r A:ℝ):ℝ:=
 (1+log Y)^2*(sqrt (r*P)+sqrt (μ*(L*P)*(L*P)^e*(1+sqrt (N*z P L Y/L))*(1+sqrt (N/L))))*sqrt A
 let m(Q:Qs)(J:ℕ)(d:Q→ℕ→ℂ):ℝ:=∑ q∈Q.attach,∑ j∈range J,‖d q j‖^2
 let h(x t:ℝ):=smoothTransition (2048*x-1)*smoothTransition (2-x/24)*max (x-t) 0^5/120
 let f(Y t x:ℝ):=h (Y*x) t/sqrt Y
 ∀ e>(0:ℝ),∃ V≥(0:ℝ),∀ (P N L μ Y:ℝ)(Q:Qs)(A B:ℤ)(I J:ℕ),
 boxes P N L μ Q A B I J→1≤Y→∀ (d:Q→ℕ→ℂ)(t s:ℝ),
 t∈Set.Icc 0 64→s∈Set.Icc 0 64→
 (∑ q∈Q.attach,‖∑ i∈range I,∑ j∈range J,d q j*
 Z q.1.1 q.1.2 (A+i) (B+j) (f Y t) (f Y s)‖)≤
 V*p e P N L μ Y Q.card (m Q J d)

section
set_option maxRecDepth 4500 in
set_option maxHeartbeats 5500000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1.H1 := by
  dsimp only [H1,H2,OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1.H1]
  intro hId hBound e he
  obtain ⟨C,hC,hMain⟩ := hBound e he
  refine ⟨C,hC,?_⟩
  intro P N L μ Y Q A B I J boxes hY K hK d t s ht hs
  have hP₀ := zero_lt_one.trans_le boxes.1
  have hN₀ := zero_lt_one.trans_le boxes.2.2.1
  have hY₀ := zero_lt_one.trans_le hY
  let lo : ℝ := (1/4096)/(2*(P+N)*Y)
  let hi : ℝ := 64/Y
  have hlo : 0 < lo := by dsimp only [lo]; positivity
  have hlohi : lo ≤ hi := by
    dsimp only [lo,hi]
    rw [← div_div,div_le_div_iff_of_pos_right hY₀]
    exact (div_le_iff₀ (by positivity : 0 < 2*(P+N))).2 (by linarith only [boxes.1,boxes.2.2.1])
  let h(x t:ℝ):=smoothTransition (2048*x-1)*smoothTransition (2-x/24)*max (x-t) 0^5/120
  let f(Y t x:ℝ):=h (Y*x) t/sqrt Y
  have hχ (y : ℝ) (_ : y ∉ Set.Icc (1/2048:ℝ) 48) (b : ℝ) : h y b = 0 := by
    rcases lt_or_ge y (1/2048:ℝ) with hy | hy
    · have hz : 2048*y-1≤0 := by linarith only [hy]
      simp only [h,smoothTransition.zero_of_nonpos hz,zero_mul,zero_div]
    · have hy' : 48 < y := lt_of_not_ge (fun hy' => ‹y ∉ Set.Icc (1/2048:ℝ) 48› ⟨hy,hy'⟩)
      have hz : 2-y/24≤0 := by linarith only [hy']
      simp only [h,smoothTransition.zero_of_nonpos hz,mul_zero,zero_mul,zero_div]
  have hF (b : ℝ) : Continuous (f Y b) := by
    unfold f h
    fun_prop
  have hSupp (T : ℝ) (hT : 1 ≤ T) (hT' : T ≤ 2*(P+N)) (y : ℝ) (hy : y ∉ Set.Icc lo hi) (b : ℝ) :
      f Y b (T*y)=0 := by
    unfold f
    rw [hχ _ ?_ b,zero_div]
    intro hy'
    have hTY : 0 < Y*T := by positivity
    have hy₀ : 0 ≤ y := nonneg_of_mul_nonneg_right (by linarith only [hy'.1,show Y*T*y=Y*(T*y) by ring]) hTY
    have hL : (1/4096:ℝ) ≤ y*(2*(P+N)*Y) := by
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT' hy₀) hY₀.le
      linarith only [h,hy'.1,show Y*(2*(P+N)*y)=y*(2*(P+N)*Y) by ring]
    have hU : y*Y ≤ 64 := by
      have h := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hy₀ hT) hY₀.le
      linarith only [h,hy'.2,show Y*y=y*Y by ring]
    exact hy ⟨(div_le_iff₀ (by positivity)).2 hL,(le_div_iff₀ hY₀).2 hU⟩
  have hEq (x y : ℝ) : f Y t x*f Y s y = h (Y*x) t*h (Y*y) s/Y := by
    calc
      _ = (h (Y*x) t*h (Y*y) s)/(sqrt Y*sqrt Y) := div_mul_div_comm _ _ _ _
      _ = _ := by rw [mul_self_sqrt hY₀.le]
  refine le_trans (le_of_eq ?_) (hMain P N L μ Y Q A B I J boxes hY d t s ht hs)
  apply sum_congr rfl
  intro q _
  apply congrArg (fun z : ℂ => ‖z‖)
  apply sum_congr rfl
  intro i hi'
  apply sum_congr rfl
  intro j hj
  have hQ := boxes.2.2.2.2.2.2.2.2 q
  have hL₀ := hP₀.trans_le boxes.2.1
  have hs₀ : 0 < q.val.2 := by
    by_contra! hf
    have hz : q.val.2 = 0 := by omega
    have hh := hQ.2.2.1.1
    simp only [hz,mul_zero,Nat.cast_zero] at hh
    exact hL₀.not_ge hh
  have hA₁ : P ≤ (A:ℝ)+i := boxes.2.2.2.2.1.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hA₀ : 0 < A+(i:ℤ) := by exact_mod_cast hP₀.trans_le hA₁
  have hB := boxes.2.2.2.2.2.2.2.1 j hj
  have hB₀ : B+(j:ℤ) ≠ 0 := Int.natAbs_pos.1 (Nat.cast_pos.1 (hN₀.trans_le hB.1))
  have hcast : ((A+(i:ℤ)).natAbs:ℝ) = (A:ℝ)+i := by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg hA₀.le,Int.cast_add,Int.cast_natCast]
  have hP' : P ≤ ((A+(i:ℤ)).natAbs:ℝ) := hcast.symm ▸ hA₁
  have hI' : ((A+(i:ℤ)).natAbs:ℝ) ≤ 2*P := hcast.symm ▸ boxes.2.2.2.2.2.2.1 i hi'
  have hPair := hId q.val.1 q.val.2 K (A+i) (B+j) (f Y t) (f Y s) lo hi
    hQ.1 hs₀ hQ.2.1 hA₀.ne' hB₀ (hF t) (hF s) hlo hlohi hK
    (fun y hy => hSupp _ (boxes.2.2.1.trans hB.1) (hB.2.trans (by linarith only [hP₀])) y hy t)
    (fun y hy => hSupp _ (boxes.1.trans hP') (hI'.trans (by linarith only [hN₀])) y hy s)
  simp only [hEq] at hPair
  exact congrArg (d q j*·) hPair

end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1
