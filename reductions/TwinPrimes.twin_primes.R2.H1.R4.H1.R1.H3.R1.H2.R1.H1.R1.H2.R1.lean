import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/-! The family of same-cusp reference masses supplies the exceptional contribution to the two-cusp Taylor pairings. -/
open Filter Finset Real
open scoped Topology Classical BigOperators FourierTransform ContDiff ArithmeticFunction.zeta
open scoped SchwartzMap
open MeasureTheory
open scoped Interval
open UpperHalfPlane MatrixGroups ModularGroup
open scoped MatrixGroups ComplexConjugate Pointwise
open Matrix Matrix.SpecialLinearGroup
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  let A:=MulAction.toPermHom (SL(2,ℤ)) ℍ
 let G(q:ℕ):=(CongruenceSubgroup.Gamma0 q).map A.rangeRestrict
 let μ(q:ℕ):=volume.restrict (⋃ i:A.range⧸G q,i.out⁻¹ • fdo)
 let U(q:ℕ):Subgroup (G q):=Subgroup.closure {g|(g:A.range)=A.rangeRestrict ModularGroup.T}
 let F(q:ℕ)(n:ℤ)(f:ℝ→ℝ)(z:ℍ):ℂ:=∑' i:G q⧸U q,let w:ℍ:=i.out⁻¹ • z;
 (f (n.natAbs*w.im):ℂ)*Complex.exp (2*π*Complex.I*n*w.re)/(sqrt (n.natAbs:ℝ):ℂ)
 let ρ(x:ℝ):=x*smoothTransition (x-2)*smoothTransition (3-x)/
 (∫ t in (0:ℝ)..1,smoothTransition t*smoothTransition (1-t))
 let M(Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ):ℝ:=∑ q∈Q,∫ z,
 ‖∑ i∈range I,F q (-(A+i)) (fun x=>ρ (Y*x)/sqrt Y) z‖^2 ∂μ q
 let mass(n:ℕ)(e:ℝ):Prop:=∃ C≥(0:ℝ),∀ (P L Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ),
 1≤P→P≤L→1≤Y→Y≤P*(L/P)^(2-(n+1:ℝ)⁻¹)→(∀ q∈Q,2≤q∧(q:ℝ)∈Set.Icc L (2*L))→
 P≤(A:ℝ)→(I:ℝ)≤2*P→(∀ i∈range I,(A:ℝ)+i≤2*P)→M Y Q A I≤C*(L*P)*(L*P)^e
 ∀ e>(0:ℝ),∀ n:ℕ,mass n e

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
 let ρ(x:ℝ):=x*smoothTransition (x-2)*smoothTransition (3-x)/
 (∫ t in (0:ℝ)..1,smoothTransition t*smoothTransition (1-t))
 let M(Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ):ℝ:=∑ q∈Q,∫ z,
 ‖∑ i∈range I,F q (-(A+i)) (fun x=>ρ (Y*x)/sqrt Y) z‖^2 ∂μ q
 let mass(n:ℕ)(e:ℝ):Prop:=∃ C≥(0:ℝ),∀ (P L Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ),
 1≤P→P≤L→1≤Y→Y≤P*(L/P)^(2-(n+1:ℝ)⁻¹)→(∀ q∈Q,2≤q∧(q:ℝ)∈Set.Icc L (2*L))→
 P≤(A:ℝ)→(I:ℝ)≤2*P→(∀ i∈range I,(A:ℝ)+i≤2*P)→M Y Q A I≤C*(L*P)*(L*P)^e
 (∀ e>(0:ℝ),∀ n:ℕ,mass n e)→
 ∀ e>(0:ℝ),
 ∃ V≥(0:ℝ),∀ (P N L μ Y:ℝ)(Q:Qs)(A B:ℤ)(I J:ℕ),
 boxes P N L μ Q A B I J→1≤Y→∀ (d:Q→ℕ→ℂ)(t s:ℝ),
 t∈Set.Icc 0 64→s∈Set.Icc 0 64→
 (∑ q∈Q.attach,‖∑ i∈range I,∑ j∈range J,d q j*
 Z q.1.1 q.1.2 (A+i) (B+j) (f Y t) (f Y s)‖)≤
 V*p e P N L μ Y Q.card (m Q J d)

section
set_option maxRecDepth 4500 in
set_option maxHeartbeats 5500000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro hm hp
  exact hp hm
end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
