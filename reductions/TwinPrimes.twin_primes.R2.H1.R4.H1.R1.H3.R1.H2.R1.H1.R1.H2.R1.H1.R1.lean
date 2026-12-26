import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! The periodized reference norm equals its diagonal and complete Kloosterman expansion on each level. -/
open Filter Finset Real
open scoped Topology Classical BigOperators FourierTransform ContDiff ArithmeticFunction.zeta
open scoped SchwartzMap
open MeasureTheory
open scoped Interval
open UpperHalfPlane MatrixGroups ModularGroup
open scoped MatrixGroups ComplexConjugate Pointwise
open Matrix Matrix.SpecialLinearGroup
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  let k(q:ℕ)(m n:ℤ):=if h:0<q then (letI:NeZero q:=⟨h.ne'⟩;
 ∑ z:ZMod q,ZMod.stdAddChar ((m:ZMod q)*z)*
 (if IsUnit z then ZMod.stdAddChar ((n:ZMod q)*z⁻¹) else 0)) else 0
 let ρ(x:ℝ):=x*smoothTransition (x-2)*smoothTransition (3-x)/
 (∫ t in (0:ℝ)..1,smoothTransition t*smoothTransition (1-t))
 let G(c:ℕ)(j n:ℤ)(Y:ℝ):ℂ:=
 let w:ℝ:=c;let N:ℝ:=n.natAbs;let M:ℝ:=j.natAbs
 w⁻¹ • (k c j n*∫ x in Set.Ioi (0:ℝ),∫ z:ℝ,
 let r:=z^2+(w*x/N)^2
 (N/(x^2*sqrt (N*M))) • ((ρ (Y*x)/sqrt Y:ℝ)*(ρ (Y*(M*x/N/r))/sqrt Y:ℝ)*
 Complex.exp ((2*π*(z/w*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/r)):ℝ)*Complex.I)))
 let cap(P Y:ℝ):ℕ:=⌊8192*sqrt (524288:ℝ)*(P*Y)⌋₊
 let M(P Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ):ℝ:=
 let d:ℂ:=∫ x in Set.Ioi (0:ℝ),(ρ x^2/x^2:ℝ)
 ∑ q∈Q,‖I*d+∑ i∈range I,∑ j∈range I,
 ∑ c∈(Icc 1 (cap P Y)).filter (fun c=>q∣c),G c (A+i) (A+j) Y‖
 let D(P L:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ):Prop:=
 1≤P∧P≤L∧(∀ q∈Q,2≤q∧(q:ℝ)∈Set.Icc L (2*L))∧
 P≤(A:ℝ)∧(I:ℝ)≤2*P∧(∀ i∈range I,(A:ℝ)+i≤2*P)
 ∀ n:ℕ,∀ e>(0:ℝ),∃ C≥(0:ℝ),∀ (P L Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ),
 D P L Q A I→1≤Y→Y≤P*(L/P)^(2-(n+1:ℝ)⁻¹)→M P Y Q A I≤C*(L*P)*(L*P)^e

def H2 : Prop :=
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
 let k(q:ℕ)(m n:ℤ):=if h:0<q then (letI:NeZero q:=⟨h.ne'⟩;
 ∑ z:ZMod q,ZMod.stdAddChar ((m:ZMod q)*z)*
 (if IsUnit z then ZMod.stdAddChar ((n:ZMod q)*z⁻¹) else 0)) else 0
 let G(c:ℕ)(j n:ℤ)(Y:ℝ):ℂ:=
 let w:ℝ:=c;let N:ℝ:=n.natAbs;let M:ℝ:=j.natAbs
 w⁻¹ • (k c j n*∫ x in Set.Ioi (0:ℝ),∫ z:ℝ,
 let r:=z^2+(w*x/N)^2
 (N/(x^2*sqrt (N*M))) • ((ρ (Y*x)/sqrt Y:ℝ)*(ρ (Y*(M*x/N/r))/sqrt Y:ℝ)*
 Complex.exp ((2*π*(z/w*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/r)):ℝ)*Complex.I)))
 let cap(P Y:ℝ):ℕ:=⌊8192*sqrt (524288:ℝ)*(P*Y)⌋₊
 let Gm(P Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ):ℝ:=
 let d:ℂ:=∫ x in Set.Ioi (0:ℝ),(ρ x^2/x^2:ℝ)
 ∑ q∈Q,‖I*d+∑ i∈range I,∑ j∈range I,
 ∑ c∈(Icc 1 (cap P Y)).filter (fun c=>q∣c),G c (A+i) (A+j) Y‖
 let D(P L:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ):Prop:=
 1≤P∧P≤L∧(∀ q∈Q,2≤q∧(q:ℝ)∈Set.Icc L (2*L))∧
 P≤(A:ℝ)∧(I:ℝ)≤2*P∧(∀ i∈range I,(A:ℝ)+i≤2*P)
 ∀ (P L Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ),D P L Q A I→1≤Y→
 M Y Q A I=Gm P Y Q A I

section
set_option maxRecDepth 4500 in
set_option maxHeartbeats 5500000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  dsimp only [H1,H2,OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1]
  intro hArithmetic hIdentity e he n
  obtain ⟨C,hC,h⟩ := hArithmetic n e he
  refine ⟨C,hC,?_⟩
  intro P L Y Q A I hP hPL hY hScale hQ hA hI hAu
  have hh := hIdentity P L Y Q A I ⟨hP,hPL,hQ,hA,hI,hAu⟩ hY
  rw [hh]
  exact h P L Y Q A I ⟨hP,hPL,hQ,hA,hI,hAu⟩ hY hScale

end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
