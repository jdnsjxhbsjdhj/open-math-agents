import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Use the complementary-level bound to iterate the arithmetic Gram estimate. -/
open Filter Finset Real
open scoped Topology Classical BigOperators FourierTransform ContDiff ArithmeticFunction.zeta
open scoped SchwartzMap
open MeasureTheory
open scoped Interval
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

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
 ∀ e>(0:ℝ),∃ C≥(0:ℝ),∀ (P L Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ),
 1≤P→P≤L→1≤Y→Y≤L→(Q.card:ℝ)≤2*L→(∀ q∈Q,2≤q∧P≤(q:ℝ))→
 P≤(A:ℝ)→(I:ℝ)≤2*P→(∀ i∈range I,(A:ℝ)+i≤2*P)→M P Y Q A I≤C*(L*P)*(L*P)^e

def H2 : Prop :=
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
 let S(R Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I K:ℕ):ℂ:=
 ∑ q∈Q,∑ c∈(Icc 1 K).filter (fun c=>q∣c),
 let x:ℝ:=c/(R*q)
 (smoothTransition (4*x-2)*smoothTransition (4-2*x):ℝ)*∑ i∈range I,∑ j∈range I,G c (A+i) (A+j) Y
 ∀ e>(0:ℝ),∃ C≥(0:ℝ),∀ (P R L Y Z E:ℝ)(Q:Finset ℕ)(A:ℤ)(I K:ℕ),
 let V:=R*L/P
 D P L Q A I→P≤R→16≤R→1≤Y→1≤Z→Z≤V→0≤E→cap P V≤K→
 (∀ i∈range I,M P Z Q A (i+1)≤E)→
 ‖S R Y Q A I K‖≤C*((1+log V)^2*(L*P+sqrt (V/Z)*E)+P^2*(2*P)^e)

def H3 : Prop :=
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
 let S(R Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I K:ℕ):ℂ:=
 ∑ q∈Q,∑ c∈(Icc 1 K).filter (fun c=>q∣c),
 let x:ℝ:=c/(R*q)
 (smoothTransition (4*x-2)*smoothTransition (4-2*x):ℝ)*∑ i∈range I,∑ j∈range I,G c (A+i) (A+j) Y
 (∀ e>(0:ℝ),∃ C≥(0:ℝ),∀ (P L Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ),
 1≤P→P≤L→1≤Y→Y≤L→(Q.card:ℝ)≤2*L→(∀ q∈Q,2≤q∧P≤(q:ℝ))→
 P≤(A:ℝ)→(I:ℝ)≤2*P→(∀ i∈range I,(A:ℝ)+i≤2*P)→M P Y Q A I≤C*(L*P)*(L*P)^e)→(∀ e>(0:ℝ),∃ C≥(0:ℝ),∀ (P R L Y Z E:ℝ)(Q:Finset ℕ)(A:ℤ)(I K:ℕ),
 let V:=R*L/P
 D P L Q A I→P≤R→16≤R→1≤Y→1≤Z→Z≤V→0≤E→cap P V≤K→
 (∀ i∈range I,M P Z Q A (i+1)≤E)→
 ‖S R Y Q A I K‖≤C*((1+log V)^2*(L*P+sqrt (V/Z)*E)+P^2*(2*P)^e))→
 ∀ n:ℕ,∀ e>(0:ℝ),∃ C≥(0:ℝ),∀ (P L Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ),
 D P L Q A I→1≤Y→Y≤P*(L/P)^(2-(n+1:ℝ)⁻¹)→M P Y Q A I≤C*(L*P)*(L*P)^e

section
set_option maxRecDepth 4500 in
set_option maxHeartbeats 5500000 in
theorem main : H1 → H2 → H3 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro hb hh hs
  exact hs hb hh
end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
