import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1
import Mathlib

/-! Poisson completion of the translated reciprocal row isolates the nonzero
frequencies. The omitted constant term and Fourier tail have a uniform
pointwise bound. Summing the error with the absolute coefficients gives the
second term in the weighted estimate. -/
open Filter Finset Real
open scoped Topology Classical BigOperators FourierTransform ContDiff ArithmeticFunction.zeta
open scoped SchwartzMap
open MeasureTheory
open scoped Interval
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1

def H1 : Prop :=
  let Qs:=Finset (ℕ×ℕ)
 let k(q:ℕ)(m n:ℤ):=if h:0<q then (letI:NeZero q:=⟨h.ne'⟩;
 ∑ z:ZMod q,ZMod.stdAddChar ((m:ZMod q)*z)*
 (if IsUnit z then ZMod.stdAddChar ((n:ZMod q)*z⁻¹) else 0)) else 0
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
 let g(u s K:ℕ)(j n:ℤ)(F:ℝ→ℝ→ℝ):=
 ∑ c∈(Icc 1 K).filter (fun c=>s∣c∧u.Coprime c),
 let w:ℝ:=c*sqrt u;let N:ℝ:=n.natAbs;let M:ℝ:=j.natAbs
 w⁻¹ • (k c (j*u.gcdA c) n*∫ x in Set.Ioi (0:ℝ),∫ z:ℝ,
 let r:=z^2+(w*x/N)^2
 (N/(x^2*sqrt (N*M))) • ((F x (M*x/N/r):ℂ)*
 Complex.exp ((2*π*(z/w*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/r)):ℝ)*Complex.I)))
 let h(x t:ℝ):ℝ:=smoothTransition (2048*x-1)*smoothTransition (2-x/24)*max (x-t) 0^5/120
 let H(P N Y:ℝ):ℕ:=let l:=(1/4096)/(2*(P+N)*Y);⌊sqrt ((64/Y)/l)/l⌋₊
 ∀ e>(0:ℝ),
 ∃ V≥(0:ℝ),∀ (P N L μ Y:ℝ)(Q:Qs)(A B:ℤ)(I J:ℕ),
 boxes P N L μ Q A B I J→1≤Y→∀ K≥H P N Y,∀ (d:Q→ℕ→ℂ)(t s:ℝ),
 t∈Set.Icc 0 64→s∈Set.Icc 0 64→
 (∑ q∈Q.attach,‖∑ i∈range I,∑ j∈range J,d q j*
 g q.1.1 q.1.2 K (A+i) (B+j) (fun x y=>h (Y*x) t*h (Y*y) s/Y)‖)≤
 V*p e P N L μ Y Q.card (m Q J d)

def H2 : Prop :=
  let Qs:=Finset (ℕ×ℕ)
 let k(q:ℕ)(m n:ℤ):=if h:0<q then (letI:NeZero q:=⟨h.ne'⟩;
 ∑ z:ZMod q,ZMod.stdAddChar ((m:ZMod q)*z)*
 (if IsUnit z then ZMod.stdAddChar ((n:ZMod q)*z⁻¹) else 0)) else 0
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
 let v:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
 let f(C D:ℝ)(u s:ℕ)(j l:ℤ):=
 ∑ r∈Icc ⌈C/2⌉₊ ⌊3*C⌋₊,(let q:=r*s;
 if u.Coprime q then (v (r/C):ℂ)*(((D/q:ℝ) • (𝓕 (fun z:ℝ=>(v z:ℂ))) (D/q*j))*
 k q j (l*u.gcdA q)) else 0)
 let g(u s K:ℕ)(j n:ℤ)(F:ℝ→ℝ→ℝ):=
 ∑ c∈(Icc 1 K).filter (fun c=>s∣c∧u.Coprime c),
 let w:ℝ:=c*sqrt u;let N:ℝ:=n.natAbs;let M:ℝ:=j.natAbs
 w⁻¹ • (k c (j*u.gcdA c) n*∫ x in Set.Ioi (0:ℝ),∫ z:ℝ,
 let r:=z^2+(w*x/N)^2
 (N/(x^2*sqrt (N*M))) • ((F x (M*x/N/r):ℂ)*
 Complex.exp ((2*π*(z/w*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/r)):ℝ)*Complex.I)))
 let h(x t:ℝ):ℝ:=smoothTransition (2048*x-1)*smoothTransition (2-x/24)*max (x-t) 0^5/120
 let H(P N Y:ℝ):ℕ:=let l:=(1/4096)/(2*(P+N)*Y);⌊sqrt ((64/Y)/l)/l⌋₊
 ∀ e>(0:ℝ),
 (∃ V≥(0:ℝ),∀ (P N L μ Y:ℝ)(Q:Qs)(A B:ℤ)(I J:ℕ),
 boxes P N L μ Q A B I J→1≤Y→∀ K≥H P N Y,∀ (d:Q→ℕ→ℂ)(t s:ℝ),
 t∈Set.Icc 0 64→s∈Set.Icc 0 64→
 (∑ q∈Q.attach,‖∑ i∈range I,∑ j∈range J,d q j*
 g q.1.1 q.1.2 K (A+i) (B+j) (fun x y=>h (Y*x) t*h (Y*y) s/Y)‖)≤
 V*p e P N L μ Y Q.card (m Q J d))→
 ∃ V≥(0:ℝ),∀ (P N L μ S U C D:ℝ)(Q:Qs)(A B:ℤ)(I J:ℕ),
 let Y:=C*sqrt S/sqrt (P*N/L)
 boxes P N L μ Q A B I J→16≤C→0≤D→4*P*N≤S*L→
 (∀ q:Q,(q.1.1:ℝ)≤U∧(q.1.2:ℝ)∈Set.Icc S (2*S))→∀ d:Q→ℕ→ℂ,
 ‖∑ q∈Q.attach,∑ i∈range I,∑ j∈range J,d q j*f C D q.1.1 q.1.2 (A+i) (B+j)‖≤
 V*D*sqrt U*p e P N L μ Y Q.card (m Q J d)

def H3 : Prop :=
  let Qs:=Finset (ℕ×ℕ)
 let k(q:ℕ)(m n:ℤ):=if h:0<q then (letI:NeZero q:=⟨h.ne'⟩;
 ∑ z:ZMod q,ZMod.stdAddChar ((m:ZMod q)*z)*
 (if IsUnit z then ZMod.stdAddChar ((n:ZMod q)*z⁻¹) else 0)) else 0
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
 let v:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
 let f(C D:ℝ)(u s:ℕ)(j l:ℤ):=
 ∑ r∈Icc ⌈C/2⌉₊ ⌊3*C⌋₊,(let q:=r*s;
 if u.Coprime q then (v (r/C):ℂ)*(((D/q:ℝ) • (𝓕 (fun z:ℝ=>(v z:ℂ))) (D/q*j))*
 k q j (l*u.gcdA q)) else 0)
 (∀ e>(0:ℝ),∃ V≥(0:ℝ),∀ (P N L μ S U C D:ℝ)(Q:Qs)(A B:ℤ)(I J:ℕ),
 let Y:=C*sqrt S/sqrt (P*N/L)
 boxes P N L μ Q A B I J→16≤C→0≤D→4*P*N≤S*L→
 (∀ q:Q,(q.1.1:ℝ)≤U∧(q.1.2:ℝ)∈Set.Icc S (2*S))→∀ d:Q→ℕ→ℂ,
 ‖∑ q∈Q.attach,∑ i∈range I,∑ j∈range J,d q j*f C D q.1.1 q.1.2 (A+i) (B+j)‖≤
 V*D*sqrt U*p e P N L μ Y Q.card (m Q J d))→
 ∀ e>(0:ℝ),
 ∃ V ≥ (0:ℝ), ∀ (E R C D M L S a:ℝ) (T:Finset ((ℕ×ℕ)×ℤ)),
 let Q := T.image Prod.fst
 let I:=(Icc (-(⌊16*R^4/E^10⌋₊:ℤ)) (⌊16*R^4/E^10⌋₊:ℤ)).erase 0
 4096≤E→1≤R→E^12≤R^2→16≤C→0<D→0<M→R^4*E^256≤M→R^5*C*E^256≤M^2→
 (R^8)^e≤E→1+log (C^2*R^6)≤E→R^4≤16*L→L≤R^4→R^2≤4*S→S≤R^2→
 (∀ q:Q,let u:=q.1.1;let s:=q.1.2
 1<u∧0< s∧u.Coprime s∧((u*s:ℕ):ℝ)∈Set.Icc L (2*L)∧(u:ℝ)≤R^2∧(s:ℝ)∈Set.Icc S (2*S)∧
 ((u*s).divisors.card:ℝ)≤E)→(Q.card:ℝ)≤R^4→|a| ≤ 1 → (∀ y∈T,y.2∈I) → ∀ g:(ℕ×ℕ)×ℤ→ℂ,
 ‖∑ y∈T, g y*(∑ j∈(Icc (-(⌊E^9*R^2⌋₊:ℤ)) (⌊E^9*R^2⌋₊:ℤ)).erase 0,
 fourier j ((-a/(y.1.2:ℝ):ℝ):UnitAddCircle)*f C D y.1.1 y.1.2 j y.2)‖ ≤ V*(D*M/E^86)*sqrt (∑ y∈T,‖g y‖^2)

def H4 : Prop :=
  let k(q:ℕ)(m n:ℤ):=if h:0<q then (letI:NeZero q:=⟨h.ne'⟩;
    ∑ z:ZMod q,ZMod.stdAddChar ((m:ZMod q)*z)*
     (if IsUnit z then ZMod.stdAddChar ((n:ZMod q)*z⁻¹) else 0)) else 0
  let v:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
  let f(C D:ℝ)(u s:ℕ)(j l:ℤ):=
    ∑ r∈Icc ⌈C/2⌉₊ ⌊3*C⌋₊,(let q:=r*s;
      if u.Coprime q then (v (r/C):ℂ)*(((D/q:ℝ) • (𝓕 (fun z:ℝ=>(v z:ℂ))) (D/q*j))*
        k q j (l*u.gcdA q)) else 0)
  ∀ k:ℕ, ∃ W>(0:ℝ), ∀ (E R C D a:ℝ) (y:(ℕ×ℕ)×ℤ),
  4096≤E → 1≤R → E^12≤R^2 → 16≤C → 0<D →
  1≤D→12*C≤D*E^8→18*C^2*R^2≤E^k→0<y.1.2 → (y.1.2:ℝ)≤2*R^2 → 0≤a →
  y.2≠0 → (y.2.natAbs.divisors.card:ℝ)≤E →
  ‖(let u:=y.1.1;let s:=y.1.2
    ∑ r∈Icc ⌈C/2⌉₊ ⌊3*C⌋₊,(v (r/C):ℂ)*∑ j∈Icc 0 ⌈a*r+3*D⌉₊,(v ((j-a*r)/D):ℂ)*
    if (u*j*1).Coprime (r*s) then fourier 1 (((y.2:ℝ)*((u*j*1).gcdA (r*s):ℝ)/((r:ℝ)*s):ℝ):UnitAddCircle) else 0)-(∑ j∈(Icc (-(⌊E^9*R^2⌋₊:ℤ)) (⌊E^9*R^2⌋₊:ℤ)).erase 0,
  fourier j ((-a/(y.1.2:ℝ):ℝ):UnitAddCircle)*f C D y.1.1 y.1.2 j y.2)‖ ≤ W*D*E

section
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1.H2 := by
  classical
  intro hTaylor transfer dyadic hr
  refine InversePhase.join_bounds ?_ (InversePhase.uniform_of_taylor hTaylor)
  apply InversePhase.uniform_of_estimate
  dsimp only [H1, H2, H3, H4] at hTaylor transfer dyadic hr
  have hp := dyadic (fun e he => transfer e he (hTaylor e he))
  dsimp only
  intro e he exponent
  obtain ⟨V,hV,hp⟩ := hp e he
  obtain ⟨W,hW,hr⟩ := hr exponent
  refine ⟨V,hV,W,hW,?_⟩
  intro E R C D M L S a T hE hR hlim hC hD hM hreg hexc he' hlog
    hD' htr hpow hlo hhi hbot htop hq hcard ha ha' hcap ht g
  let k(q:ℕ)(m n:ℤ):=if h:0<q then (letI:NeZero q:=⟨h.ne'⟩;
    ∑ z:ZMod q,ZMod.stdAddChar ((m:ZMod q)*z)*
     (if IsUnit z then ZMod.stdAddChar ((n:ZMod q)*z⁻¹) else 0)) else 0
  let v:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
  let f(C D:ℝ)(u s:ℕ)(j l:ℤ):=
    ∑ r∈Icc ⌈C/2⌉₊ ⌊3*C⌋₊,(let q:=r*s;
      if u.Coprime q then (v (r/C):ℂ)*(((D/q:ℝ) • (𝓕 (fun z:ℝ=>(v z:ℂ))) (D/q*j))*
        k q j (l*u.gcdA q)) else 0)
  let F (y : (ℕ×ℕ)×ℤ) : ℂ :=
    ∑ j∈(Icc (-(⌊E^9*R^2⌋₊:ℤ)) (⌊E^9*R^2⌋₊:ℤ)).erase 0,
      fourier j ((-a/(y.1.2:ℝ):ℝ):UnitAddCircle)*f C D y.1.1 y.1.2 j y.2
  let G (y : (ℕ×ℕ)×ℤ) : ℂ :=
    let u:=y.1.1;let s:=y.1.2
    ∑ r∈Icc ⌈C/2⌉₊ ⌊3*C⌋₊,(v (r/C):ℂ)*∑ j∈Icc 0 ⌈a*r+3*D⌉₊,(v ((j-a*r)/D):ℂ)*
    if (u*j*1).Coprime (r*s) then fourier 1 (((y.2:ℝ)*((u*j*1).gcdA (r*s):ℝ)/((r:ℝ)*s):ℝ):UnitAddCircle) else 0
  have hmain : ‖∑ y∈T, g y*F y‖ ≤ V*(D*M/E^86)*sqrt (∑ y∈T,‖g y‖^2) :=
    hp E R C D M L S a T hE hR hlim hC hD hM hreg hexc he' hlog
      hlo hhi hbot htop hq hcard ((abs_of_nonneg ha).trans_le ha') ht g
  have hrow (y : (ℕ×ℕ)×ℤ) (hy : y ∈ T) : ‖G y-F y‖ ≤ W*D*E := by
    let q : T.image Prod.fst := ⟨y.1,mem_image_of_mem Prod.fst hy⟩
    exact hr E R C D a y hE hR hlim hC hD hD' htr hpow (hq q).2.1
      ((hq q).2.2.2.2.2.1.2.trans (mul_le_mul_of_nonneg_left htop (by norm_num)))
      ha (mem_erase.mp (ht y hy)).1 (hcap y.2 (ht y hy))
  change ‖∑ y∈T,g y*G y‖ ≤ _
  have hdiff : ‖(∑ y∈T,g y*G y)-(∑ y∈T,g y*F y)‖ ≤
      (∑ y∈T,‖g y‖)*(W*D*E) := by
    rw [← sum_sub_distrib, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum (fun y hy => ?_))
    rw [← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (hrow y hy) (norm_nonneg _)
  calc
    _ = ‖(∑ y∈T,g y*F y)+((∑ y∈T,g y*G y)-(∑ y∈T,g y*F y))‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hmain hdiff)

end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1
