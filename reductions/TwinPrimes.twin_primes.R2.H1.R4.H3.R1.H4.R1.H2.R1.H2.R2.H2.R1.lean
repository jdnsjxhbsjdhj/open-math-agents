import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2
import Mathlib

open Filter Finset Real
open scoped Classical BigOperators Topology Interval

open scoped Classical
open InversePhase renaming rowCost → ρ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1

def H1 : Prop :=
  (1/2≤∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)∧
  ∀ a b:ℝ,0<a→a<b→Tendsto (fun x:ℝ=>∑ q∈(Ioc ⌊x^a⌋₊ ⌊x^b⌋₊).filter Nat.Prime,1/(q:ℝ)) atTop (𝓝 (log (b/a)))

def H2 : Prop :=
  (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)≤N)→
  (let A(b:Bool):ℝ:=if b then 0 else 2*exp eulerMascheroniConstant;let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (λ b _=>A b) (λ _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1));let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s
 (∀b s,1≤ s→0≤G b s)∧∃C>0,∀S:BoundingSieve,let P:=S.prodPrimes.primeFactors
 ∀K:ℝ,2≤K→(∀x y:ℝ,2≤x→x≤y→(∏p∈P.filter (λ p:ℕ=>x≤(p:ℝ)∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤log y/log x*(1+K/log x))→∀D z:ℝ,1<z→z≤D→(∀p∈P,(p:ℝ)<z)→let t:=log ↑⌈D⌉₊;let s:=t/log z
 2≤ s→s^13≤t→exp 1≤t→∀b:Bool,let V:=∏p∈P,(1-S.nu p);let E:=exp (√K)*t^(-(1/3:ℝ))
 |(∑u∈P.powerset,(if ↑(u.prod id)<D∧(∀p∈u,let v:=u.filter (p≤·);
 v.card%2=(if b then 1 else 0)→↑(v.prod id)*(p:ℝ)^2<D)
 then (-1:ℝ)^u.card else 0)*∏p∈u,S.nu p)-V|≤V*min (G b s+C*exp (-s)*E) (C*exp (-s)*(1+E)))→(∀t<(1/2:ℝ),∀A≥(1:ℝ),∃c>(0:ℝ),∀x≥(3:ℝ),(∑q∈Icc 1 ⌊x^t⌋₊,⨆a:(ZMod q)ˣ,|({p:ℕ|p.Prime∧(p:ZMod q)=a∧p≤x}.ncard:ℝ)-(Nat.primeCounting ⌊x⌋₊:ℝ)/q.totient|)≤c*x/(log x)^A)→∃R:ℕ→ℕ,R 477=22379∧R 572=9327∧(1518551≤∑i∈Icc 478 571,R i)∧(let t:ℝ:=4/7-1/50000
 ∀i∈Icc (477:ℕ) 572,∀a b:ℝ,2/7≤a→a<b→b≤1/3-1/50000→b-a≤1e-8→t-a≤↑i/2000→
 let l:=t-b;let P(x:ℝ):=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime;let Q(x:ℝ):=(Ioc ⌊x^a⌋₊ ⌊x^b⌋₊).filter Nat.Prime
 (∀η ε:ℝ,0<η→0<ε→∀ᶠ x:ℝ in atTop,
 let V(f:ArithmeticFunction ℝ)(Q:ℝ):=(∀n,|f n|≤1)∧∀n,f n≠0→(n:ℝ)≤Q
 ∀w:ArithmeticFunction ℝ,V w (x^l)→(∀n,w n≠0→2∉n.primeFactors)→(∀Q R:ℝ,1≤Q→1≤R→Q*R=x^l→∃f g,V f Q∧V g R∧w=f*g)→
 (∀u:ℝ,0≤u→u≤l→∃f g,V f (x^(u+5e-10))∧V g (x^(l-u))∧(∀n,g n≠0→∀p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)→
 |∑q∈Q x,∑n∈Icc 1 ⌊x^l⌋₊,w n*((∑p∈P x,if (p+2)%(q*n)=0 then (1:ℝ) else 0)-(P x).card/((q*n).totient:ℝ))|≤ε*(x/(log x)^2))→
 ∀e>(0:ℝ),∀ᶠ x:ℝ in atTop,
 let z:=x^(1/10:ℝ);let D:ℕ:=((range (⌊z⌋₊+1)).filter (λ p:ℕ=>p.Prime∧2<p∧(p:ℝ)<z)).prod id
 (∑q∈Q x,∑p∈(P x).filter (λ p=>q∣p+2),if ((p+2)/q).Coprime D then (1:ℝ) else 0)≤
 4*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/(↑p-1)^2 else 1)*(1-(R i:ℝ)/1000000+e)/l*(∑q∈Q x,1/(q:ℝ))*(x/(log x)^2))


theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2.H2 := by
  classical
  intro arithmetic fine hRows
  specialize fine hRows
  intro ros bv
  obtain ⟨hz,number⟩ := arithmetic
  obtain ⟨R,hR₀,hR₁,hsum,hloc⟩ := fine ros bv
  refine ⟨R,hR₀,hR₁,hsum,?_⟩
  dsimp only
  intro i hi a b ha hab hb hw hlevel
  intro marked c hc
  let D : ℝ := 4/7-1/50000-b
  let K : ℝ := (1-(R i:ℝ)/1000000)/(5*D)
  have hD : 0 < D := by unfold D; linarith only [hb]
  have ha₀ : 0 < a := (by norm_num : (0:ℝ)<2/7).trans_le ha
  have hlog : 0 < log (b/a) := log_pos ((one_lt_div ha₀).mpr hab)
  change K*log (b/a) < c at hc
  let e : ℝ := (c-K*log (b/a))/(2*log (b/a))
  have he : 0 < e := div_pos (sub_pos.mpr hc) (by positivity)
  have heq : e*log (b/a) = (c-K*log (b/a))/2 := by
    unfold e
    field_simp [hlog.ne'] <;> ring
  have hgap : (K+e)*log (b/a) < c := by
    rw [add_mul,heq]
    linarith only [hc]
  have hsmall := ((tendsto_const_nhds (x := K+e)).mul (number a b ha₀ hab)).eventually_lt_const hgap
  have hlocal := hloc i hi a b ha hab hb hw hlevel marked (5*D*e) (by positivity)
  filter_upwards [hlocal,hsmall,eventually_gt_atTop (0:ℝ)] with x hx hsum hx₀
  let Z : ℝ := ∏' p:ℕ,if p.Prime∧2<p then 1-1/((p:ℝ)-1)^2 else 1
  let M : ℝ := ∑ q∈(Ioc ⌊x^a⌋₊ ⌊x^b⌋₊).filter Nat.Prime,1/(q:ℝ)
  let scale : ℝ := x/(log x)^2
  have hs : 0 ≤ 20*Z*scale :=
    mul_nonneg (mul_nonneg (by norm_num) ((by norm_num : (0:ℝ)≤1/2).trans hz))
      (div_nonneg hx₀.le (sq_nonneg _))
  refine hx.trans ?_
  change 4*Z*(1-(R i:ℝ)/1000000+5*D*e)/D*M*scale ≤ 20*Z*c*scale
  calc
    4*Z*(1-(R i:ℝ)/1000000+5*D*e)/D*M*scale = (20*Z*scale)*((K+e)*M) := by
      unfold K
      field_simp [hD.ne']
      <;> ring
    _ ≤ (20*Z*scale)*c := mul_le_mul_of_nonneg_left hsum.le hs
    _ = _ := by ring

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1
