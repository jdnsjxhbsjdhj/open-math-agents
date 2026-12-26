import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1
import Mathlib

open Filter Finset Real
open scoped Classical BigOperators Topology Interval

open scoped Classical
open InversePhase renaming rowCost → ρ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2

def H1 : Prop :=
  let t:ℝ:=4/7-1/50000
  ∀ R:ℕ→ℕ,R 477=22379→R 572=9327→1518551≤(∑ i∈Icc 478 571,R i)→
  (∀ i∈Icc (477:ℕ) 572,
   let A:ℝ:=if i=572 then 2/7 else t-(i:ℝ)/2000
   let B:ℝ:=if i=477 then 1/3-1/50000 else t-((i-1:ℕ):ℝ)/2000
   ∀ a b:ℝ,A≤a→a<b→b≤B→b-a≤1e-8→
   let l:=t-b;let P(x:ℝ):=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime;let Q(x:ℝ):=(Ioc ⌊x^a⌋₊ ⌊x^b⌋₊).filter Nat.Prime
   ∀ c:ℝ,((1-(R i:ℝ)/1000000)/(5*l)*log (b/a))<c→∀ᶠ x:ℝ in atTop,
 let z:=x^(1/10:ℝ);let D:ℕ:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧2<p∧(p:ℝ)<z)).prod id
 (∑ q∈Q x,∑ p∈(P x).filter (fun p=>q∣p+2),if ((p+2)/q).Coprime D then (1:ℝ) else 0)≤
 20*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)*c*(x/(log x)^2))→∀ c>(115837045/1000000000:ℝ),∀ᶠ x:ℝ in atTop,let z:=x^(1/10:ℝ);let D:ℕ:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧2<p∧(p:ℝ)<z)).prod id;let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
   (∑ q∈(Ioc ⌊x^(2/7:ℝ)⌋₊ ⌊x^(1/3-1/50000:ℝ)⌋₊).filter Nat.Prime,∑ p∈P.filter (fun p=>q∣p+2),if ((p+2)/q).Coprime D then (1:ℝ) else 0)≤
   20*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)*c*(x/(log x)^2)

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
 ∀c:ℝ,((1-(R i:ℝ)/1000000)/(5*l)*log (b/a))<c→∀ᶠ x:ℝ in atTop,
 let z:=x^(1/10:ℝ);let D:ℕ:=((range (⌊z⌋₊+1)).filter (λ p:ℕ=>p.Prime∧2<p∧(p:ℝ)<z)).prod id
 (∑q∈Q x,∑p∈(P x).filter (λ p=>q∣p+2),if ((p+2)/q).Coprime D then (1:ℝ) else 0)≤
 20*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)*c*(x/(log x)^2))


theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1.H2 := by
  classical
  intro aggregate estimate hRows
  specialize estimate hRows
  intro ros bv marked
  obtain ⟨R,hR₀,hR₁,hsum,hbnd⟩ := estimate (by
    obtain ⟨nonneg,C,hC,h⟩ := ros
    refine ⟨nonneg,C,hC,?_⟩
    dsimp only at h ⊢
    intro S K hk hdim D z hz hzD hcut hs hbudget hlog b
    exact h S K hk hdim D z (hz.trans_le hzD) hz hzD hcut hs hbudget hlog b) bv
  apply aggregate R hR₀ hR₁ hsum
  intro i hi
  dsimp only
  intro a b ha hab hb hw
  obtain ⟨hil,hiu⟩ := mem_Icc.mp hi
  have ha₀ : (2/7:ℝ) ≤ a := by
    by_cases he : i = 572
    · simpa only [he,if_true] using ha
    · have hc : (i:ℝ) ≤ 571 := by exact_mod_cast (show i ≤ 571 by omega)
      simp only [if_neg he] at ha
      linarith only [ha,hc]
  have hb₀ : b ≤ (1/3-1/50000:ℝ) := by
    by_cases he : i = 477
    · simpa only [he,if_true] using hb
    · have hc : (477:ℝ) ≤ ((i-1:ℕ):ℝ) := by exact_mod_cast (show 477 ≤ i-1 by omega)
      simp only [if_neg he] at hb
      linarith only [hb,hc]
  have hc : (4/7-1/50000:ℝ)-a ≤ (i:ℝ)/2000 := by
    by_cases he : i = 572
    · subst i
      norm_num at ha ⊢
      linarith only [ha]
    · simp only [if_neg he] at ha
      linarith only [ha]
  let L : ℝ := 4/7-1/50000-b
  refine hbnd i hi a b ha₀ hab hb₀ hw hc ?_
  intro η ε hη hε
  have hw' : b-a ≤ (1:ℝ)/100000000 := by norm_num at hw ⊢; exact hw
  filter_upwards [marked a b ha₀ hab hb₀ hw' η ε hη hε] with x hx
  dsimp only at hx ⊢
  intro w hwV hwOdd hf hg
  let Q := ((range (⌊x^L⌋₊+1)).biUnion Nat.primeFactors).erase 2
  have hno : 2 ∉ Q := by simp [Q]
  have hsub : ∀ n, w n ≠ 0 → n.primeFactors ⊆ Q := by
    intro n hn p hp
    refine mem_erase.mpr ⟨?_,mem_biUnion.mpr ⟨n,mem_range.mpr ?_,hp⟩⟩
    · rintro rfl
      exact hwOdd n hn hp
    · exact Nat.lt_succ_of_le (Nat.le_floor (hwV.2 n hn))
  have hnum : (5e-10:ℝ) = 1/2000000000 := by norm_num
  simp only [hnum] at hg
  exact hx w hwV ⟨Q,hno,hsub⟩ hf hg

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2
