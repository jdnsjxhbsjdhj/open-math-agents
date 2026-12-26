import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1
import Mathlib

open Real renaming eulerMascheroniConstant → γ
open _root_.Nat renaming Prime → Pr
open _root_.Nat renaming Coprime → O
open _root_.Nat renaming primeCounting → pc
open _root_.Nat renaming totient → φ
open _root_.Nat renaming primeFactors → pf
open Filter Finset Real
open scoped Classical BigOperators Topology Interval

open scoped Classical
open InversePhase renaming rowCost → ρ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1_H4_R1

private theorem half_pay {a b c d m:ℝ} (h:2*a+c≤2*b+d)(u:d≤2*m):
    a≤b-c/2+m := by linarith only [h,u]

def H1 : Prop :=
  ∀(Q P U W:Finset ℕ)(T:List (ℝ×ℝ))(G:(ℝ×ℝ)→Finset ℕ),W⊆U→(∀p∈U,Pr p)→
 let F(h:ℕ→ℝ):=∑q∈Q,T.foldr (fun p g n=>∑r∈G p,g (n*r)) h q
 let C (S:Finset ℕ)(k:ℕ):=F fun n=>∑p∈P with n*k∣p+2,if O ((p+2)/(n*k)) (S.prod id) then (1:ℝ) else 0
 let X:=F fun n=>∑p∈P with n∣p+2,let m:=(p+2)/n; if O m (W.prod id) then ((((U\W).filter fun q=>q∣m).card-2:ℕ):ℝ) else 0
 2*C U 1+(∑q∈U\W,C W q)≤2*C W 1+X

def H2 : Prop :=
 (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)≤N)→
  let A(b:Bool):ℝ:=if b then 0 else 2*exp γ;let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1))
 (let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s
  (∀ b s,1≤ s→0≤G b s)∧∃ C>0,∀ S:BoundingSieve,let P:=pf S.prodPrimes
  ∀ K:ℝ,2≤K→(∀ x y:ℝ,2≤x→x≤y→(∏ p∈P.filter (fun p:ℕ=>x≤↑p∧↑p<y),(1-S.nu p)⁻¹)≤log y/log x*(1+K/log x))→∀ D z:ℝ,1<z→z≤D→(∀ p∈P,↑p<z)→let t:=log ↑⌈D⌉₊;let s:=t/log z
  2≤ s→s^13≤t→exp 1≤t→∀ b:Bool,let V:=∏ p∈P,(1-S.nu p);let E:=exp (sqrt K)*t^(-(1/3:ℝ))
  |(∑ u∈P.powerset,(if ↑(u.prod id)<D∧(∀ p∈u,let v:=u.filter (p≤·);
  v.card%2=(if b then 1 else 0)→↑(v.prod id)*↑p^2<D)
  then (-1:ℝ)^u.card else 0)*∏ p∈u,S.nu p)-V|≤V*min (G b s+C*exp (-s)*E) (C*exp (-s)*(1+E)))→(∀ t<(1/2:ℝ),∀ A≥(1:ℝ),∃ c>(0:ℝ),∀ x≥(3:ℝ),(∑ q∈Icc 1 ⌊x^t⌋₊,⨆ a:(ZMod q)ˣ,|({p:ℕ|Pr p∧(p:ZMod q)=a∧p≤x}.ncard:ℝ)-(pc ⌊x⌋₊:ℝ)/φ q|)≤c*x/(log x)^A)→∀ a b:ℝ,2/7≤a→a<b→b≤1/3-1/50000→b-a≤1e-8→let d:=4/7-1/50000-b
  let J(x y:ℝ):=(Ioc ⌊x⌋₊ ⌊y⌋₊).filter Pr;let P x:=J x (2*x);let Q x:=J (x^a) (x^b)
  let L(T:List (ℝ×ℝ)):=d-(T.map Prod.snd).sum
  let A(T:List (ℝ×ℝ)):=T.length≤160∧1/(8*2^T.length)≤L T∧(∀ p∈T,1/2^170≤p.1∧p.1≤p.2∧p.2-p.1≤1/2^200)∧∀ S p R,T=S++(p::R)→2*p.2≤L S
  let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>Pr p∧2<p∧↑p<z
  let F(T:List (ℝ×ℝ))(x:ℝ)(h:ℕ→ℝ):=∑ q∈Q x,T.foldr (fun p g n=>∑ r∈B (x^p.2)\B (x^p.1),g (n*r)) h q
  let M (T:List (ℝ×ℝ))(x:ℝ):=4*(∏' p:ℕ,if Pr p∧2<p then (1:ℝ)-1/(↑p-1)^2 else 1)*(x/(log x)^2)/L T*F T x (fun q=>1/(q:ℝ))
  let V(t:ℝ):=exp (-γ)*(U ⌈t⌉₊ false t/t)
  ∀ T,∀ s S e:ℝ,A T→9/4≤ s→s≤S→S≤4→0<e→∀ᶠ x:ℝ in atTop,let w:=x^(L T/S);let z:=x^(L T/s);let H:=S/s
  let G (i:ℕ):=1+(H-1)*i/32
  let W:=B w
  (F T x fun n=>∑p∈P x with n∣p+2,let m:=(p+2)/n; if O m (W.prod id) then ((((B z\W).filter fun q=>q∣m).card-2:ℕ):ℝ) else 0)≤2*((S/(2*(6099979/10500000))*(∑ i∈range 32,V (9999/10000*((5/2*s-1)*H/G (i+1)-2))*(∫ v in G i..G (i+1),log v*log (H/v)/v^2))+e)*M T x)

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1.H4 := by
  classical
  intro finite paid hRows
  specialize paid hRows
  try dsimp only
  intro rr bv a b ha hab hb hn
  try dsimp only
  intro T s S e hT hs hsS hS he
  have hpa:=paid rr bv a b ha hab hb hn T s S e hT hs hsS hS he
  filter_upwards [hpa,eventually_ge_atTop (1:ℝ)] with x hpa hx
  let L:ℝ:=4/7-1/50000-b-(T.map Prod.snd).sum
  let w:=x^(L/S); let z:=x^(L/s)
  let B(v:ℝ):=(range (⌊v⌋₊+1)).filter fun p:ℕ=>Pr p∧2<p∧(p:ℝ)<v
  have hL:0≤L := le_trans (by positivity) hT.2.1
  have hsub:B w⊆B z := by
    have hwz:w≤z := Real.rpow_le_rpow_of_exponent_le hx
      (div_le_div_of_nonneg_left hL (by linarith only [hs]) hsS)
    intro p h
    rcases mem_filter.mp h with ⟨hr,hp,ho,hw⟩
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp hr)
      (Nat.succ_le_succ (Nat.floor_mono hwz))),hp,ho,hw.trans_le hwz⟩
  let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Pr
  let Q:=(Ioc ⌊x^a⌋₊ ⌊x^b⌋₊).filter Pr
  have hf:=finite Q P (B z) (B w) T (fun p=>B (x^p.2)\B (x^p.1)) hsub
    (fun p hp=>(mem_filter.mp hp).2.1)
  exact half_pay hf hpa

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1_H4_R1
