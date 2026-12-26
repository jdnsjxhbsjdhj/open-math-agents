import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1
import Mathlib

/-! Third-order factorization. The four estimates concern the ordered coefficients,
the signed dispersion inequality, its coprime oscillatory term, and dyadic summation.
The fixed exponent is the loss of the order-six dissection at output exponent three. -/
open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1

def H1 : Prop :=
  (∀ t<(1/2:ℝ),∀ A≥(1:ℝ),∃ c>(0:ℝ),∀ x≥(3:ℝ),
   (∑ q∈Icc 1 ⌊x^t⌋₊,⨆ a:(ZMod q)ˣ,
     |({p:ℕ|p.Prime∧(p:ZMod q)=a∧p≤x}.ncard:ℝ)-(Nat.primeCounting ⌊x⌋₊:ℝ)/q.totient|)≤c*x/(log x)^A) →
  let A:=ArithmeticFunction ℝ
  ∀ B:ℕ,∀ᶠ x:ℝ in atTop,∀ ν:ℝ,1/1000≤ν→ν≤1/2→
  let z:=x^(1/log (log x))
  let P:=∏ p∈((range (⌊z⌋₊+1)).filter Nat.Prime).filter (fun p:ℕ=>(p:ℝ)<z),p
  let y:=⌊(2*x)^(1/6:ℝ)⌋₊
  let μ:A:=⟨fun n=>if n≤y then (ArithmeticFunction.moebius:A) n else 0,by simp⟩
  let R(f:ArithmeticFunction ℝ)(b:Finset ℕ):A:=⟨fun n=>if n∈b∧n.Coprime P then f n else 0,by split_ifs <;> first | rfl | exact ArithmeticFunction.map_zero⟩
  ∀ (j:Fin 6) (b:List (Finset ℕ)) (l:List Bool) (T:Finset ℕ),
  (∀ B∈b,∃ i k,B=Ioc i k)→l.length=2*(j.val+1)→
  (∀ m∈T,x^(1-ν)≤(m:ℝ)∧(m:ℝ)≤2*x^(1-ν)∧m.Coprime P)→
  let F:=List.replicate (j.val+1) μ++List.replicate j.val (ζ:A)++[ArithmeticFunction.log]
  let W(c:Bool):=((((F.zipWith R b).zip l).filter (fun p=>p.2==c)).map Prod.fst).prod
  let N:=(Icc 1 ⌊2*x^ν⌋₊).filter (fun n:ℕ=>x^ν<(n:ℝ)∧(n:ℝ)≤2*x^ν∧n.Coprime P)
  let Y:=3^12*(log x)^36
  (∀ m∈T,|W true m|≤Y)∧(∀ n∈N,|W false n|≤Y)∧
  ∀ q:ℕ,0<q→(q:ℝ)≤(log x)^B→∀ χ:DirichletCharacter ℂ q,χ≠1→
   ‖∑ n∈N,(W false n:ℂ)*χ (n:ZMod q)‖≤x^ν/(log x)^(2*B+1)

def H2 : Prop :=
  ∀ A:ℕ,∃ B:ℕ,∃ C>(0:ℝ),∀ᶠ x:ℝ in atTop,∀ ν W:ℝ,1/1000≤ν→ν≤1/2→1≤W→
  let z:=x^(1/log (log x))
  let P:=∏ p∈((range (⌊z⌋₊+1)).filter Nat.Prime).filter (fun p:ℕ=>(p:ℝ)<z),p
  let N:=(Icc 1 ⌊2*x^ν⌋₊).filter (fun n:ℕ=>x^ν<(n:ℝ)∧(n:ℝ)≤2*x^ν∧n.Coprime P)
  ∀ (Q:ℕ) (I V T:Finset ℕ) (f ρ α β:ℕ→ℝ),1≤Q→(Q:ℝ)≤x^(ν-1/1000000)→
  (∀ i∈I,0< i∧(Q:ℝ)*i≤x^(1-ν-1/1000000)∧|f i|≤ i.divisors.card)→
  V⊆Icc Q (2*Q)→(∀ q∈V,∀ i∈I,Int.gcd (-2) (q*i)=1)→(∀ q∈V,|ρ q|≤1)→
  (∀ m∈T,x^(1-ν)≤(m:ℝ)∧(m:ℝ)≤2*x^(1-ν))→
  (∀ m∈T,|α m|≤W)→(∀ n∈N,|β n|≤W)→
  (∀ q:ℕ,0<q→(q:ℝ)≤(log x)^B→∀ χ:DirichletCharacter ℂ q,χ≠1→
   ‖∑ n∈N,(β n:ℂ)*χ (n:ZMod q)‖≤x^ν/(log x)^(2*B+1))→
  let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
  let c:=(𝓕 (fun y:ℝ=>(b y:ℂ)) 0).re
  let M:=x^(1-ν)
  let E(d e n k:ℕ):=if (n≠k∧n.Coprime k)∧n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k then
     (∑ m∈Icc 0 ⌈3*M⌉₊,if Int.ModEq d ((m:ℤ)*n) (-2)∧Int.ModEq e ((m:ℤ)*k) (-2)
       then b (m/M) else 0)-M/(d.lcm e:ℝ)*c else 0
  (∑ q∈V,∑ i∈I,∑ j∈I,∑ n∈N,∑ k∈N,β n*β k*f i*f j*E (q*i) (q*j) n k)≤
    W^2*(x*x^ν/Q/(log x)^(2*A))→
  let D(d:ℕ):=(∑ m∈T,∑ n∈N,if Int.ModEq d ((m:ℤ)*n) (-2) then α m*β n else 0)-
   (∑ m∈T,∑ n∈N,if (m*n).Coprime d then α m*β n else 0)/(d.totient:ℝ)
  |∑ q∈V,ρ q*∑ d∈(I.image (q*·)).filter (fun d:ℕ=>Int.gcd (-2) d=1),f (d/q)*D d|≤C*W^2*x/(log x)^A

def H3 : Prop :=
  ∀ D:ℕ,∀ᶠ x:ℝ in atTop,∀ t ν m W:ℝ,1/1000≤ν→ν≤1/2→
  let l:=ν-1/1000000
  let r:=t-l-m
  let v:=ν+r+m
  1/9≤ m→m≤2/7→0≤r→l+r≤4/9→
  2*v-m≤1-1/30000→2*v+3*m≤2-1/30000→
  23*v+8*m≤16-1/2500→23*v+16*m≤18-1/2500→
  ∀ (Q:ℕ) (R U:ℝ) (V A S:Finset ℕ),
  1≤Q→0<R→0<U→(Q:ℝ)≤x^l→R≤x^r→U≤x^m→V⊆Icc Q (2*Q)→
  (∀ q∈V,q.Coprime 2)→
  (∀ i∈A,i.Coprime 2∧R≤ i∧(i:ℝ)≤2*R∧(i:ℝ)≤x^r)→
  (∀ i∈S,i.Coprime 2∧U≤ i∧(i:ℝ)≤3/2*U∧(i:ℝ)≤x^m)→
  let z:=x^(1/log (log x))
  let P:=∏ p∈((range (⌊z⌋₊+1)).filter Nat.Prime).filter (fun p:ℕ=>(p:ℝ)<z),p
  let N:=(Icc 1 ⌊2*x^ν⌋₊).filter (fun n:ℕ=>x^ν<(n:ℝ)∧(n:ℝ)≤2*x^ν∧n.Coprime P)
  ∀ β g h:ℕ→ℝ,0<W→(∀ i∈N,|β i|≤W)→(∀ i∈A,|g i|≤1)→(∀ i∈S,|h i|≤1)→
  let F(p:ℕ×ℕ):=p.1*p.2
  let I:=(A ×ˢ S).image F
  let f(i:ℕ):=∑ p∈(A ×ˢ S).filter (fun p=>F p=i),g p.1*h p.2
  let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
  let c:=(𝓕 (fun y:ℝ=>(b y:ℂ)) 0).re
  let M:=x^(1-ν)
  let E(d e n k:ℕ):=if (n≠k∧n.Coprime k)∧n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k then
     (∑ m∈Icc 0 ⌈3*M⌉₊,if Int.ModEq d ((m:ℤ)*n) (-2)∧Int.ModEq e ((m:ℤ)*k) (-2)
       then b (m/M) else 0)-M/(d.lcm e:ℝ)*c else 0
  (∑ q∈V,∑ i∈I,∑ j∈I,∑ n∈N,∑ k∈N,β n*β k*f i*f j*E (q*i) (q*j) n k)≤
    W^2*(x*x^ν/Q/(log x)^D)

def H4 : Prop :=
  ∃ C>(0:ℝ),∀ x t ν m K:ℝ,1<x→1≤log x→1/1000≤ν→0≤K→
  let l:=ν-1/1000000
  let r:=t-l-m
  let v:=ν+r+m
  1/9≤ m→m≤2/7→0≤r→l+r≤4/9→
  2*v-m≤1-1/30000→2*v+3*m≤2-1/30000→
  23*v+8*m≤16-1/2500→23*v+16*m≤18-1/2500→
  ∀ ρ g h:ArithmeticFunction ℝ,
  (∀ n,ρ n≠0→(n:ℝ)≤x^l)→(∀ n,g n≠0→(n:ℝ)≤x^r)→(∀ n,h n≠0→(n:ℝ)≤x^m)→
  (∀ n,|g n|≤1)→(∀ n,|h n|≤1)→
  ∀ (T N:Finset ℕ) (α β:ℕ→ℝ),
  let D(d:ℕ):=(∑ m∈T,∑ n∈N,if Int.ModEq d ((m:ℤ)*n) (-2) then α m*β n else 0)-
   (∑ m∈T,∑ n∈N,if (m*n).Coprime d then α m*β n else 0)/(d.totient:ℝ)
  (∀ (Q:ℕ) (R U:ℝ) (V A S:Finset ℕ),
  1≤Q→0<R→0<U→(Q:ℝ)≤x^l→R≤x^r→U≤x^m→V⊆Icc Q (2*Q)→
  (∀ q∈V,q.Coprime 2)→
  (∀ i∈A,i.Coprime 2∧R≤ i∧(i:ℝ)≤2*R∧(i:ℝ)≤x^r)→
  (∀ i∈S,i.Coprime 2∧U≤ i∧(i:ℝ)≤3/2*U∧(i:ℝ)≤x^m)→
  let F(p:ℕ×ℕ):=p.1*p.2
  let I:=(A ×ˢ S).image F
  let f(i:ℕ):=∑ p∈(A ×ˢ S).filter (fun p=>F p=i),g p.1*h p.2
  (∀ i∈I,0< i∧(Q:ℝ)*i≤x^(1-ν-1/1000000)∧|f i|≤ i.divisors.card)→
  (∀ q∈V,∀ i∈I,Int.gcd (-2) (q*i)=1)→
  |∑ q∈V,ρ q*∑ d∈(I.image (q*·)).filter (fun d:ℕ=>Int.gcd (-2) d=1),f (d/q)*D d|≤K)→
  |∑ d∈Icc 1 ⌊x^t⌋₊,(ρ*h*g) d*(if Int.gcd (-2) d=1 then D d else 0)|≤C*(log x)^3*K


section
set_option maxRecDepth 4500 in
set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1.H2 := by
  intro axes signed separated summation bv
  obtain ⟨B,C,hC,hs⟩ := signed (906694364710971881030211+75)
  obtain ⟨J,hJ,hj⟩ := summation
  have ha := axes bv B
  have he := separated (2*(906694364710971881030211+75))
  dsimp only
  intro t _ _
  refine ⟨J*C*3^24,by positivity,?_⟩
  filter_upwards [ha,hs,he,eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1] with x ha hs he hx hl
  intro w _ ν hv hv' hw
  have hν : ν ≤ 1/2 := hv'.trans (by norm_num)
  have hw' := hw (1/1000000) (by norm_num) le_rfl
  obtain ⟨m,hm,hm',hr,ho,hd,ht,hs₀,hr₀,ρ,h,g,hρ,hh,hg,rfl⟩ := hw'
  intro j b l T hb hlab hT
  have hx₀ := zero_lt_one.trans hx
  have hl₀ := zero_lt_one.trans_le hl
  have hW : (1:ℝ) ≤ 3^12*(log x)^36 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hl)
  obtain ⟨hα,hβ,hχ⟩ := ha ν hv hν j b l T hb hlab hT
  let K := C*(3^12*(log x)^36)^2*x/(log x)^(906694364710971881030211+75:ℕ)
  have hK : 0 ≤ K := by unfold K; positivity
  refine le_trans (hj x t ν m K hx hl hv hK hm hm' hr ho hd ht hs₀ hr₀
    ρ g h hρ.2 hg.2 hh.2 hg.1 hh.1 T _ _ _ ?_) ?_
  · intro Q R U V A S hQ hR hU hQ' hR' hU' hV hVo hA hS F I f hi hred
    have hb₁ := he t ν m (3^12*(log x)^36) hv hν hm hm' hr ho hd ht hs₀ hr₀
      Q R U V A S hQ hR hU hQ' hR' hU' hV hVo hA hS _ g h (zero_lt_one.trans_le hW)
      hβ (fun n _ => hg.1 n) (fun n _ => hh.1 n)
    exact hs ν _ hv hν hW Q I V T f ρ _ _ hQ hQ' hi hV hred (fun q _ => hρ.1 q)
      (fun m h => ⟨(hT m h).1,(hT m h).2.1⟩) hα hβ hχ hb₁
  · unfold K
    rw [pow_add (log x) 906694364710971881030211 75]
    field_simp
    exact le_rfl

end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1
