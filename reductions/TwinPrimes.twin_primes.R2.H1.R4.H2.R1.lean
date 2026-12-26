import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4
import Mathlib

/-! Joint distribution at the small, two-factor and three-factor levels.
For the two-factor weights the lower short-axis range is treated by adjoining
the unit weight in the third slot. The support of the original weight is unchanged. -/
open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped Interval
open scoped Classical
open InversePhase renaming rowCost → ρ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1


private theorem lift_supported {x D L : ℝ} (hx : 1 ≤ x) (hd : D ≤ L)
    {f : ArithmeticFunction ℝ} (hf : ∀ d, f d ≠ 0 → (d:ℝ) ≤ x^D) (F : ℕ → ℝ) :
    ∑ d ∈ Icc 1 ⌊x^D⌋₊, f d * F d = ∑ d ∈ Icc 1 ⌊x^L⌋₊, f d * F d := by
  refine sum_subset (Icc_subset_Icc le_rfl (Nat.floor_mono
    (rpow_le_rpow_of_exponent_le hx hd))) ?_
  intro d h hnot
  have hz : f d = 0 := by
    by_contra hn
    exact hnot (mem_Icc.mpr ⟨(mem_Icc.mp h).1,Nat.le_floor (hf d hn)⟩)
  rw [hz,zero_mul]

private theorem unit_weight (x : ℝ) :
    (∀ n, |(1:ArithmeticFunction ℝ) n| ≤ 1) ∧
    ∀ n, (1:ArithmeticFunction ℝ) n ≠ 0 → (n:ℝ) ≤ x^(0:ℝ) := by
  constructor
  · intro n
    simp only [ArithmeticFunction.one_apply]
    split_ifs <;> norm_num
  intro n hn
  simp only [ArithmeticFunction.one_apply] at hn
  by_cases h : n=1
  · simp [h]
  · simp [h] at hn

def H1 : Prop :=
  (∀ t : ℝ, t < 1/2 → ∀ A : ℝ, 1 ≤ A → ∃ C > (0:ℝ), ∀ {X : ℝ}, 3 ≤ X →
    (∑ q ∈ Icc 1 ⌊X^t⌋₊, ⨆ a : (ZMod q)ˣ, ⨆ y : Fin (⌊X⌋₊+1),
      |(∑ n ∈ Icc 1 y.val, if (a:ZMod q)=(n:ZMod q) then ArithmeticFunction.vonMangoldt n else 0) -
        (∑ n ∈ Icc 1 y.val, ArithmeticFunction.vonMangoldt n)/(q.totient:ℝ)|) ≤
      C*(X/(log X)^A)) →
  (∀ t<(1/2:ℝ),∀ A≥(1:ℝ),∃ c>(0:ℝ),∀ x≥(3:ℝ),
   (∑ q∈Icc 1 ⌊x^t⌋₊,⨆ a:(ZMod q)ˣ,
     |({p:ℕ|p.Prime∧(p:ZMod q)=a∧p≤x}.ncard:ℝ)-(Nat.primeCounting ⌊x⌋₊:ℝ)/q.totient|)≤c*x/(log x)^A) ∧
  (let A:=ArithmeticFunction ℝ
  let t:ℝ:=499999/1000000
  ∀ r>(0:ℝ),∀ᶠ x:ℝ in atTop,∀ w:A,(∀ n,|w n|≤1)→
  let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
  |∑ d∈(Icc 1 ⌊x^t⌋₊).filter (fun d=>d.Coprime 2),
  w d*((∑ p∈P,if (p+2)%d=0 then (1:ℝ) else 0)-P.card/(d.totient:ℝ))|≤r*(x/(log x)^2))

def H2 : Prop :=
  (∀ t<(1/2:ℝ),∀ A≥(1:ℝ),∃ c>(0:ℝ),∀ x≥(3:ℝ),
   (∑ q∈Icc 1 ⌊x^t⌋₊,⨆ a:(ZMod q)ˣ,
     |({p:ℕ|p.Prime∧(p:ZMod q)=a∧p≤x}.ncard:ℝ)-(Nat.primeCounting ⌊x⌋₊:ℝ)/q.totient|)≤c*x/(log x)^A) →
  let A:=ArithmeticFunction ℝ
  let e:ℝ:=1/1000000
  ∀ t:ℝ,1/2≤t→t≤8/13→∃ K>(0:ℝ),∀ᶠ x:ℝ in atTop,∀ w:A,(∀ n,|w n|≤1)→
  ∀ ν:ℝ,1/1000≤ν→ν≤3/7-1/40000→
  (∀ d:ℝ,0<d→d≤e→∃ m:ℝ,
   let l:=ν-d
   let r:=t-l-m
   let v:=ν+r+m
   let S(f:A)(a:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤x^a
   1/9≤ m∧m≤2/7∧0≤r∧l+r≤4/9∧2*v-m≤1-1/30000∧2*v+3*m≤2-1/30000∧
   23*v+8*m≤16-1/2500∧23*v+16*m≤18-1/2500∧∃ f g h,S f l∧S g m∧S h r∧w=f*g*h)→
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
  let F(m n:ℕ):=W true m*W false n
  |∑ d∈Icc 1 ⌊x^t⌋₊,w d*(if Int.gcd (-2) d=1 then
   (∑ m∈T,∑ n∈N,if Int.ModEq d ((m:ℤ)*n) (-2) then F m n else 0)-
   (∑ m∈T,∑ n∈N,if (m*n).Coprime d then F m n else 0)/(d.totient:ℝ) else 0)|≤K*x/(log x)^906694364710971881030211

def H3 : Prop :=
  (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)≤N)→
  (∀ t<(1/2:ℝ),∀ A≥(1:ℝ),∃ c>(0:ℝ),∀ x≥(3:ℝ),
   (∑ q∈Icc 1 ⌊x^t⌋₊,⨆ a:(ZMod q)ˣ,
     |({p:ℕ|p.Prime∧(p:ZMod q)=a∧p≤x}.ncard:ℝ)-(Nat.primeCounting ⌊x⌋₊:ℝ)/q.totient|)≤c*x/(log x)^A) →
  let A:=ArithmeticFunction ℝ
  let B(w:A):=∀ n,|w n|≤1
  let e:ℝ:=1/1000000
  let t:ℝ:=4/7-1/50000
  ∀ η>(0:ℝ),∃ K>(0:ℝ),∀ᶠ x:ℝ in atTop,
  let V(f:A)(a:ℝ):=B f∧∀ n,f n≠0→(n:ℝ)≤x^a
  ∀ w:A,V w t→(∀ a d:ℝ,1/3-e≤a→a≤1/2+e→0≤d→d≤e→
  ∃ f g,V f (a-d)∧V g (t-a+d+1/2000000000)∧
  (∀ n,g n≠0→∀ p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)→
  ∀ ν:ℝ,3/7-1/40000≤ν→ν≤1/2→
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
  let F(m n:ℕ):=W true m*W false n
  |∑ d∈Icc 1 ⌊x^t⌋₊,w d*(if Int.gcd (-2) d=1 then
   (∑ m∈T,∑ n∈N,if Int.ModEq d ((m:ℤ)*n) (-2) then F m n else 0)-
   (∑ m∈T,∑ n∈N,if (m*n).Coprime d then F m n else 0)/(d.totient:ℝ) else 0)|≤K*x/(log x)^906694364710971881030211

def H4 : Prop :=
  (∃ M K:ℝ,0<K∧∀ n:ℕ,2≤n→
    let P:=(Ioc 0 n).filter Nat.Prime
    |(∑ p∈P,(1:ℝ)/p)-(log (log n)+M)|≤K/log n∧
    ∃ E:ℝ,|E|≤K/log n∧(∏ p∈P,(1-(1:ℝ)/p))=exp (-eulerMascheroniConstant)*exp E/log n) →
  let A:=ArithmeticFunction ℝ
  ∀ K:ℝ,0≤K→∀ r>(0:ℝ),∀ᶠ x:ℝ in atTop,∀ t:ℝ,t≤8/13→∀ w:A,(∀ n,|w n|≤1)→
  ∀ b:Bool,(∀ ν:ℝ,(if b then 1/1000 else 1/3-1/1000000)≤ν→
  ν≤(if b then 1/3+1/1000000 else 1/2)→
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
  let F(m n:ℕ):=W true m*W false n
  |∑ d∈Icc 1 ⌊x^t⌋₊,w d*(if Int.gcd (-2) d=1 then
   (∑ m∈T,∑ n∈N,if Int.ModEq d ((m:ℤ)*n) (-2) then F m n else 0)-
   (∑ m∈T,∑ n∈N,if (m*n).Coprime d then F m n else 0)/(d.totient:ℝ) else 0)|≤K*x/(log x)^906694364710971881030211)→
  let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
  |∑ d∈(Icc 1 ⌊x^t⌋₊).filter (fun d=>d.Coprime 2),
  w d*((∑ p∈P,if (p+2)%d=0 then (1:ℝ) else 0)-P.card/(d.totient:ℝ))|≤r*(x/(log x)^2)

section
set_option maxRecDepth 4500 in
set_option maxHeartbeats 6500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4.H2 := by
  intro conversion three two recover hRows
  specialize two hRows
  intro bv hm
  obtain ⟨hp,low⟩ := conversion bv
  refine ⟨hp,?_⟩
  have h₂ := two hp
  have h₃ := three hp
  have h₄ := recover hm
  dsimp only
  intro t ht η hη r hr
  let θ : ℝ := 4/7-1/50000
  let p : ℝ := 1/2000000000
  obtain ⟨C,hC,hc⟩ := h₂ η hη
  obtain ⟨K,hK,hk⟩ := h₃ (θ+p) (by norm_num [θ,p]) (by norm_num [θ,p])
  obtain ⟨J,hJ,hj⟩ := h₃ (max t (1/2)) (le_max_right _ _) (max_le ht (by norm_num))
  filter_upwards [hc,hk,hj,h₄ (C+K) (by positivity) r hr,h₄ J hJ.le r hr,
    low r hr,eventually_gt_atTop (1:ℝ)] with x hc hk hj hpair htriple hlo hx
  intro w hw hcases
  have hx₀ := zero_lt_one.trans hx
  have hl := log_pos hx
  rcases hcases with he | ⟨he,hs,hf⟩ | ⟨ht',hf⟩
  · subst t
    exact hlo w hw
  · subst t
    refine hpair θ (by norm_num [θ]) w hw false ?_
    intro ν hν hν'
    change 1/3-1/1000000 ≤ ν at hν
    change ν ≤ 1/2 at hν'
    have mono {Z : ℝ} (hz : Z ≤ C+K) :
        Z*x/(log x)^906694364710971881030211 ≤ (C+K)*x/(log x)^906694364710971881030211 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hz hx₀.le) (by positivity)
    rcases le_total (3/7-1/40000:ℝ) ν with hi | lo
    · have hb := hc w hs hf ν hi hν'
      intro z P y μ R j b ls T hbox hn hT
      exact (hb j b ls T hbox hn hT).trans (mono (by linarith only [hK]))
    have hb := hk w hw ν (by linarith only [hν]) lo
    have hsplit : ∀ d:ℝ,0<d→d≤1/1000000→∃ m:ℝ,
        let l:=ν-d
        let v:=θ+p-l-m
        let u:=ν+v+m
        let V(f:ArithmeticFunction ℝ)(a:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤x^a
        1/9≤ m∧m≤2/7∧0≤v∧l+v≤4/9∧2*u-m≤1-1/30000∧2*u+3*m≤2-1/30000∧
        23*u+8*m≤16-1/2500∧23*u+16*m≤18-1/2500∧∃ f g h,V f l∧V g m∧V h v∧w=f*g*h := by
      intro d hd hd'
      obtain ⟨f,g,hf',hg,_,he⟩ := hf ν d hν (by linarith only [hν']) hd.le hd'
      refine ⟨θ-ν+d+p,?_⟩
      dsimp only
      rw [show θ+p-(ν-d)-(θ-ν+d+p)=0 by ring]
      refine ⟨?_,?_,le_rfl,?_,?_,?_,?_,?_,f,g,1,hf',hg,unit_weight x,by rw [mul_one,he]⟩ <;>
        (try unfold θ p) <;> linarith only [hν,lo,hd,hd']
    intro z P y μ R j b ls T hbox hn hT F W N F'
    rw [lift_supported hx.le (show θ ≤ θ+p by unfold p; linarith) hs.2]
    exact (hb hsplit j b ls T hbox hn hT).trans (mono (by linarith only [hC]))
  · rw [max_eq_left ht'] at hj
    refine htriple t ht w hw true ?_
    intro ν hν hν'
    change 1/1000 ≤ ν at hν
    change ν ≤ 1/3+1/1000000 at hν'
    refine hj w hw ν hν (by linarith only [hν']) ?_
    intro d hd hd'
    obtain ⟨m,hm,hm',hr,houter,hdg,hst,hsh,hra,f,g,h,hf',hg,hh,he⟩ :=
      hf ν d hd hd' (by linarith only [hν,hd']) hν'
    refine ⟨m,?_⟩
    dsimp only
    rw [show t-(ν-d)-m=t-m-(ν-d) by ring,
        show ν+(t-m-(ν-d))+m=t+d by ring]
    exact ⟨hm,hm',hr,by linarith only [houter],hdg,hst,hsh,hra,f,g,h,hf',hg,hh,he⟩

end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1
