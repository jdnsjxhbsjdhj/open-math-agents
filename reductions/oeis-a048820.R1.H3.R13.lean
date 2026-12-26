import OMAReductions.R_oeis_a048820_R1

/-! A signed dyadic bisection retains a crossing using four integer registers. At every depth the other half is a separate interval. It suffices to certify that ordinary Farey subdivision eventually eliminates each discarded half. H2 checks the first 4096. H3 shows that two different crossings would leave one discarded half alive at every depth. The crossing formulation is due to @julianibarz. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R13
open Set OMA.S_oeis_a048820
def H1 : Prop := let G:ℤ×ℤ×ℤ×ℤ→ℤ:=fun v=>2*v.2.2.1-2*v.2.2.2+v.2.1-v.1
  let L:ℤ×ℤ×ℤ×ℤ→ℤ×ℤ×ℤ×ℤ:=fun v=> (v.1,v.1+v.2.1,2*v.2.2.1,-G v)
  let R:ℤ×ℤ×ℤ×ℤ→ℤ×ℤ×ℤ×ℤ:=fun v=> (v.1+v.2.1,v.2.1,G v,2*v.2.2.2)
  let next:=fun v=>if G v ≤ 0 then L v else R v
  let off:=fun v=>if G v ≤ 0 then R v else L v
  let state:ℕ→ℤ×ℤ×ℤ×ℤ:=Nat.rec (1237,697,607,302) (fun _ v=>next v)
  let ok:ℤ×ℤ×ℤ×ℤ→Bool:=fun v=>decide (v.2.2.1 ≤ v.1 ∧ v.2.2.2 ≤ v.2.1)
  let dead:ℕ→ℤ×ℤ×ℤ×ℤ→Bool:=Nat.rec (fun v=> !ok v) (fun _ prev v=> !ok v || (prev (L v) && prev (R v)))
  ∀ n:ℕ,4096 ≤ n → ∃ t:ℕ,dead t (off (state n))=true

def H2 : Prop := let G:ℤ×ℤ×ℤ×ℤ→ℤ:=fun v=>2*v.2.2.1-2*v.2.2.2+v.2.1-v.1
  let L:ℤ×ℤ×ℤ×ℤ→ℤ×ℤ×ℤ×ℤ:=fun v=> (v.1,v.1+v.2.1,2*v.2.2.1,-G v)
  let R:ℤ×ℤ×ℤ×ℤ→ℤ×ℤ×ℤ×ℤ:=fun v=> (v.1+v.2.1,v.2.1,G v,2*v.2.2.2)
  let next:=fun v=>if G v ≤ 0 then L v else R v
  let off:=fun v=>if G v ≤ 0 then R v else L v
  let state:ℕ→ℤ×ℤ×ℤ×ℤ:=Nat.rec (1237,697,607,302) (fun _ v=>next v)
  let ok:ℤ×ℤ×ℤ×ℤ→Bool:=fun v=>decide (v.2.2.1 ≤ v.1 ∧ v.2.2.2 ≤ v.2.1)
  let dead:ℕ→ℤ×ℤ×ℤ×ℤ→Bool:=Nat.rec (fun v=> !ok v) (fun _ prev v=> !ok v || (prev (L v) && prev (R v)))
  ∀ n:ℕ,n<4096 → dead 1 (off (state n))=true

def H3 : Prop := let G:ℤ×ℤ×ℤ×ℤ→ℤ:=fun v=>2*v.2.2.1-2*v.2.2.2+v.2.1-v.1
  let L:ℤ×ℤ×ℤ×ℤ→ℤ×ℤ×ℤ×ℤ:=fun v=> (v.1,v.1+v.2.1,2*v.2.2.1,-G v)
  let R:ℤ×ℤ×ℤ×ℤ→ℤ×ℤ×ℤ×ℤ:=fun v=> (v.1+v.2.1,v.2.1,G v,2*v.2.2.2)
  let next:=fun v=>if G v ≤ 0 then L v else R v
  let off:=fun v=>if G v ≤ 0 then R v else L v
  let state:ℕ→ℤ×ℤ×ℤ×ℤ:=Nat.rec (1237,697,607,302) (fun _ v=>next v)
  let ok:ℤ×ℤ×ℤ×ℤ→Bool:=fun v=>decide (v.2.2.1 ≤ v.1 ∧ v.2.2.2 ≤ v.2.1)
  let dead:ℕ→ℤ×ℤ×ℤ×ℤ→Bool:=Nat.rec (fun v=> !ok v) (fun _ prev v=> !ok v || (prev (L v) && prev (R v)))
  ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ s∈Ioo (0:ℝ) 1,f s=(4+s)/(12-5*s) →
  ∀ t∈Ioo (0:ℝ) 1,f t=(4+t)/(12-5*t) → s<t → ∃ n:ℕ,∀ d:ℕ,dead d (off (state n))=false

theorem main : H1 → H2 → H3 → OMA.R_oeis_a048820_R1.H3:=by
  intro later first obstruction f hf s hs fs t ht ft
  have no (a b:ℝ) (ha:a∈Ioo (0:ℝ) 1) (hb:b∈Ioo (0:ℝ) 1)
      (fa:f a=(4+a)/(12-5*a)) (fb:f b=(4+b)/(12-5*b)) (ab:a<b):False:=by
    obtain ⟨n,keep⟩:=obstruction f hf a ha fa b hb fb ab
    by_cases early:n<4096
    · exact Bool.noConfusion ((first n early).symm.trans (keep 1))
    · obtain ⟨d,stop⟩:=later n (by omega)
      exact Bool.noConfusion (stop.symm.trans (keep d))
  rcases lt_trichotomy s t with l|eq|r
  · exact (no s t hs ht fs ft l).elim
  · exact eq
  · exact (no t s ht hs ft fs r).elim
end OMA.R_oeis_a048820_R1_H3_R13
