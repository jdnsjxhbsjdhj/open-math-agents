import OMAReductions.R_oeis_a048820_R1

/-! A persistent split must admit an exterior child at an actual two-interval frontier. The dyadic gap and both endpoint gaps give the exact last possible inward generation. The finite seed uses balanced products of the two Stern–Brocot matrices. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R3
open Set OMA.S_oeis_a048820

def H1 : Prop :=
  let rows : ℕ → List (ℤ × ℤ × ℤ × ℤ) := Nat.rec [(12,7,-4,-5)] fun _ xs =>
    (xs.flatMap fun (t,u,d,e) => [(t,t+u,2*d,2*(d+e)),(t+u,u,2*(d+e)+t+u,2*e+u)]).filter
      fun (t,_,d,e) => decide (e≤0 ∧ 0≤d+t)
  ∀ n : ℕ,n=1000000 → (rows n).length=1

def H2 : Prop :=
  let rows : ℕ → List (ℤ × ℤ × ℤ × ℤ) := Nat.rec [(12,7,-4,-5)] fun _ xs =>
    (xs.flatMap fun (t,u,d,e) => [(t,t+u,2*d,2*(d+e)),(t+u,u,2*(d+e)+t+u,2*e+u)]).filter
      fun (t,_,d,e) => decide (e≤0 ∧ 0≤d+t)
  ∀ f : ℝ → ℝ, IsMinkowskiQuestionMark f → ∀ x ∈ Ioo (0:ℝ) 1, f x=(4+x)/(12-5*x) →
    ∀ y ∈ Ioo (0:ℝ) 1, f y=(4+y)/(12-5*y) → x≠y → ∀ base : ℕ, base=1000000 → (rows base).length=1 →
    ∃ n ≥ 1000000, ∃ t u d e : ℤ, rows n=[(t,u,d,e)] ∧
    (∀ m : ℕ, n < m → (rows m).length≠1) ∧
    let l:=2*d+t
    let r:=2*e+u
    let g:=l+r
    let s:=t+u
    let last:=min (if 0<g then ((-r)/g).toNat else (l/(-g)).toNat) (Nat.log2 (s.toNat/g.natAbs))
    ∃ k ≤ last, rows (n+1+k)=[(t+k*s,s,2^k*(l+k*g)-(t+k*s),2^k*g-s),(s,u+k*s,2^k*g,2^k*(r+k*g))] ∧ (((2:ℤ)^k*(l+(k+1)*g) ≤ t+(k+1)*s ∧ t+k*s ≤ 2*2^k*(l+k*g)) ∨
      (2*2^k*(r+k*g) ≤ -(u+k*s) ∧ -(u+(k+1)*s) ≤ 2^k*(r+(k+1)*g)))

def H3 : Prop :=
  let rows : ℕ → List (ℤ × ℤ × ℤ × ℤ) := Nat.rec [(12,7,-4,-5)] fun _ xs =>
    (xs.flatMap fun (t,u,d,e) => [(t,t+u,2*d,2*(d+e)),(t+u,u,2*(d+e)+t+u,2*e+u)]).filter
      fun (t,_,d,e) => decide (e≤0 ∧ 0≤d+t)
  ∀ n : ℕ,1000000 ≤ n → ∀ t u d e : ℤ, rows n=[(t,u,d,e)] →
    let l:=2*d+t
    let r:=2*e+u
    let g:=l+r
    let s:=t+u
    let last:=min (if 0<g then ((-r)/g).toNat else (l/(-g)).toNat) (Nat.log2 (s.toNat/g.natAbs))
    ∀ k ≤ last, rows (n+1+k)=[(t+k*s,s,2^k*(l+k*g)-(t+k*s),2^k*g-s),(s,u+k*s,2^k*g,2^k*(r+k*g))] → (((2:ℤ)^k*(l+(k+1)*g) ≤ t+(k+1)*s ∧ t+k*s ≤ 2*2^k*(l+k*g)) ∨
      (2*2^k*(r+k*g) ≤ -(u+k*s) ∧ -(u+(k+1)*s) ≤ 2^k*(r+(k+1)*g))) → ∃ m : ℕ, n < m ∧ (rows m).length=1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a048820_R1.H3 := by
  intro seed obstruction recover f hf x hx cx y hy cy
  by_contra ne
  obtain ⟨n,lo,t,u,d,e,one,never,k,limit,pair,outer⟩ := obstruction f hf x hx cx y hy cy ne 1000000 rfl (seed 1000000 rfl)
  obtain ⟨m,later,single⟩ := recover n lo t u d e one k limit pair outer
  exact never m later single
end OMA.R_oeis_a048820_R1_H3_R3
