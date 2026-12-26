import OMAReductions.R_Erdos470_erdos_470_parts_i_R2_H2_R2

/-! Two-prime completion. For a deficient core a with divisor sum s and
deficiency D, factor 2as - DE. A divisor x and its complementary divisor y
determine the only possible primes (x+s)/D and (y+s)/D for this pair.
Thus each core requires only a finite divisor search. -/
namespace OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R2_H2_R2

def H1 : Prop :=
  ∀ a p : ℕ, p.Prime → a.Coprime p →
    (∑ d ∈ (a*p).divisors, d) = (∑ d ∈ a.divisors, d) * (p+1)

def H2 : Prop :=
  ∃ a M E : ℕ,
    ((M=6 ∧ E=10) ∨ (M=78 ∧ E=14) ∨ (M=30 ∧ E=22) ∨ (M=210 ∧ E=26)) ∧
    a.Coprime M ∧
    let s := ∑ d ∈ a.divisors, d
    let D := 2*a - s
    let N := 2*a*s - D*E
    s < 2*a ∧ D*E < 2*a*s ∧
    ∃ x ∈ N.divisors,
      let y := N / x
      let p := (x+s) / D
      let q := (y+s) / D
      D ∣ x+s ∧ D ∣ y+s ∧ p.Prime ∧ q.Prime ∧
      a.Coprime p ∧ (a*p).Coprime q ∧ p.Coprime M ∧ q.Coprime M

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R2.H2 := by
  intro extend hit
  obtain ⟨a,M,E,pair,ha,h⟩ := hit
  let s := ∑ d ∈ a.divisors, d
  let D := 2*a - s
  let N := 2*a*s - D*E
  obtain ⟨hs,hn,x,hx,h⟩ := h
  let y := N / x
  let p := (x+s) / D
  let q := (y+s) / D
  obtain ⟨hp,hq,pp,pq,ap,aq,pm,qm⟩ := h
  refine ⟨a*p*q,M,E,pair,(ha.mul_left pm).mul_left qm,?_⟩
  rw [extend _ _ pq aq, extend _ _ pp ap]
  have hd : 0 < D := Nat.sub_pos_of_lt hs
  have da : D+s = 2*a := Nat.sub_add_cancel hs.le
  have dp : D*p = x+s := Nat.mul_div_cancel' hp
  have dq : D*q = y+s := Nat.mul_div_cancel' hq
  have fac : x*y + D*E = 2*a*s := by
    rw [show x*y = N from Nat.mul_div_cancel' (Nat.mem_divisors.mp hx).1]
    exact Nat.sub_add_cancel hn.le
  change s * (p+1) * (q+1) = 2*(a*p*q)+E
  apply Nat.eq_of_mul_eq_mul_left hd
  have aux : (D*p)*(D*q) + D*E = D*s*(p+q+1) := by
    calc
      _ = (x*y+D*E) + (x+y)*s + s*s := by rw [dp,dq]; ring
      _ = (D+s)*s + (x+y)*s + s*s := by rw [fac,da]
      _ = (x+s)*s + (y+s)*s + D*s := by ring
      _ = _ := by rw [← dp,← dq]; ring
  apply Nat.add_left_cancel (n := (D*p)*(D*q))
  calc
    _ = D*(D+s)*p*q + D*s*(p+q+1) := by ring
    _ = D*(2*a)*p*q + ((D*p)*(D*q) + D*E) := by rw [da,aux]
    _ = _ := by ring

end OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R2_H2_R2
