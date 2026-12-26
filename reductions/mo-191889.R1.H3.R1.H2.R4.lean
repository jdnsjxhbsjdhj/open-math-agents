import OMAReductions.R_mo_191889_R1_H3_R1

/-! A possible squarefree part avoids every large product of three admissible primes in the bounded list. This exclusion also applies when the product is the entire squarefree part. The small products remain eligible for the four-factor case. Credit: @Oceanswave. -/
namespace OMA.R_mo_191889_R1_H3_R1_H2_R4
def H1 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 30071232849 → Squarefree b →
    (∀ p ∈ b.primeFactors, p % 8 = 1) → 337 ≤ k →
    (∀ p ∈ k.primeFactors, p % 8 = 1) → (29155558369 < b → k=337) →
    (b%16=1 ∧ (b^3*k^2)%5 ∈ [1,2] ∧ (b^3*k^2)%13 ∈ [1,2,3,4,5,6,9,10,12] ∧
      (b^3*k^2)%29 ∈ [1,2,3,7,8,10,11,12,14,15,16,17,18,19,20,21,23,24,25,26,27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a^2+d^2=c^2 ∧ a*d=4*(b:ℚ)) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x^4+y^4=b^3*k^2 → b^3*k^2 < 3088257489493360278725196965477359217 → (∀ a c d : ℕ, a.Prime → a%8=1 → c.Prime → c%8=1 → d.Prime → d%8=1 →
      a<c → c<d → d≤6569 → a*c*d*d≤30071232849 → 2*1325648472^2<(a*c*d)^3 → ¬a*c*d∣b) → False

def H2 : Prop := ∀ a c d : ℕ, a.Prime → a%8=1 → c.Prime → c%8=1 → d.Prime → d%8=1 →
      a<c → c<d → d≤6569 → a*c*d*d≤30071232849 → 2*1325648472^2<(a*c*d)^3 →
  ∀ b k x y : ℕ, a*c*d∣b → 0<x → x<y → y≤1325648472 → x.Coprime y →
    x^4+y^4=b^3*k^2 → x^4+y^4<3088257489493360278725196965477359217 → False

theorem main : H1 → H2 → OMA.R_mo_191889_R1_H3_R1.H2 := by
  intro restricted exclude b k x y lo hi sq bp hk kp tail filt triangle xp xy yp cop eq cap
  apply restricted b k x y lo hi sq bp hk kp tail filt triangle xp xy yp cop eq cap
  intro a c d ha am hc cm hd dm ac cd small fit large divides
  exact exclude a c d ha am hc cm hd dm ac cd small fit large b k x y divides xp xy yp cop eq (eq ▸ cap)
end OMA.R_mo_191889_R1_H3_R1_H2_R4
