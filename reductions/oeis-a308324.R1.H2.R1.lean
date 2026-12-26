import OMAReductions.R_oeis_a308324_R1
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BennettLift

theorem lift_pos {P Q A : Int} (hq : 0 < Q) (he : P = A*Q + 1)
    (hd : Q^2 ∣ P^3-P+Q) : Q ∣ 2*A+1 := by
  rcases hd with ⟨B, hB⟩
  have hx : Q * (2*A+1) = Q * (Q*(B - (A^3*Q+3*A^2))) := by
    rw [he] at hB
    linear_combination hB
  have hc := mul_left_cancel₀ (ne_of_gt hq) hx
  exact ⟨_, hc⟩

theorem lift_neg {P Q A : Int} (hq : 0 < Q) (he : P = A*Q - 1)
    (hd : Q^2 ∣ P^3-P+Q) : Q ∣ 2*A+1 := by
  rcases hd with ⟨B, hB⟩
  have hx : Q * (2*A+1) = Q * (Q*(B - (A^3*Q-3*A^2))) := by
    rw [he] at hB
    linear_combination hB
  have hc := mul_left_cancel₀ (ne_of_gt hq) hx
  exact ⟨_, hc⟩

theorem cubic_gap {p q l : Nat} (hpq : q < p) (hq : q.Prime) (hl : 2 ≤ l)
    (hd : q ∣ p^2-1) (he : p^3 = q^l + (p-q)) :
    (q : Int)^2 - (q : Int) - 2 ≤ 2 * (p : Int) ∧
      ((q : Int)^2 ∣ 2*(p : Int)+q-2 ∨ (q : Int)^2 ∣ 2*(p : Int)+q+2) := by
  have hqpos : 0 < (q : Int) := by exact_mod_cast hq.pos
  have hp1 : 1 ≤ p := by have := hq.two_le; omega
  have hfact : p^2-1 = (p-1)*(p+1) := by
    have e : p = (p-1)+1 := by omega
    calc p^2-1 = ((p-1)+1)^2-1 := by rw [← e]
      _ = (p-1)*(p+1) := by
        rw [show p+1=(p-1)+2 by omega]
        rw [show ((p-1)+1)^2 = (p-1)*((p-1)+2)+1 by ring]
        omega
  have hcase : q ∣ p-1 ∨ q ∣ p+1 := hq.dvd_mul.mp (hfact ▸ hd)
  have hd2 : (q : Int)^2 ∣ (p : Int)^3-(p : Int)+q := by
    have e : q^l + (p-q) + q = q^l+p := by omega
    have ee : p^3 + q = q^l + p := by omega
    have ez : (p : Int)^3 + q = (q : Int)^l + p := by exact_mod_cast ee
    have eeq : (p : Int)^3 - p + q = (q : Int)^l := by omega
    rw [eeq, show l = 2 + (l-2) by omega, pow_add]
    exact dvd_mul_right _ _
  rcases hcase with h | h
  · rcases h with ⟨a, ha⟩
    have heq : p = q*a+1 := by omega
    have heqZ : (p : Int) = (a : Int)*(q : Int)+1 := by
      exact_mod_cast (heq.trans (by rw [Nat.mul_comm q a]))
    have dd := lift_pos hqpos heqZ hd2
    have hle := Int.le_of_dvd (show 0 < 2*(a : Int)+1 by omega) dd
    have hprod := mul_le_mul_of_nonneg_right hle hqpos.le
    refine ⟨?_, Or.inl ?_⟩
    · nlinarith only [heqZ,hprod,hqpos]
    · rcases dd with ⟨b,hb⟩
      refine ⟨b, ?_⟩
      linear_combination 2*heqZ+(q : Int)*hb
  · rcases h with ⟨a, ha⟩
    have heqZ : (p : Int)+1 = (q : Int)*(a : Int) := by exact_mod_cast ha
    have e : (p : Int) = (a : Int)*(q : Int)-1 := by rw [mul_comm]; omega
    have dd := lift_neg hqpos e hd2
    have hle := Int.le_of_dvd (show 0 < 2*(a : Int)+1 by omega) dd
    have hprod := mul_le_mul_of_nonneg_right hle hqpos.le
    refine ⟨?_, Or.inr ?_⟩
    · nlinarith only [e,hprod]
    · rcases dd with ⟨b,hb⟩
      refine ⟨b, ?_⟩
      linear_combination 2*e+(q : Int)*hb

theorem no_short_large {p q l : Nat} (hpq : q < p) (hq : q.Prime)
    (h19 : 19 ≤ q) (hl : 2 ≤ l) (hl5 : l ≤ 5)
    (hd : q ∣ p^2-1) (he : p^3 = q^l + (p-q)) : False := by
  have hgap := (cubic_gap hpq hq hl hd he).1
  let P : Int := p
  let Q : Int := q
  have hQ19 : 19 ≤ Q := by dsimp [Q]; exact_mod_cast h19
  have hP3 : 3 ≤ P := by dsimp [P]; exact_mod_cast (show 3 ≤ p by omega)
  have hQ0 : 0 ≤ Q := by omega
  change Q^2-Q-2 ≤ 2*P at hgap
  have hx : 2*Q^2 ≤ 5*P := by
    have ht := mul_nonneg (show 0 ≤ Q-19 by omega) (show 0 ≤ Q+14 by omega)
    nlinarith only [hgap,ht]
  have hpow := pow_le_pow_left₀ (show 0 ≤ 2*Q^2 by positivity) hx 3
  have hp9 : 9*P ≤ P^3 := by
    have h0 := mul_nonneg (show 0 ≤ P-3 by omega) (show 0 ≤ P+3 by omega)
    have h1 := mul_nonneg (show 0 ≤ P by omega) (show 0 ≤ P^2-9 by nlinarith only [h0])
    nlinarith only [h1]
  have hsmallN : q^l ≤ q^5 := Nat.pow_le_pow_right hq.pos hl5
  have heN : p^3 + q = q^l + p := by omega
  have heZ : P^3+Q = Q^l+P := by dsimp [P,Q]; exact_mod_cast heN
  have hsmallZ : Q^l ≤ Q^5 := by dsimp [Q]; exact_mod_cast hsmallN
  have hcon : 0 < Q^5*(64*Q-1125) := by
    exact mul_pos (pow_pos (by omega) _) (by omega)
  nlinarith only [hpow,hp9,heZ,hsmallZ,hcon,hQ0]

theorem small_p {p q l : Nat} (hpq : q < p) (hq : q.Prime) (hq19 : q < 19)
    (hl : l ≤ 5) (he : p^3 = q^l + (p-q)) : p < 200 := by
  by_contra hh
  have h200 : 200 ≤ p := by omega
  have hQ : q^l ≤ 18^5 :=
    (Nat.pow_le_pow_right hq.pos hl).trans (Nat.pow_le_pow_left (by omega) 5)
  have hP : 200^3 ≤ p^3 := Nat.pow_le_pow_left h200 3
  have hp2 : 2 ≤ p^2 := by
    have h := Nat.pow_le_pow_left h200 2
    omega
  have h2 := Nat.mul_le_mul_left p hp2
  have he' : p^3 + q = q^l + p := by omega
  rw [← pow_succ'] at h2
  change p*2 ≤ p^3 at h2
  omega

set_option maxRecDepth 12000 in
theorem no_short_table_four : ∀ q : Fin 19, ∀ p : Fin 200,
    2 ≤ q.val → q.val < p.val → p.val ^ 3 ≠ q.val ^ 4 + (p.val - q.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
theorem no_short_table_five : ∀ q : Fin 19, ∀ p : Fin 200,
    2 ≤ q.val → q.val < p.val → p.val ^ 3 ≠ q.val ^ 5 + (p.val - q.val) := by
  decide +kernel

theorem no_short_cubic {p q l : Nat} (hpq : q < p) (hq : q.Prime)
    (hlo : 3 < l) (hhi : l ≤ 5) (hd : q ∣ p^2-1)
    (he : p^3 = q^l + (p-q)) : False := by
  by_cases h19 : 19 ≤ q
  · exact no_short_large hpq hq h19 (by omega) hhi hd he
  · have hq19 : q < 19 := by omega
    have hp200 := small_p hpq hq hq19 hhi he
    have hl' : l = 4 ∨ l = 5 := by omega
    rcases hl' with rfl | rfl
    · exact no_short_table_four ⟨q,hq19⟩ ⟨p,hp200⟩ hq.two_le hpq he
    · exact no_short_table_five ⟨q,hq19⟩ ⟨p,hp200⟩ hq.two_le hpq he

end BennettLift







namespace OMA.R_oeis_a308324_R1_H2_R1

def H1 : Prop := ∀ p q l : ℕ, p.Prime → q.Prime → Odd p → Odd q → q < p →
  6 ≤ l → l % 6 ≠ 1 →
  (∀ m s : ℕ, 0 < m → 0 < s → l = s*m+1 → q^l < (q^s+1)^(m.totient*3)) →
  Nat.Coprime 3 l → q ∣ p^2-1 → p ∣ q^(l-1)-1 →
  2184 < p^3-p → (q : Int)^2-(q : Int)-2 ≤ 2*(p : Int) →
  ((q : Int)^2 ∣ 2*(p : Int)+q-2 ∨ (q : Int)^2 ∣ 2*(p : Int)+q+2) →
  p^3 ≠ q^l + (p-q)

def H2 : Prop := ∀ p q k l : ℕ, p.Prime → q.Prime → Odd p → Odd q → q < p →
  4 ≤ k → k < l → (k = 4 → l % 210 ≠ 1) →
  (∀ m s : ℕ, 0 < m → 0 < s → l = s*m+1 → q^l < (q^s+1)^(m.totient*k)) →
  Nat.Coprime k l → q ∣ p^(k-1)-1 → p ∣ q^(l-1)-1 →
  2184 < p^k-p → p^k ≠ q^l + (p-q)

theorem main : H1 → H2 → OMA.R_oeis_a308324_R1.H2 := by
  intro h1 h2 p q k l hp hq hop hoq hpq hk hkl h6 h210 hcy hco hdq hdp hlarge
  by_cases hc : k = 3
  · subst k
    intro he
    have hdl : q ∣ p^2-1 := hdq
    have h6l : 6 ≤ l := by
      by_contra h
      exact BennettLift.no_short_cubic hpq hq hkl (by omega) hdl he
    have ⟨gap, residues⟩ := BennettLift.cubic_gap hpq hq (by omega) hdl he
    exact h1 p q l hp hq hop hoq hpq h6l (h6 rfl) hcy hco hdl hdp hlarge gap residues he
  · exact h2 p q k l hp hq hop hoq hpq (by omega) hkl h210 hcy hco hdq hdp hlarge

end OMA.R_oeis_a308324_R1_H2_R1
