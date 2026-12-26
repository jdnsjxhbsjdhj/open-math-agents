import OMAReductions.R_oeis_a191363_R1_H1_R1_H2_R1

-- Reduction oeis-a191363.R1.H1.R1.H2.R1.H2.R2 of step oeis-a191363.R1.H1.R1.H2.R1.H2
-- Credit: @marksbuild

namespace OMA.R_oeis_a191363_R1_H1_R1_H2_R1_H2_R2

open ArithmeticFunction

lemma obstruction {p e w d q : ℕ} (hp : p.Prime) (hc : p.Coprime w)
    (eq : sigma 1 (p^e*w^2) + 2 = 2*(p^e*w^2))
    (hd : 2*d ∣ e+1) (hq : q.Prime) (h3 : q%4=3) (hdv : q ∣ p^d+1) : False := by
  let : Fact q.Prime := ⟨hq⟩
  have two : (2 : ZMod q) ≠ 0 := by
    have hh : ¬ q ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
    simpa using mt (ZMod.natCast_eq_zero_iff 2 q).mp hh
  have neg : (p : ZMod q)^d = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hdv
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have unit : (p : ZMod q)^(e+1) = 1 := by
    obtain ⟨t,ht⟩ := hd
    rw [ht,Nat.mul_comm 2 d,pow_mul,pow_mul,neg]
    simp
  have ne : (p : ZMod q) ≠ 1 := by
    intro he
    rw [he,one_pow] at neg
    exact two (by rw [show (2 : ZMod q) = 1+1 by norm_num, ← sub_neg_eq_add, sub_eq_zero]; exact neg)
  rw [isMultiplicative_sigma.map_mul_of_coprime ((hc.pow_left e).pow_right 2),
    sigma_one_apply_prime_pow hp] at eq
  have he := congrArg (fun n : ℕ => (n : ZMod q)) eq
  push_cast at he
  have z : (∑ i ∈ Finset.range (e+1), (p : ZMod q)^i) = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr ne)
    rw [geom_sum_mul,unit,sub_self]
  rw [z,zero_mul,zero_add] at he
  have one : (1 : ZMod q) = (p : ZMod q)^e * (w : ZMod q)^2 :=
    mul_left_cancel₀ two (by rwa [mul_one])
  have sq : (w : ZMod q)^2 = p := by
    have h := congrArg (fun a : ZMod q => p*a) one
    rw [mul_one,← mul_assoc,← pow_succ',unit,one_mul] at h
    exact h.symm
  have root : ((w : ZMod q)^d)^2 = -1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,sq,neg]
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one root h3

lemma has_bad {n : ℕ} (hn : n%4 = 3) : ∃ q : ℕ, q.Prime ∧ q%4=3 ∧ q ∣ n := by
  induction n using Nat.recOnMul with
  | zero | one => omega
  | prime p hp => exact ⟨p,hp,hn,dvd_rfl⟩
  | mul a b ia ib =>
    rw [Nat.mul_mod] at hn
    by_cases h : a%4 = 3
    · obtain ⟨q,hq,h3,hd⟩ := ia h
      exact ⟨q,hq,h3,dvd_mul_of_dvd_left hd _⟩
    have hh : b%4 = 3 := by
      have ha : a%4=0 ∨ a%4=1 ∨ a%4=2 := by omega
      rcases ha with ha|ha|ha <;> rw [ha] at hn <;> omega
    obtain ⟨q,hq,h3,hd⟩ := ib hh
    exact ⟨q,hq,h3,dvd_mul_of_dvd_right hd _⟩

theorem restrict {p e w : ℕ} (hp : p.Prime) (hc : p.Coprime w)
    (hp8 : p%8 = 3) (he : e%4 = 1)
    (eq : sigma 1 (p^e*w^2) + 2 = 2*(p^e*w^2)) :
    p%16 = 3 ∧ ∀ d : ℕ, 2*d ∣ e+1 → d%4 = 1 := by
  have bad (d : ℕ) (hd : 2*d ∣ e+1) : p^d % 16 ≠ 11 := by
    intro h
    obtain ⟨q,hq,h3,hdv⟩ := has_bad (n := (p^d+1)/4) (by omega)
    have h4 : 4 ∣ p^d+1 := by omega
    exact obstruction hp hc eq hd hq h3 (hdv.trans ⟨4,by rw [Nat.div_mul_cancel h4]⟩)
  have h1 := bad 1 (by simp; omega)
  rw [pow_one] at h1
  have h16 : p%16 = 3 := by omega
  refine ⟨h16,?_⟩
  intro d hd
  have dd : d%2 = 1 := by
    by_contra h
    have h4 : 4 ∣ 2*d := by omega
    have := h4.trans hd
    omega
  by_contra h
  have h3 : d = 4*(d/4)+3 := by omega
  apply bad d hd
  rw [h3,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod (p^4),Nat.pow_mod p 4,Nat.pow_mod p 3,h16]
  norm_num

-- A single candidate p for each square part w^2.
lemma quotient (p e W S : ℕ) (he : 0 < e)
    (eq : (∑ i ∈ Finset.range (e+1), p^i) * S + 2 = 2 * (p^e*W)) :
    let D := 2*W-S
    let g := ∑ i ∈ Finset.range e, p^i
    0 < D ∧ (2*W+1)/D = p ∧ D + g = (2*W+1)%D*g + 2 := by
  let g := ∑ i ∈ Finset.range e, p^i
  have hg : 1 ≤ g := by
    have hh := Finset.single_le_sum (f := fun i => p^i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr he)
    simpa [g] using hh
  have hsum : (∑ i ∈ Finset.range (e+1), p^i) = p*g+1 := by
    rw [Finset.sum_range_succ',pow_zero]
    simp only [pow_succ',g,Finset.mul_sum]
  have h1 := eq
  rw [Finset.sum_range_succ] at h1
  change (g + p^e)*S + 2 = _ at h1
  have lt : S < 2*W := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left (p^e) h]
  let D := 2*W-S
  have hd : D+S = 2*W := Nat.sub_add_cancel lt.le
  have dp : 0 < D := by omega
  have rel : g*(p*D)+D = g*(2*W)+2 := by
    rw [hsum] at eq
    have hx : p*g+1 = g+p^e := hsum.symm.trans (Finset.sum_range_succ _ _)
    nlinarith only [eq,congrArg (fun x => x*(2*W)) hx,congrArg (fun x => (p*g+1)*x) hd]
  have low : p*D ≤ 2*W+1 := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left g (show 2*W+2 ≤ p*D by omega)]
  have up : 2*W+1 < (p+1)*D := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left g h,Nat.mul_le_mul_right D hg]
  have div : (2*W+1)/D = p := Nat.div_eq_of_lt_le low up
  refine ⟨dp,div,?_⟩
  have md := Nat.mod_add_div (2*W+1) D
  rw [div] at md
  change D+g = (2*W+1)%D*g+2
  nlinarith only [rel,congrArg (fun x => g*x) md]

-- In the linear case only a divisor test on the square part remains.
def H1 : Prop :=
  ∀ w : ℕ, 1 < w → Odd w →
    let D := 2*w^2 - sigma 1 (w^2)
    let p := (2*w^2+1)/D
    0 < D → p.Prime → p%16 = 3 → p.Coprime w → ¬ D ∣ 2*w^2+2

-- In the higher case the remainder determines a geometric sum of length
-- at least nine. Every divisor of the half-length (e+1)/2 is 1 mod 4.
def H2 : Prop :=
  ∀ w : ℕ, 1 < w → Odd w →
    let D := 2*w^2 - sigma 1 (w^2)
    let p := (2*w^2+1)/D
    let R := (2*w^2+1)%D
    0 < D → p.Prime → p%16 = 3 → p.Coprime w →
    ∀ e : ℕ, 9 ≤ e → (∀ d : ℕ, 2*d ∣ e+1 → d%4 = 1) →
    D + (∑ i ∈ Finset.range e, p^i) ≠ R * (∑ i ∈ Finset.range e, p^i) + 2

theorem main : H1 → H2 → OMA.R_oeis_a191363_R1_H1_R1_H2_R1.H2 := by
  intro linear higher u p e w _ odd notpow hp hp8 he hc hu _ eq
  subst u
  have hw : Odd w := (odd.of_dvd_nat (dvd_mul_of_dvd_right (dvd_pow_self w (by decide : 2 ≠ 0)) _))
  have ep : 0 < e := by omega
  have big : 1 < w := by
    obtain ⟨j,hj⟩ := hw
    by_contra! h
    exact notpow ⟨p,e,hp,ep,by simp [show w = 1 by omega]⟩
  obtain ⟨h16,hd⟩ := restrict hp hc hp8 he eq
  rw [isMultiplicative_sigma.map_mul_of_coprime ((hc.pow_left e).pow_right 2),
    sigma_one_apply_prime_pow hp] at eq
  let D := 2*w^2 - sigma 1 (w^2)
  obtain ⟨dp,hp',hrel⟩ := quotient p e (w^2) (sigma 1 (w^2)) ep eq
  change (2*w^2+1)/D = p at hp'
  by_cases h : e=1
  · have hl := linear w big hw
    dsimp only at hl
    unfold D at hp'
    rw [hp'] at hl
    apply hl dp hp h16 hc
    subst e
    simp only [Finset.sum_range_one,pow_zero,mul_one] at hrel
    have hm := Nat.mod_add_div (2*w^2+1) D
    refine ⟨(2*w^2+1)/D+1,?_⟩
    rw [Nat.mul_add,Nat.mul_one]
    unfold D at *
    omega
  have ee := hd ((e+1)/2) (by exact dvd_of_eq (by omega))
  have hh := higher w big hw
  dsimp only at hh
  unfold D at hp'
  rw [hp'] at hh
  exact hh dp hp h16 hc e (by omega) hd hrel

end OMA.R_oeis_a191363_R1_H1_R1_H2_R1_H2_R2
