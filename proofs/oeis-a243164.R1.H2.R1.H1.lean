import OMAReductions.R_oeis_a243164_R1_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.Basic

namespace A243164SafePrime

private theorem full_order {M : Type*} [Monoid M] {r : ℕ} (hr : r.Prime) {x : M}
    (hall : x^(2*r)=1) (hhalf : x^r ≠ 1) (htwo : x^2 ≠ 1) :
    orderOf x = 2*r := by
  let d := orderOf x
  change d = 2*r
  obtain ⟨k,hk⟩ : d ∣ 2*r := orderOf_dvd_of_pow_eq_one hall
  have hrd : r ∣ d*k := by rw [← hk]; exact dvd_mul_left _ _
  rcases hr.dvd_mul.mp hrd with hd | hs
  · obtain ⟨j,hj⟩ := hd
    have hh : r*2 = r*(j*k) := by
      calc
        r*2 = 2*r := Nat.mul_comm _ _
        _ = d*k := hk
        _ = r*(j*k) := by rw [hj, Nat.mul_assoc]
    have hprod : 2=j*k := Nat.eq_of_mul_eq_mul_left hr.pos hh
    rcases (Nat.dvd_prime Nat.prime_two).mp (show j ∣ 2 from ⟨k,hprod⟩) with one | two
    · have hdiv : d ∣ r := by rw [hj,one,Nat.mul_one]
      exact (hhalf (orderOf_dvd_iff_pow_eq_one.mp hdiv)).elim
    · rw [hj,two,Nat.mul_comm]
  · obtain ⟨j,hj⟩ := hs
    have hh : r*2 = r*(d*j) := by
      calc
        r*2 = 2*r := Nat.mul_comm _ _
        _ = d*k := hk
        _ = r*(d*j) := by rw [hj]; ring
    have hprod : 2=d*j := Nat.eq_of_mul_eq_mul_left hr.pos hh
    exact (htwo (orderOf_dvd_iff_pow_eq_one.mp (show d ∣ 2 from ⟨j,hprod⟩))).elim

theorem criterion (q r : ℕ) (hq : q.Prime) (hr : r.Prime) (shape : q=2*r+1)
    (x : ZMod q) : IsPrimitiveRoot x (q-1) ↔ ¬IsSquare x ∧ x ≠ -1 := by
  letI : Fact q.Prime := ⟨hq⟩
  have half : q/2=r := by omega
  have order : q-1=2*r := by omega
  have hrr := hr.two_le
  constructor
  · intro hx
    have hx₀ : x ≠ 0 := by
      intro hz
      have hh := hx.pow_eq_one
      rw [hz, zero_pow (by omega : q-1 ≠ 0)] at hh
      exact zero_ne_one hh
    have hpow := ((IsPrimitiveRoot.iff (by omega : 0 < q-1)).mp hx).2
    constructor
    · intro hs
      have he := (ZMod.euler_criterion q hx₀).mp hs
      rw [half] at he
      exact hpow r hr.pos (by omega) he
    · intro hn
      exact hpow 2 (by decide) (by omega) (by rw [hn]; ring)
  · rintro ⟨hns,hneg⟩
    have hx₀ : x ≠ 0 := by rintro rfl; exact hns (by simp)
    have hall : x^(2*r)=1 := by rw [← order]; exact ZMod.pow_card_sub_one_eq_one hx₀
    have hhalf : x^r ≠ 1 := by
      intro hh
      exact hns ((ZMod.euler_criterion q hx₀).mpr (by rwa [half]))
    have htwo : x^2 ≠ 1 := by
      intro he
      have hh : x^2 = (1 : ZMod q)^2 := by simpa using he
      rcases eq_or_eq_neg_of_sq_eq_sq x 1 hh with h | h
      · exact hns (h.symm ▸ (by simp : IsSquare (1 : ZMod q)))
      · exact hneg h
    rw [IsPrimitiveRoot.iff_orderOf, order]
    exact full_order hr hall hhalf htwo

end A243164SafePrime

theorem OMA.solution : OMA.R_oeis_a243164_R1_H2_R1.H1 :=
  A243164SafePrime.criterion
