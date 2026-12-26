import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# Auxiliary moduli with prescribed order divisibility

For a prime power, take a geometric sum at a suitably high power
of the given integer. A prime divisor other than the exponent prime
has the required order and exceeds every excluded prime. Combine
coprime orders by passing to a common multiple of the moduli.
-/

namespace AuxiliaryOrders

open Filter NumberField
open scoped Classical Topology nonZeroDivisors
noncomputable section

lemma am_prime (q p r : ℕ) (hq : 2 ≤ q) (hp : p.Prime) (hr : 2 ≤ r) :
    ∃ l : ℕ, l.Prime ∧ l ≠ p ∧ l ∣ (∑ j ∈ Finset.range p, (q ^ (p ^ (r-1))) ^ j) := by
  letI : Fact p.Prime := ⟨hp⟩
  let a := q ^ (p ^ (r - 2))
  let b := a ^ p
  let S := ∑ j ∈ Finset.range p, b ^ j
  have he : q ^ (p ^ (r - 1)) = b := by
    rw [show r - 1 = r - 2 + 1 by omega, pow_succ p (r - 2), pow_mul]
  rw [he]
  change ∃ l : ℕ, l.Prime ∧ l ≠ p ∧ l ∣ S
  have ha : 1 < a := Nat.one_lt_pow (pow_ne_zero _ hp.ne_zero) hq
  have hb : 1 < b := Nat.one_lt_pow hp.ne_zero ha
  have hs : p < S := by
    calc
      p = ∑ _j ∈ Finset.range p, (1 : ℕ) := by simp
      _ < ∑ j ∈ Finset.range p, b ^ j :=
        Finset.sum_lt_sum (fun _ _ => one_le_pow₀ hb.le)
          ⟨1, Finset.mem_range.mpr hp.one_lt, by simpa only [pow_one] using hb⟩
  by_cases h : p ∣ S
  · have hgeom (n x : ℕ) (hx : 1 ≡ x [MOD n]) :
        p ≡ (∑ j ∈ Finset.range p, x ^ j) [MOD n] := by
      have hsum : (∑ j ∈ Finset.range p, (1 : ℕ) ^ j) ≡
          (∑ j ∈ Finset.range p, x ^ j) [MOD n] :=
        Nat.ModEq.sum fun j _ => hx.pow j
      simpa using hsum
    have ha₁ : 1 ≡ a [MOD p] := by
      have hz : (∑ j ∈ Finset.range p, (b : ZMod p) ^ j) = 0 := by
        simpa only [S, Nat.cast_sum, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff S p).mpr h
      have ht := geom_sum_mul (b : ZMod p) p
      rw [hz, zero_mul, ZMod.pow_card] at ht
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
      simpa only [b, Nat.cast_pow, ZMod.pow_card] using (sub_eq_zero.mp ht.symm).symm
    have hd : p ∣ (∑ j ∈ Finset.range p, a ^ j) :=
      Nat.modEq_zero_iff_dvd.mp ((hgeom p a ha₁).symm.trans (dvd_refl p).modEq_zero_nat)
    have hb₂ : 1 ≡ b [MOD p ^ 2] := by
      apply (Nat.modEq_iff_dvd' hb.le).mpr
      change p ^ 2 ∣ a ^ p - 1
      rw [← geom_sum_mul_of_one_le ha.le p, pow_two]
      exact Nat.mul_dvd_mul hd ha₁.dvd'
    have hnp : ¬ p ^ 2 ∣ S := by
      intro hd₂
      have hpp : p ^ 2 ∣ p :=
        Nat.modEq_zero_iff_dvd.mp ((hgeom _ _ hb₂).trans hd₂.modEq_zero_nat)
      have hlt : p < p ^ 2 := by
        simpa only [mul_one, pow_two] using Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
      exact hlt.not_ge (Nat.le_of_dvd hp.pos hpp)
    obtain ⟨m, hm⟩ := h
    have hm₁ : m ≠ 1 := by
      intro hu
      rw [hu, mul_one] at hm
      exact hs.ne hm.symm
    obtain ⟨l, hl, hlm⟩ := Nat.exists_prime_and_dvd hm₁
    refine ⟨l, hl, ?_, hlm.trans ?_⟩
    · intro heq
      subst l
      apply hnp
      rw [hm, pow_two]
      exact Nat.mul_dvd_mul_left p hlm
    · rw [hm]
      exact dvd_mul_left _ _
  · obtain ⟨l, hl, hls⟩ := Nat.exists_prime_and_dvd (hp.one_lt.trans hs).ne'
    exact ⟨l, hl, fun heq => h (heq ▸ hls), hls⟩

lemma am_prime_power (q p e M : ℕ) (hq : 2 ≤ q) (hp : p.Prime) (hM : 0 < M) :
    ∃ m : ℕ, 0 < m ∧ m.Coprime M ∧
      ∃ a : (ZMod m)ˣ, a.val = (q : ZMod m) ∧ p^e ∣ orderOf a := by
  let n := M + e + 1
  obtain ⟨l, hl, hlp, hdiv⟩ := am_prime q p (n + 1) hq hp (by unfold n; omega)
  letI : Fact l.Prime := ⟨hl⟩
  letI : Fact p.Prime := ⟨hp⟩
  have hs : (∑ j ∈ Finset.range p, ((q : ZMod l) ^ (p ^ n)) ^ j) = 0 := by
    simpa only [Nat.add_sub_cancel, Nat.cast_sum, Nat.cast_pow] using
      (ZMod.natCast_eq_zero_iff _ l).mpr hdiv
  have hne : (q : ZMod l) ^ (p ^ n) ≠ 1 := by
    intro he
    have hz : (p : ZMod l) = 0 := by
      simpa only [he, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using hs
    exact hlp ((Nat.prime_dvd_prime_iff_eq hl hp).mp ((ZMod.natCast_eq_zero_iff p l).mp hz))
  have hfin : (q : ZMod l) ^ (p ^ (n + 1)) = 1 := by
    rw [pow_succ p, pow_mul]
    apply sub_eq_zero.mp
    rw [← geom_sum_mul, hs, zero_mul]
  have ho : orderOf (q : ZMod l) = p ^ (n + 1) := orderOf_eq_prime_pow hne hfin
  have hlt : M < l := calc
    M ≤ n + 1 := by unfold n; omega
    _ < p ^ (n + 1) := Nat.lt_pow_self hp.one_lt
    _ = orderOf (q : ZMod l) := ho.symm
    _ ≤ Fintype.card (ZMod l) := orderOf_le_card_univ
    _ = l := ZMod.card l
  have hu : IsUnit (q : ZMod l) := by
    apply (isUnit_pow_iff (pow_ne_zero (n + 1) hp.ne_zero)).mp
    rw [hfin]
    exact isUnit_one
  refine ⟨l, hl.pos, hl.coprime_iff_not_dvd.mpr (fun h => hlt.not_ge (Nat.le_of_dvd hM h)),
    hu.unit, hu.unit_spec, ?_⟩
  rw [← orderOf_units, hu.unit_spec, ho]
  exact pow_dvd_pow p (by unfold n; omega)

private lemma am_reduce_order {m n q : ℕ} (h : n ∣ m)
    (u : (ZMod m)ˣ) (v : (ZMod n)ˣ)
    (hu : u.val = (q : ZMod m)) (hv : v.val = (q : ZMod n)) :
    orderOf v ∣ orderOf u := by
  have he : ZMod.unitsMap h u = v := by
    apply Units.ext
    change ZMod.castHom h (ZMod n) u.val = v.val
    rw [hu, hv, map_natCast]
  rw [← he]
  exact orderOf_map_dvd (ZMod.unitsMap h) u

lemma am_all (q n M : ℕ) (hq : 2 ≤ q) (hn : 0 < n) (hM : 0 < M) :
    ∃ m : ℕ, 0 < m ∧ m.Coprime M ∧ ∃ a : (ZMod m)ˣ,
      a.val = (q : ZMod m) ∧ n ∣ orderOf a := by
  revert hn
  induction n using Nat.recOnPrimeCoprime with
  | zero => exact fun hn => (Nat.lt_irrefl 0 hn).elim
  | prime_pow p e hp =>
    exact fun _ => am_prime_power q p e M hq hp hM
  | coprime a b ha hb hab ia ib =>
    intro _
    obtain ⟨r, hr, hrM, u, hu, hau⟩ := ia (zero_lt_one.trans ha)
    obtain ⟨s, hs, hsM, v, hv, hbv⟩ := ib (zero_lt_one.trans hb)
    have hqr : q.Coprime r := (ZMod.isUnit_iff_coprime q r).mp ⟨u, hu⟩
    have hqs : q.Coprime s := (ZMod.isUnit_iff_coprime q s).mp ⟨v, hv⟩
    let w := ZMod.unitOfCoprime q (hqr.mul_right hqs)
    have hw : w.val = (q : ZMod (r * s)) := rfl
    refine ⟨r * s, Nat.mul_pos hr hs, hrM.mul_left hsM, w, hw,
      hab.mul_dvd_of_dvd_of_dvd ?_ ?_⟩
    · exact hau.trans (am_reduce_order (dvd_mul_right r s) w u hw hu)
    · exact hbv.trans (am_reduce_order (dvd_mul_left s r) w v hw hv)

end

end AuxiliaryOrders

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := AuxiliaryOrders.am_all
