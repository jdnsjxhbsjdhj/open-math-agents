import OMAReductions.R_Erdos1057_erdos_1057_variants_harman_lower_bound_R2

namespace OMA.R_Erdos1057_erdos_1057_variants_harman_lower_bound_R2_H2_R1

open Finset Filter
open scoped Classical

/-- An averaged shifted-prime estimate. E is a common multiple of the
predecessors of the prime factors of L. The integer q measures the
available multiplicity per selected factor. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∃ (L E b n t q : ℕ) (D K : Finset ℕ),
    0 < L ∧ Squarefree L ∧ 0 < E ∧ (∀ r : ℕ, r.Prime → r ∣ L → r - 1 ∣ E) ∧
    (E : ℝ) * (1 + Real.log L) ≤ (n + 1 : ℝ) ∧
    0 < b ∧ n + 2 ≤ t ∧ ((b ^ t : ℕ) : ℝ) ≤ (2 : ℝ) ^ m ∧
    (2 : ℝ) ^ ((m : ℝ) * 0.3389) ≤ ((q ^ (t - n) : ℕ) : ℝ) ∧
    (∀ d ∈ D, d ∣ L) ∧ K.Nonempty ∧ (∀ k ∈ K, 0 < k ∧ Nat.Coprime k L) ∧
    K.card * (t * (q + 1)) ≤ ∑ k ∈ K, (D.filter fun d => (k * d + 1).Prime ∧ k * d + 1 ≤ b ∧ ¬ (k * d + 1) ∣ L).card

/-- Squarefree CRT bound for the unit group threshold. -/
def H2 : Prop :=
  ∀ L E : ℕ, 0 < L → Squarefree L → 0 < E →
    (∀ r : ℕ, r.Prime → r ∣ L → r - 1 ∣ E) →
    (Monoid.exponent (ZMod L)ˣ : ℝ) *
      (1 + Real.log ((Nat.card (ZMod L)ˣ : ℝ) / (Monoid.exponent (ZMod L)ˣ : ℝ))) ≤
      (E : ℝ) * (1 + Real.log L)

lemma growth (N n t q : ℕ) (hnt : n ≤ t) (h : t * (q + 1) ≤ N) :
    q ^ (t - n) * N.choose n ≤ N.choose t := by
  induction t, hnt using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have prev := ih ((Nat.mul_le_mul_right (q + 1) (Nat.le_succ i)).trans h)
    have step : q * (i + 1) ≤ N - i := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (i + 1) q] at h
      omega
    rw [Nat.succ_sub hi, pow_succ', mul_assoc]
    refine (Nat.mul_le_mul_left q prev).trans ?_
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos i)
    rw [Nat.choose_succ_right_eq, mul_comm q, mul_assoc]
    exact Nat.mul_le_mul_left _ step

theorem main : H1 → H2 →
    OMA.R_Erdos1057_erdos_1057_variants_harman_lower_bound_R2.H2 := by
  intro avg crt
  unfold H1 at avg
  filter_upwards [avg] with m hm
  obtain ⟨L,E,b,n,t,q,D,K,hL,sq,hE,he,hn,hb,ht,bs,qs,hd,hK,hk,total⟩ := hm
  let hits := fun k : ℕ => D.filter fun d => (k * d + 1).Prime ∧ k * d + 1 ≤ b ∧ ¬ (k * d + 1) ∣ L
  obtain ⟨k,km,mx⟩ := K.exists_max_image (fun j => (hits j).card) hK
  have large : t * (q + 1) ≤ (hits k).card := by
    apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr hK)
    refine total.trans ?_
    simpa [hits] using (sum_le_sum mx :
      ∑ j ∈ K, (hits j).card ≤ ∑ _j ∈ K, (hits k).card)
  obtain ⟨pos,cop⟩ := hk k km
  let P := (hits k).image (fun d => k * d + 1)
  have size : t * (q + 1) ≤ P.card := by
    unfold P
    rw [card_image_of_injective]
    · exact large
    · exact fun a c eq => Nat.eq_of_mul_eq_mul_left pos (Nat.add_right_cancel eq)
  refine ⟨k,L,b,n,t,P,hL,hb,cop,ht,(Nat.le_mul_of_pos_right t (Nat.succ_pos q)).trans size,
    bs,?_,(crt L E hL sq hE he).trans hn,?_⟩
  · intro p hp
    obtain ⟨d,mem,rfl⟩ := mem_image.mp hp
    obtain ⟨dm,pr,small,avoid⟩ := mem_filter.mp mem
    refine ⟨pr,small,?_,by simp,by simpa using Nat.mul_dvd_mul_left k (hd d dm)⟩
    intro bad
    rcases pr.dvd_mul.mp bad with div | div
    · have one := Nat.dvd_sub (dvd_refl (k * d + 1)) (dvd_mul_of_dvd_left div d)
      exact pr.not_dvd_one (by simpa using one)
    · exact avoid div
  · refine (mul_le_mul_of_nonneg_right qs (by positivity : (0 : ℝ) ≤ (P.card.choose n : ℝ))).trans ?_
    exact_mod_cast growth P.card n t q (by omega) size

end OMA.R_Erdos1057_erdos_1057_variants_harman_lower_bound_R2_H2_R1
