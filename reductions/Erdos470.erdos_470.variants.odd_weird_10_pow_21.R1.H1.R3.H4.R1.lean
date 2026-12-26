import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3
import Mathlib

-- Credit: @czm111111

/-!
# Compressing the excess search for primitive abundant multiples of 315

For the finite bound of Fang (2022), https://arxiv.org/abs/2207.12906, seek a subset
of the proper divisors summing to the excess. Its complement gives the desired sum.
The interval argument below is independent of the size bound. It handles every small
prime of the cofactor at once, including primes that need a shift by 315.

For larger least prime p, remove the proper divisors of a = 315*p (p ≤ 304) or
a = 315 (p > 304) from the search. They represent every remainder from zero to
their total except 2 and the total minus 2. Also use a itself to cover a second
interval before asking for a certificate on the remaining divisors.

Uses the ancestor lemma pp_of_dvd in R1. Related calculations on 315 in the LTS Wiki
include the small-prime table in odd_weird_prime_div.R2.H2.R1 and the bitset method
in mo-516513.R2.H1.R3.H2. Here we extend intervals one divisor at a time.
-/

open Finset

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3_H4_R1

def H1 : Prop :=
  ∀ m : ℕ, 1 < m → 315 * m < 10 ^ 21 → Odd m → (315 * m).Abundant →
    (∀ d ∈ (315 * m).properDivisors, d.Deficient) →
    107 ≤ m.minFac → m.minFac ≤ 304 →
    let E := (∑ d ∈ (315 * m).properDivisors, d) - 315 * m
    let a := 315 * m.minFac
    let B := 621 + 309 * m.minFac
    B < E → (E < a + 3 ∨ B + a < E) →
    ∃ s ⊆ (315 * m).properDivisors \ a.properDivisors, ∃ r : ℕ,
      (∑ d ∈ s, d) + r = E ∧ r ≤ B + 3 ∧ r ≠ 2 ∧ r ≠ B + 1

def H2 : Prop :=
  ∀ m : ℕ, 1 < m → 315 * m < 10 ^ 21 → Odd m → (315 * m).Abundant →
    (∀ d ∈ (315 * m).properDivisors, d.Deficient) →
    304 < m.minFac →
    let E := (∑ d ∈ (315 * m).properDivisors, d) - 315 * m
    621 < E →
    ∃ s ⊆ (315 * m).properDivisors \ (315 : ℕ).properDivisors, ∃ r : ℕ,
      (∑ d ∈ s, d) + r = E ∧ r ≤ 309 ∧ r ≠ 2 ∧ r ≠ 307

/-- Extend an interval of attainable sums with a new, strictly larger divisor. -/
lemma grow {S : Finset ℕ} {B L c : ℕ}
    (h : ∀ t : ℕ, 3 ≤ t → t ≤ B →
      ∃ s ⊆ S, (∀ d ∈ s, d ≤ L) ∧ ∑ d ∈ s, d = t)
    (hc : c ∈ S) (hl : L < c) (hb : c + 2 ≤ B) :
    ∀ t : ℕ, 3 ≤ t → t ≤ B + c →
      ∃ s ⊆ S, (∀ d ∈ s, d ≤ c) ∧ ∑ d ∈ s, d = t := by
  intro t ht hu
  by_cases hsmall : t ≤ B
  · obtain ⟨s, hs, he, hsum⟩ := h t ht hsmall
    exact ⟨s, hs, fun d hd => (he d hd).trans hl.le, hsum⟩
  obtain ⟨s, hs, he, hsum⟩ := h (t - c) (by omega) (by omega)
  have hcs : c ∉ s := fun hmem => (not_le.mpr hl) (he c hmem)
  refine ⟨insert c s, insert_subset_iff.mpr ⟨hc, hs⟩, ?_, ?_⟩
  · intro d hd
    rcases mem_insert.mp hd with rfl | hd
    · exact le_rfl
    · exact (he d hd).trans hl.le
  · rw [sum_insert hcs, hsum]
    omega

lemma seed : ∀ t : ℕ, 3 ≤ t → t ≤ 13 →
    ∃ s ⊆ ({1, 3, 5, 7} : Finset ℕ), (∀ d ∈ s, d ≤ 7) ∧ ∑ d ∈ s, d = t := by
  intro t ht hu
  interval_cases t
  · exact ⟨{3}, by decide, by decide, by decide⟩
  · exact ⟨{1, 3}, by decide, by decide, by decide⟩
  · exact ⟨{5}, by decide, by decide, by decide⟩
  · exact ⟨{1, 5}, by decide, by decide, by decide⟩
  · exact ⟨{7}, by decide, by decide, by decide⟩
  · exact ⟨{3, 5}, by decide, by decide, by decide⟩
  · exact ⟨{1, 3, 5}, by decide, by decide, by decide⟩
  · exact ⟨{3, 7}, by decide, by decide, by decide⟩
  · exact ⟨{1, 3, 7}, by decide, by decide, by decide⟩
  · exact ⟨{5, 7}, by decide, by decide, by decide⟩
  · exact ⟨{1, 5, 7}, by decide, by decide, by decide⟩

lemma cover315 {S : Finset ℕ} (hs : (315 : ℕ).properDivisors ⊆ S) :
    ∀ t : ℕ, 3 ≤ t → t ≤ 306 →
      ∃ s ⊆ S, (∀ d ∈ s, d ≤ 105) ∧ ∑ d ∈ s, d = t := by
  have h7 : ∀ t : ℕ, 3 ≤ t → t ≤ 13 →
      ∃ s ⊆ S, (∀ d ∈ s, d ≤ 7) ∧ ∑ d ∈ s, d = t := by
    have hs' : ({1, 3, 5, 7} : Finset ℕ) ⊆ (315 : ℕ).properDivisors := by
      simp only [insert_subset_iff, singleton_subset_iff, Nat.mem_properDivisors]
      decide
    intro t ht hu
    obtain ⟨s, h, h'⟩ := seed t ht hu
    exact ⟨s, h.trans (hs'.trans hs), h'⟩
  have mem (d : ℕ) (h : d ∣ 315 ∧ d < 315) : d ∈ S :=
    hs (Nat.mem_properDivisors.mpr h)
  have h9 := grow h7 (mem 9 (by decide)) (by decide) (by decide)
  have h15 := grow h9 (mem 15 (by decide)) (by decide) (by decide)
  have h21 := grow h15 (mem 21 (by decide)) (by decide) (by decide)
  have h35 := grow h21 (mem 35 (by decide)) (by decide) (by decide)
  have h45 := grow h35 (mem 45 (by decide)) (by decide) (by decide)
  have h63 := grow h45 (mem 63 (by decide)) (by decide) (by decide)
  have h105 := grow h63 (mem 105 (by decide)) (by decide) (by decide)
  exact h105

lemma nested {a b : ℕ} (h : a ∣ b) (hb : 0 < b) :
    a.properDivisors ⊆ b.properDivisors := by
  intro d hd
  obtain ⟨hda, hlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hda.trans h, hlt.trans_le (Nat.le_of_dvd hb h)⟩

/-- Interleave p and 315, then insert p times each remaining small divisor. -/
lemma cover315mul {p : ℕ} (hlo : 107 ≤ p) (hhi : p ≤ 304) :
    ∀ t : ℕ, 3 ≤ t → t ≤ 621 + 309 * p →
      ∃ s ⊆ (315 * p).properDivisors, ∑ d ∈ s, d = t := by
  have hm (d : ℕ) (hd : d ∣ 315 ∧ d < 315) : d * p ∈ (315 * p).properDivisors :=
    Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right hd.1 p, Nat.mul_lt_mul_of_pos_right hd.2 (by omega)⟩
  have hbase := cover315 (nested (dvd_mul_right 315 p) (by omega))
  have hp : p ∈ (315 * p).properDivisors := by simpa using hm 1 (by decide)
  have ha : 315 ∈ (315 * p).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_right 315 p, by omega⟩
  have h1 := grow hbase hp (by omega) (by omega)
  have h2 := grow h1 ha (by omega) (by omega)
  have h3 := grow h2 (hm 3 (by decide)) (by omega) (by omega)
  have h5 := grow h3 (hm 5 (by decide)) (by omega) (by omega)
  have h7 := grow h5 (hm 7 (by decide)) (by omega) (by omega)
  have h9 := grow h7 (hm 9 (by decide)) (by omega) (by omega)
  have h15 := grow h9 (hm 15 (by decide)) (by omega) (by omega)
  have h21 := grow h15 (hm 21 (by decide)) (by omega) (by omega)
  have h35 := grow h21 (hm 35 (by decide)) (by omega) (by omega)
  have h45 := grow h35 (hm 45 (by decide)) (by omega) (by omega)
  have h63 := grow h45 (hm 63 (by decide)) (by omega) (by omega)
  have h105 := grow h63 (hm 105 (by decide)) (by omega) (by omega)
  intro t ht hu
  obtain ⟨s, hs, _, hsum⟩ := h105 t ht (by omega)
  exact ⟨s, hs, hsum⟩

lemma sum315 : ∑ d ∈ (315 : ℕ).divisors, d = 624 := by decide +kernel

lemma primeSum {p : ℕ} (hp : p.Prime) (hc : Nat.Coprime 315 p) :
    (∑ d ∈ (315 * p).properDivisors, d) = 624 + 309 * p := by
  have h := hc.sum_divisors_mul
  rw [sum315, hp.sum_divisors, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  omega

lemma fromExcess {n : ℕ} (hn : 0 < n) (ha : n.Abundant)
    (s : Finset ℕ) (hs : s ⊆ n.properDivisors)
    (h : ∑ d ∈ s, d = (∑ d ∈ n.properDivisors, d) - n) : n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ s, sdiff_subset, ?_⟩
  have htotal := sum_sdiff (f := fun d => d) hs
  unfold Nat.Abundant at ha
  omega

lemma pp945 : (945 : ℕ).Pseudoperfect := by
  refine ⟨by decide, {7, 9, 15, 27, 35, 45, 63, 105, 135, 189, 315}, ?_, by decide⟩
  simp only [insert_subset_iff, singleton_subset_iff, Nat.mem_properDivisors]
  decide

lemma pp1575 : (1575 : ℕ).Pseudoperfect := by
  refine ⟨by decide, {7, 15, 25, 45, 63, 75, 105, 175, 225, 315, 525}, ?_, by decide⟩
  simp only [insert_subset_iff, singleton_subset_iff, Nat.mem_properDivisors]
  decide

lemma pp2205 : (2205 : ℕ).Pseudoperfect := by
  refine ⟨by decide, {3, 7, 15, 35, 45, 49, 63, 105, 147, 245, 315, 441, 735}, ?_, by decide⟩
  simp only [insert_subset_iff, singleton_subset_iff, Nat.mem_properDivisors]
  decide

/-- The two end pairs are represented by the empty set, {1}, and their complements. -/
lemma remainder {D : Finset ℕ} {B : ℕ} (h1 : 1 ∈ D)
    (hsum : ∑ d ∈ D, d = B + 3)
    (cover : ∀ t : ℕ, 3 ≤ t → t ≤ B → ∃ s ⊆ D, ∑ d ∈ s, d = t)
    (r : ℕ) (hr : r ≤ B + 3) (h2 : r ≠ 2) (hgap : r ≠ B + 1) :
    ∃ s ⊆ D, ∑ d ∈ s, d = r := by
  by_cases h : r = 0
  · exact ⟨∅, empty_subset _, by simp [h]⟩
  by_cases h' : r = 1
  · exact ⟨{1}, singleton_subset_iff.mpr h1, by simp [h']⟩
  by_cases ht : r = B + 3
  · exact ⟨D, Subset.rfl, hsum.trans ht.symm⟩
  by_cases ht' : r = B + 2
  · refine ⟨D.erase 1, erase_subset _ _, ?_⟩
    have htotal := sum_erase_add D (fun d => d) h1
    omega
  exact cover r (by omega) (by omega)

/-- First try D alone and then D with a. Only the gaps need external certificates. -/
lemma compressed {n a B E : ℕ} (ha : a ∈ n.properDivisors) (ha1 : 1 < a)
    (hab : n.Abundant) (he : E = (∑ d ∈ n.properDivisors, d) - n) (he3 : 3 ≤ E)
    (hsum : ∑ d ∈ a.properDivisors, d = B + 3)
    (cover : ∀ t : ℕ, 3 ≤ t → t ≤ B → ∃ s ⊆ a.properDivisors, ∑ d ∈ s, d = t)
    (cert : B < E → (E < a + 3 ∨ B + a < E) →
      ∃ s ⊆ n.properDivisors \ a.properDivisors, ∃ r : ℕ,
        (∑ d ∈ s, d) + r = E ∧ r ≤ B + 3 ∧ r ≠ 2 ∧ r ≠ B + 1) :
    n.Pseudoperfect := by
  have inc := nested (Nat.mem_properDivisors.mp ha).1 hab.pos
  by_cases h : E ≤ B
  · obtain ⟨t, ht, hval⟩ := cover E he3 h
    exact fromExcess hab.pos hab t (ht.trans inc) (hval.trans he)
  by_cases gap : E < a + 3 ∨ B + a < E
  · obtain ⟨s, hs, r, hv, hr, hr2, hrg⟩ := cert (by omega) gap
    have one : 1 ∈ a.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, ha1⟩
    obtain ⟨t, ht, hval⟩ := remainder one hsum cover r hr hr2 hrg
    have dis : Disjoint s t :=
      disjoint_left.mpr fun _ hd hd' => (mem_sdiff.mp (hs hd)).2 (ht hd')
    apply fromExcess hab.pos hab (s ∪ t) (union_subset (hs.trans sdiff_subset) (ht.trans inc))
    rw [sum_union dis, hval, hv, he]
  obtain ⟨t, ht, hval⟩ := cover (E - a) (by omega) (by omega)
  have hnot : a ∉ t := fun hm => (lt_irrefl a) (Nat.mem_properDivisors.mp (ht hm)).2
  apply fromExcess hab.pos hab (insert a t) (insert_subset_iff.mpr ⟨ha, ht.trans inc⟩)
  rw [sum_insert hnot, hval]
  omega

/-- The excess is 6 times an odd number. In particular it misses the gap 307 to 317. -/
lemma bounds {m E : ℕ} (hc : Nat.Coprime 315 m) (ho : Odd m)
    (hab : (315 * m).Abundant) (he : E = (∑ d ∈ (315 * m).properDivisors, d) - 315 * m) :
    3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E) := by
  have h := hc.sum_divisors_mul
  rw [sum315, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  obtain ⟨k, hk⟩ := ho
  unfold Nat.Abundant at hab
  omega

lemma total315 : ∑ d ∈ (315 : ℕ).properDivisors, d = 309 := by
  have h := sum315
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  rw [show 624 = 309 + 315 from rfl] at h
  exact Nat.add_right_cancel h

lemma use315 {m : ℕ} (hm : 1 < m) (hc : Nat.Coprime 315 m) (ho : Odd m)
    (hab : (315 * m).Abundant)
    (cert : let E := (∑ d ∈ (315 * m).properDivisors, d) - 315 * m
            621 < E →
            ∃ s ⊆ (315 * m).properDivisors \ (315 : ℕ).properDivisors, ∃ r : ℕ,
              (∑ d ∈ s, d) + r = E ∧ r ≤ 309 ∧ r ≠ 2 ∧ r ≠ 307) :
    (315 * m).Pseudoperfect := by
  have ha : 315 ∈ (315 * m).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_right 315 m, by omega⟩
  obtain ⟨he, hg⟩ := bounds hc ho hab rfl
  apply compressed (B := 306) ha (by decide) hab rfl he total315
  · intro t ht hu
    obtain ⟨s, hs, _, hval⟩ := cover315 Subset.rfl t ht hu
    exact ⟨s, hs, hval⟩
  · intro hb hgap
    exact cert (by omega)

/-- A single excess calculation replaces the individual witnesses for primes below 107. -/
lemma smallPrime {p : ℕ} (hp : p.Prime) (ho : Odd p) (hc : Nat.Coprime 315 p)
    (hlt : p < 107) : (315 * p).Pseudoperfect := by
  have hle : p ≤ 103 := by
    by_contra! h
    interval_cases p <;> norm_num at hp
  have hsum := primeSum hp hc
  have hab : (315 * p).Abundant := by
    unfold Nat.Abundant
    omega
  apply use315 hp.one_lt hc ho hab
  intro h
  have := hp.two_le
  omega

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3.H4 := by
  intro h1 h2 n hlt ho hab hprim hd
  obtain ⟨m, rfl⟩ := hd
  have om := (Nat.odd_mul.mp ho).2
  have hm : 1 < m := by
    have hpos := om.pos
    by_contra! he
    have h : m = 1 := by omega
    rw [h, mul_one] at hab
    unfold Nat.Abundant at hab
    rw [total315] at hab
    exact (by decide : ¬ (315 : ℕ) < 309) hab
  have lift (d : ℕ) (hdm : d ∣ m) (hpp : (315 * d).Pseudoperfect) :
      (315 * m).Pseudoperfect :=
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1.pp_of_dvd
      (Nat.mul_dvd_mul_left 315 hdm) hab.pos hpp
  by_cases h3 : 3 ∣ m
  · exact lift 3 h3 pp945
  by_cases h5 : 5 ∣ m
  · exact lift 5 h5 pp1575
  by_cases h7 : 7 ∣ m
  · exact lift 7 h7 pp2205
  have hc : Nat.Coprime 315 m := by
    rw [show 315 = 3 * (3 * (5 * 7)) by rfl, Nat.coprime_mul_iff_left,
      Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left]
    exact ⟨Nat.prime_three.coprime_iff_not_dvd.mpr h3,
      Nat.prime_three.coprime_iff_not_dvd.mpr h3,
      (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5,
      (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7⟩
  have hp := Nat.minFac_prime (ne_of_gt hm)
  have hd := Nat.minFac_dvd m
  have hcp := hc.of_dvd_right hd
  by_cases hsmall : m.minFac < 107
  · exact lift m.minFac hd (smallPrime hp (om.of_dvd_nat hd) hcp hsmall)
  by_cases hlarge : 304 < m.minFac
  · exact use315 hm hc om hab (h2 m hm hlt om hab hprim hlarge)
  have hlo : 107 ≤ m.minFac := by omega
  have hhi : m.minFac ≤ 304 := by omega
  have hsum := primeSum hp hcp
  have hne : m.minFac ≠ m := by
    intro heq
    rw [heq] at hsum
    unfold Nat.Abundant at hab
    omega
  have ha : 315 * m.minFac ∈ (315 * m).properDivisors := by
    have hle := Nat.le_of_dvd om.pos hd
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left 315 hd, by omega⟩
  exact compressed (B := 621 + 309 * m.minFac) ha (by omega) hab rfl
    (bounds hc om hab rfl).1 (by omega) (cover315mul hlo hhi)
    (h1 m hm hlt om hab hprim hlo hhi)

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3_H4_R1
