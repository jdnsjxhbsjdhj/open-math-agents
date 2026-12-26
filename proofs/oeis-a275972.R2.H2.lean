import OMAReductions.R_oeis_a275972_R2
import Mathlib

-- Credit: @a458312
-- Source: https://oeis.org/A275972

/-!
For a strict set with an even total, its half-total cannot occur as a
subset sum. Use this hole in two distinct ways. First, the lowest
possible second moment is attained by consecutive pairs around the
hole. Second, after deleting a marked part, folding the subset sums
modulo that part (below twice the part) leaves a residue unused.
-/
namespace BagEnergy
open Finset
variable {s : Finset ℕ} {m q k : ℕ}

def total (s : Finset ℕ) := s.sum id
def hit (s : Finset ℕ) := s.powerset.image total
def strict (s : Finset ℕ) := Set.InjOn total s.powerset

theorem hit_card (h : strict s) : (hit s).card = 2^s.card := by
  rw [hit,card_image_of_injOn h,card_powerset]

theorem no_middle (h : strict s) (hs : s.Nonempty) (he : total s = m+m) :
    m ∉ hit s := by
  intro hm
  obtain ⟨A,hA,hv⟩ := mem_image.mp hm
  have ht : total (s \ A) + total A = total s := sum_sdiff (mem_powerset.mp hA)
  obtain ⟨a,ha⟩ := hs
  simpa [ha] using Finset.ext_iff.mp (h (mem_powerset.mpr (sdiff_subset (t := A))) hA (by omega)) a

theorem squares (s : Finset ℕ) :
    ∑ A ∈ s.powerset, (2*(total A:ℤ) - total s)^2 = 2^s.card * ∑ i ∈ s, (i:ℤ)^2 := by
  induction s using Finset.induction_on with
  | empty => simp [total]
  | @insert a s ha ih =>
    rw [sum_powerset_insert ha,← sum_add_distrib]
    calc
      _ = ∑ A ∈ s.powerset, (2*((2*(total A:ℤ) - total s)^2) + 2*(a:ℤ)^2) :=
        sum_congr rfl fun A hA => by
          simp [total, ha, sum_insert fun h => ha (mem_powerset.mp hA h)]
          ring
      _ = _ := by
        rw [sum_add_distrib,← mul_sum,ih]
        simp [ha]
        ring

/-- Two elements outside the window of radius `q` around `m` carry the next square. -/
theorem near_center (T : Finset ℕ) (hc : T.card = 2*q) (h0 : m ∉ T) :
    (2*q:ℤ) * (2*q+1) * (2*q+2) ≤ 3 * ∑ i ∈ T, (2*(i:ℤ) - ↑(m+m:ℕ))^2 := by
  induction q generalizing T with
  | zero => simp_all
  | succ q ih =>
    have h1 : (Icc (m-q) (m+q) ∩ T).card ≤ 2*q :=
      (card_le_card (subset_erase.mpr ⟨inter_subset_left, fun h => h0 (mem_inter.mp h).2⟩)).trans
        (by simp; omega)
    obtain ⟨R,hR,h2⟩ := exists_subset_card_eq (show 2 ≤ (T \ Icc (m-q) (m+q)).card by
      rw [card_sdiff]; omega)
    have hRT := hR.trans sdiff_subset
    have := ih (T \ R) (by rw [card_sdiff_of_subset hRT]; omega) fun h => h0 (mem_sdiff.mp h).1
    have h3 := card_nsmul_le_sum R (fun i => (2*(i:ℤ) - (m+m))^2) (4*(q+1:ℤ)^2) fun i hi => by
      have := mem_Icc.not.mp (mem_sdiff.mp (hR hi)).2
      rcases (by omega : i + q + 1 ≤ m ∨ m + q + 1 ≤ i) with h | h <;> nlinarith
    push_cast [h2, two_nsmul, ← sum_sdiff hRT] at *
    linarith

theorem variance (hk : s.card = k+1) (h : strict s) (he : total s = m+m) :
    (2^(k+1)+1)*(2^(k+1)+2) ≤ 3 * ∑ i ∈ s, i^2 := by
  have hu := near_center (q := 2^k) _ (by rw [hit_card h, hk, pow_succ'])
    (no_middle h (card_pos.mp (by omega)) he)
  rw [← he, hit, sum_image h, squares, hk] at hu
  rw [pow_succ'] at *
  push_cast at hu
  nlinarith [Nat.two_pow_pos k]

/-- Fold the subset sums of `s.erase a` modulo `a` below `2a`; the residue `m - a` stays free. -/
theorem fold_hit (hk : s.card = k+1) (h : strict s) (he : total s = m+m) {a : ℕ} (ha : a ∈ s)
    (ham : 2*a ≤ m+m) : 2^k < a ∨ 2^k + 2*a ≤ m+m+1 := by
  have hu : (s.erase a).powerset ⊆ s.powerset := powerset_mono.mpr (erase_subset _ _)
  have hm := no_middle h ⟨a,ha⟩ he
  have hh (x) (hx : x ∈ hit (s.erase a)) :
      x ≠ m ∧ x+a ≠ m ∧ x+a ≤ total s ∧ x+a ∉ hit (s.erase a) := by
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hx
    obtain ⟨hAs,hAn⟩ := subset_erase.mp (mem_powerset.mp hA)
    have hB : insert a A ∈ s.powerset := mem_powerset.mpr (insert_subset ha hAs)
    have he : total (insert a A) = total A + a := (sum_insert hAn).trans (add_comm _ _)
    refine ⟨ne_of_mem_of_not_mem (mem_image.mpr ⟨A,hu hA,rfl⟩) hm,
      ne_of_mem_of_not_mem (mem_image.mpr ⟨insert a A,hB,he⟩) hm,
      he ▸ sum_le_sum_of_subset (mem_powerset.mp hB),fun hy => ?_⟩
    obtain ⟨B,hB',hT⟩ := mem_image.mp hy
    exact (subset_erase.mp (mem_powerset.mp hB')).2 (h hB (hu hB') (he.trans hT.symm) ▸ mem_insert_self _ _)
  have : (hit (s.erase a)).card ≤ ((range (a+(2*m+1-3*a))).erase (m-a)).card := by
    refine card_le_card_of_injOn (fun x => if x < a then x else x-a) (fun x hx => ?_)
      fun x hx y hy e => ?_
    · obtain ⟨h1,h2,h3,-⟩ := hh x hx
      simp only [mem_coe, mem_erase, mem_range]
      split_ifs <;> omega
    have := ne_of_mem_of_not_mem hy (hh x hx).2.2.2
    have := ne_of_mem_of_not_mem hx (hh y hy).2.2.2
    simp only at e
    split_ifs at e <;> omega
  rw [card_erase_of_mem (mem_range.2 _), card_range, hit_card (h.mono (coe_subset.2 hu)),
    card_erase_of_mem ha, hk, Nat.add_sub_cancel] at this <;> omega

end BagEnergy

theorem OMA.solution : OMA.R_oeis_a275972_R2.H2 := by
  rintro k n s hk hs ⟨m,rfl⟩ h
  exact ⟨BagEnergy.variance hk h hs, fun _ => BagEnergy.fold_hit hk h hs⟩
