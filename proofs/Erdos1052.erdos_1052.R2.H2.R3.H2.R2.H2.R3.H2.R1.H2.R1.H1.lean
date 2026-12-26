import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R3_H2_R1_H2_R1
open Finset

open scoped BigOperators

private theorem same_predecessor (S : Finset ℕ) (b u r x y : ℕ)
    (hSp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ b)
    (hbal : u * (∏ p ∈ S, (1 + p)) = 2 * b * ∏ p ∈ S, p)
    (hr : r ∈ S) (hr3 : 3 ≤ r) (hx : x ∈ S) (hy : y ∈ S)
    (hrx : r ∣ 1 + x) (hry : r ∣ 1 + y) : x = y := by
  classical
  by_contra hxy
  have hp := (hSp r hr).1
  have hb : b ≠ 0 := fun hz => (hSp r hr).2 (hz ▸ dvd_zero r)
  have hpos : ∀ p ∈ S, p ≠ 0 := fun p h => (hSp p h).1.ne_zero
  have htwo : ¬ r ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
  have hnot : ¬ r ∣ 2*b := fun hd => (hp.dvd_mul.1 hd).elim htwo (hSp r hr).2
  have hprod : (∏ p ∈ S, p).factorization r = 1 := by
    rw [Nat.factorization_prod_apply hpos, sum_eq_single_of_mem r hr]
    · exact hp.factorization_self
    · intro q hq hqr
      exact Nat.factorization_eq_zero_of_not_dvd (fun hd =>
        hqr (((Nat.prime_dvd_prime_iff_eq hp (hSp q hq).1).1 hd).symm))
  have hright : (2*b*(∏ p ∈ S,p)).factorization r = 1 := by
    rw [Nat.factorization_mul (Nat.mul_ne_zero (by decide) hb) (prod_ne_zero_iff.2 hpos)]
    simp [Nat.factorization_eq_zero_of_not_dvd hnot, hprod]
  have hd : (∏ p ∈ S, (1+p)) ∣ 2*b*(∏ p ∈ S,p) := hbal ▸ dvd_mul_left _ _
  have hn : ∀ p ∈ S, 1+p ≠ 0 := fun p _ => by omega
  have hm := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.2 hn)
    (Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) hb) (prod_ne_zero_iff.2 hpos))).2 hd r
  rw [Nat.factorization_prod_apply hn, hright] at hm
  have hsub : ({x,y} : Finset ℕ) ⊆ S := by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact hx
    · simpa only [mem_singleton.1 hz] using hy
  have hsum := sum_le_sum_of_subset hsub (f := fun z : ℕ => (1+z).factorization r)
  rw [sum_pair hxy] at hsum
  have hxpos := hp.factorization_pos_of_dvd (hn x hx) hrx
  have hypos := hp.factorization_pos_of_dvd (hn y hy) hry
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R3_H2_R1_H2_R1.H1 := by
  classical
  intro c _ _
  refine ⟨1, ?_⟩
  intro a S
  dsimp only
  intro _ _ hI hSp hbal
  let d := fun q : ℕ => ordCompl[2] (1 + q)
  have huniq : ∀ r ∈ S, ∀ x ∈ S, ∀ y ∈ S, r ∣ 1+x → r ∣ 1+y → x=y := by
    intro r hr x hx y hy
    exact same_predecessor S _ _ r x y hSp hbal hr (mem_Icc.1 (hI hr)).1 hx hy
  apply card_le_one.2
  intro x hx y hy
  obtain ⟨xe, dxe, _, _, _, _, hx3, _⟩ := mem_filter.1 hx
  obtain ⟨ye, dye, _, _, _, _, hy3, _⟩ := mem_filter.1 hy
  have dx : d x ∈ S := (mem_filter.1 dxe).1
  have dy : d y ∈ S := (mem_filter.1 dye).1
  change d (d x) = 3 at hx3
  change d (d y) = 3 at hy3
  have h3 : 3 ∈ S := hx3 ▸ (mem_filter.1 dxe).2.1
  have heq : d x = d y := huniq 3 h3 _ dx _ dy
    (hx3 ▸ Nat.ordCompl_dvd (1+d x) 2) (hy3 ▸ Nat.ordCompl_dvd (1+d y) 2)
  exact huniq (d x) dx x (mem_filter.1 xe).1 y (mem_filter.1 ye).1
    (Nat.ordCompl_dvd (1+x) 2) (heq ▸ Nat.ordCompl_dvd (1+y) 2)
