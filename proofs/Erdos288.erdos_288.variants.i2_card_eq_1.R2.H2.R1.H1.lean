import OMAReductions.R_Erdos288_erdos_288_variants_i2_card_eq_1_R2_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R2_H2_R1.H1 := by
  intro b p hp hpb hbp hd
  let S := Icc 1 b
  have hm : p ∈ S := mem_Icc.mpr ⟨hp.pos, hpb⟩
  -- Removing p from the product leaves a multiple of the LCM divided by p.
  have hq : S.lcm id / p ∣ ∏ x ∈ S.erase p, x := by
    have hl : p ∣ S.lcm id := dvd_lcm (f := id) hm
    rw [Nat.div_dvd_iff_dvd_mul hl hp.pos, mul_prod_erase S (fun y => y) hm]
    exact lcm_dvd fun x hx => dvd_prod_of_mem (fun y => y) hx
  obtain ⟨x, hx, hpx⟩ := (hp.prime.dvd_finsetProd_iff (fun y => y)).mp (hd.trans hq)
  obtain ⟨hne, hxS⟩ := mem_erase.mp hx
  obtain ⟨hxpos, hxb⟩ := mem_Icc.mp hxS
  have hle := Nat.le_of_dvd hxpos hpx
  have := Nat.le_of_dvd (show 0 < x - p by omega) (Nat.dvd_sub hpx (dvd_refl p))
  omega
